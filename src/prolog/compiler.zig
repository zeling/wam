const std = @import("std");
const wam = @import("wam");
const parser = @import("parser.zig");

const Term = parser.Term;
const Clause = parser.Clause;
const Machine = wam.Machine;
const Instruction = wam.Instruction;
const Functor = wam.Functor;
const RegRef = wam.RegRef;

/// Variable info tracked during compilation.
pub const VarInfo = struct {
    name: []const u8,
    reg: RegRef, // assigned register
    seen: bool = false, // has this variable been encountered in code gen yet?
    first_goal: u8, // first goal index (0=head, 1..=body goals)
    last_goal: u8, // last goal index
    is_permanent: bool,
};

/// Deferred nested structure to process after the argument-level instructions.
const Deferred = struct {
    reg: u8, // X register holding the structure
    term: Term,
};

pub const CompileError = error{
    TooManyVariables,
    TooManyArguments,
    InvalidTerm,
    OutOfMemory,
};

pub const Compiler = struct {
    allocator: std.mem.Allocator,
    /// Arena for interning strings that will be referenced by WAM instructions.
    /// Must outlive the Machine's execution.
    intern_arena: std.mem.Allocator,

    pub fn init(allocator: std.mem.Allocator, intern_arena: std.mem.Allocator) Compiler {
        return .{ .allocator = allocator, .intern_arena = intern_arena };
    }

    /// Compile a single clause and emit instructions to the machine.
    /// Returns the code address of the first instruction.
    pub fn compileClause(self: *Compiler, m: *Machine, clause: Clause) CompileError!usize {
        // 1. Analyze variables
        var vars = std.ArrayListUnmanaged(VarInfo){};
        defer vars.deinit(self.allocator);
        try self.analyzeVars(clause, &vars);

        // Determine if we need an environment
        var has_permanents = false;
        for (vars.items) |v| {
            if (v.is_permanent) {
                has_permanents = true;
                break;
            }
        }

        const has_cut = blk: {
            for (clause.body) |goal| {
                if (goal == .atom and std.mem.eql(u8, goal.atom, "!")) {
                    break :blk true;
                }
            }
            break :blk false;
        };

        const needs_env = has_permanents or (clause.body.len > 1) or has_cut;

        // Get head arity for register allocation base
        const head_arity: u8 = switch (clause.head) {
            .compound => |c| c.arity(),
            .atom => 0,
            else => return error.InvalidTerm,
        };

        // Next available X register (above head arity)
        var next_x: u8 = head_arity + 1;

        // 2. Emit instructions
        const first_addr = m.code_len;

        // allocate if needed
        if (needs_env) {
            _ = m.emit(.{ .allocate = {} });
        }

        // get_level for cut support
        if (has_cut) {
            // Reserve a Y register for B0
            const cut_y = self.findOrCreateCutVar(&vars) catch return error.TooManyVariables;
            _ = m.emit(.{ .get_level = .{ .register = .{ .y = cut_y } } });
        }

        // 3. Compile head
        switch (clause.head) {
            .compound => |c| {
                var deferred = std.ArrayListUnmanaged(Deferred){};
                defer deferred.deinit(self.allocator);

                for (c.args, 0..) |arg, i| {
                    const xi: u8 = @intCast(i + 1);
                    try self.compileHeadArg(m, arg, xi, &vars, &next_x, &deferred);
                }

                // Process deferred nested structures
                try self.processDeferred(m, &deferred, &vars, &next_x, true);
            },
            .atom => {}, // Zero-arity fact: no head args
            else => return error.InvalidTerm,
        }

        // 4. Compile body
        if (clause.body.len == 0) {
            // Fact
            if (needs_env) {
                _ = m.emit(.{ .deallocate = {} });
            }
            _ = m.emit(.{ .proceed = {} });
        } else {
            for (clause.body, 0..) |goal, gi| {
                const goal_idx: u8 = @intCast(gi + 1);
                const is_last = gi == clause.body.len - 1;

                // Handle cut
                if (goal == .atom and std.mem.eql(u8, goal.atom, "!")) {
                    const cut_y = self.findCutVar(&vars) orelse return error.InvalidTerm;
                    _ = m.emit(.{ .cut = .{ .register = .{ .y = cut_y } } });
                    continue;
                }

                // Reset X register counter for body goal arguments
                next_x = head_arity + 1;

                // Get goal functor info
                const goal_fa = goal.functorArity() orelse return error.InvalidTerm;

                // Compile body arguments (put-path)
                switch (goal) {
                    .compound => |gc| {
                        // Build nested structures first (bottom-up), then set argument registers
                        var pre_builds = std.ArrayListUnmanaged(struct { reg: u8, term: Term }){};
                        defer pre_builds.deinit(self.allocator);

                        // First pass: identify nested structures and assign temp registers
                        var arg_sources: [256]?u8 = .{null} ** 256;
                        for (gc.args, 0..) |arg, i| {
                            const ai: u8 = @intCast(i + 1);
                            switch (arg) {
                                .compound => {
                                    // Need a temp register, build structure first
                                    const tmp = next_x;
                                    next_x += 1;
                                    try pre_builds.append(self.allocator, .{ .reg = tmp, .term = arg });
                                    arg_sources[ai] = tmp;
                                },
                                else => {},
                            }
                        }

                        // Emit pre-built nested structures
                        for (pre_builds.items) |pb| {
                            try self.compileBodyStructure(m, pb.term, pb.reg, &vars, &next_x, goal_idx);
                        }

                        // Now emit put_* for each argument register
                        for (gc.args, 0..) |arg, i| {
                            const ai: u8 = @intCast(i + 1);
                            if (arg_sources[ai]) |src_reg| {
                                // Already built in temp register
                                _ = m.emit(.{ .put_value = .{ .register = .{ .x = src_reg }, .argument = ai } });
                            } else {
                                try self.compileBodyArg(m, arg, ai, &vars, &next_x, goal_idx, is_last and needs_env);
                            }
                        }
                    },
                    .atom => {}, // 0-arity goal: no args to set up
                    else => return error.InvalidTerm,
                }

                // Emit call/execute
                const f = Functor{
                    .name = self.intern(goal_fa.name) catch return error.OutOfMemory,
                    .arity = goal_fa.arity,
                };

                if (is_last) {
                    if (needs_env) {
                        _ = m.emit(.{ .deallocate = {} });
                    }
                    _ = m.emit(.{ .execute = .{ .functor = f } });
                } else {
                    // Count live permanents after this call
                    const n = self.countLivePerms(&vars, goal_idx);
                    _ = m.emit(.{ .call = .{ .functor = f, .n = n } });
                }
            }
        }

        return first_addr;
    }

    /// Compile a query (list of goals) as body code.
    /// Returns (first_addr, query_var_info) where query_var_info maps variable names to X registers.
    pub fn compileQuery(
        self: *Compiler,
        m: *Machine,
        goals: []const Term,
    ) CompileError!struct { addr: usize, vars: []VarInfo } {
        // Create a synthetic clause with a dummy head and the query as body
        // But for queries, all variables should be accessible via X registers.
        // Simpler approach: compile as body code directly.

        var vars = std.ArrayListUnmanaged(VarInfo){};

        // Scan goals for variables
        for (goals, 0..) |goal, gi| {
            const goal_idx: u8 = @intCast(gi);
            try scanTermVars(goal, goal_idx, &vars, self.allocator);
        }

        // For queries, make all variables that appear in multiple goals permanent
        for (vars.items) |*v| {
            v.is_permanent = (v.first_goal != v.last_goal);
        }

        // Assign registers
        var next_y: u8 = 1;
        var next_x: u8 = 1;
        for (vars.items) |*v| {
            if (v.is_permanent) {
                v.reg = .{ .y = next_y };
                next_y += 1;
            }
        }
        // Find max arity across goals for X register base
        var max_arity: u8 = 0;
        for (goals) |goal| {
            const fa = goal.functorArity() orelse continue;
            if (fa.arity > max_arity) max_arity = fa.arity;
        }
        next_x = max_arity + 1;
        for (vars.items) |*v| {
            if (!v.is_permanent) {
                v.reg = .{ .x = next_x };
                next_x += 1;
            }
        }

        const needs_env = next_y > 1;
        const first_addr = m.code_len;

        if (needs_env) {
            _ = m.emit(.{ .allocate = {} });
        }

        for (goals, 0..) |goal, gi| {
            const goal_idx: u8 = @intCast(gi);

            if (goal == .atom and std.mem.eql(u8, goal.atom, "!")) {
                // Cut in query doesn't make much sense, skip
                continue;
            }

            const goal_fa = goal.functorArity() orelse return error.InvalidTerm;

            // Reset X counter for this goal's argument building
            var body_next_x = max_arity + 1;
            // Skip past temp X regs used by variables
            for (vars.items) |v| {
                if (v.reg == .x and v.reg.x >= body_next_x) {
                    body_next_x = v.reg.x + 1;
                }
            }

            switch (goal) {
                .compound => |gc| {
                    var pre_builds = std.ArrayListUnmanaged(struct { reg: u8, term: Term }){};
                    defer pre_builds.deinit(self.allocator);

                    var arg_sources: [256]?u8 = .{null} ** 256;
                    for (gc.args, 0..) |arg, i| {
                        const ai: u8 = @intCast(i + 1);
                        switch (arg) {
                            .compound => {
                                const tmp = body_next_x;
                                body_next_x += 1;
                                try pre_builds.append(self.allocator, .{ .reg = tmp, .term = arg });
                                arg_sources[ai] = tmp;
                            },
                            else => {},
                        }
                    }

                    for (pre_builds.items) |pb| {
                        try self.compileBodyStructure(m, pb.term, pb.reg, &vars, &body_next_x, goal_idx);
                    }

                    for (gc.args, 0..) |arg, i| {
                        const ai: u8 = @intCast(i + 1);
                        if (arg_sources[ai]) |src_reg| {
                            _ = m.emit(.{ .put_value = .{ .register = .{ .x = src_reg }, .argument = ai } });
                        } else {
                            try self.compileBodyArg(m, arg, ai, &vars, &body_next_x, goal_idx, false);
                        }
                    }
                },
                .atom => {},
                else => return error.InvalidTerm,
            }

            const f = Functor{
                .name = self.intern(goal_fa.name) catch return error.OutOfMemory,
                .arity = goal_fa.arity,
            };

            // For queries, always use call (never deallocate+execute) so the
            // environment frame stays alive and Y registers remain accessible
            // for displaying variable bindings after execution.
            const n = self.countLivePerms(&vars, goal_idx);
            _ = m.emit(.{ .call = .{ .functor = f, .n = if (needs_env) @max(n, next_y - 1) else n } });
        }

        // Return variable info (caller needs it to display bindings)
        const vars_owned = vars.toOwnedSlice(self.allocator) catch return error.OutOfMemory;
        return .{ .addr = first_addr, .vars = vars_owned };
    }

    // =========================================================================
    // Variable analysis
    // =========================================================================

    fn analyzeVars(self: *Compiler, clause: Clause, vars: *std.ArrayListUnmanaged(VarInfo)) CompileError!void {
        // Scan head (goal index 0)
        try scanTermVars(clause.head, 0, vars, self.allocator);

        // Scan body goals (goal index 1..)
        for (clause.body, 0..) |goal, gi| {
            try scanTermVars(goal, @intCast(gi + 1), vars, self.allocator);
        }

        // Classify: permanent if appears in 2+ distinct goals,
        // UNLESS it only appears in goal 0 and the last goal (LCO optimization).
        const num_goals: u8 = @intCast(clause.body.len);
        for (vars.items) |*v| {
            if (std.mem.eql(u8, v.name, "_")) {
                v.is_permanent = false;
                continue;
            }
            const spans_multiple = v.first_goal != v.last_goal;
            if (!spans_multiple) {
                v.is_permanent = false;
                continue;
            }
            // LCO exception: if variable appears only in head (0) and the single
            // last body goal, it can stay temporary since deallocate+execute
            // doesn't require surviving a call. Only valid with exactly 1 body goal;
            // with multiple goals, intervening calls clobber X registers.
            if (v.first_goal == 0 and v.last_goal == num_goals and num_goals == 1) {
                v.is_permanent = false;
                continue;
            }
            v.is_permanent = true;
        }

        // Assign Y registers to permanents
        var next_y: u8 = 1;
        for (vars.items) |*v| {
            if (v.is_permanent) {
                v.reg = .{ .y = next_y };
                next_y += 1;
            }
        }

        // Assign X registers to temporaries
        const head_arity: u8 = switch (clause.head) {
            .compound => |c| c.arity(),
            else => 0,
        };
        var next_x: u8 = head_arity + 1;
        for (vars.items) |*v| {
            if (!v.is_permanent and !std.mem.eql(u8, v.name, "_")) {
                v.reg = .{ .x = next_x };
                next_x += 1;
            }
        }
    }

    fn scanTermVars(term: Term, goal_idx: u8, vars: *std.ArrayListUnmanaged(VarInfo), allocator: std.mem.Allocator) CompileError!void {
        switch (term) {
            .variable => |name| {
                if (std.mem.eql(u8, name, "_")) return; // anonymous: skip
                // Check if already exists
                for (vars.items) |*v| {
                    if (std.mem.eql(u8, v.name, name)) {
                        if (goal_idx < v.first_goal) v.first_goal = goal_idx;
                        if (goal_idx > v.last_goal) v.last_goal = goal_idx;
                        return;
                    }
                }
                vars.append(allocator, .{
                    .name = name,
                    .reg = .{ .x = 0 }, // placeholder, assigned later
                    .seen = false,
                    .first_goal = goal_idx,
                    .last_goal = goal_idx,
                    .is_permanent = false,
                }) catch return error.OutOfMemory;
            },
            .compound => |c| {
                for (c.args) |arg| {
                    try scanTermVars(arg, goal_idx, vars, allocator);
                }
            },
            .atom, .integer => {},
        }
    }

    // =========================================================================
    // Head compilation (get-path)
    // =========================================================================

    fn compileHeadArg(
        self: *Compiler,
        m: *Machine,
        arg: Term,
        xi: u8,
        vars: *std.ArrayListUnmanaged(VarInfo),
        next_x: *u8,
        deferred: *std.ArrayListUnmanaged(Deferred),
    ) CompileError!void {
        switch (arg) {
            .atom => |name| {
                const interned = self.intern(name) catch return error.OutOfMemory;
                _ = m.emit(.{ .get_constant = .{ .name = interned, .register = xi } });
            },
            .integer => |val| {
                // Represent integers as atoms for now
                const name = std.fmt.allocPrint(self.intern_arena, "{d}", .{val}) catch return error.OutOfMemory;
                _ = m.emit(.{ .get_constant = .{ .name = name, .register = xi } });
            },
            .variable => |name| {
                if (std.mem.eql(u8, name, "_")) {
                    // Anonymous variable in head argument position: just skip (don't match)
                    return;
                }
                const vi = self.findVar(vars, name) orelse return error.InvalidTerm;
                if (!vi.seen) {
                    vi.seen = true;
                    _ = m.emit(.{ .get_variable = .{ .register = vi.reg, .argument = xi } });
                } else {
                    _ = m.emit(.{ .get_value = .{ .register = vi.reg, .argument = xi } });
                }
            },
            .compound => |c| {
                if (std.mem.eql(u8, c.functor, ".") and c.args.len == 2) {
                    // List
                    _ = m.emit(.{ .get_list = .{ .register = xi } });
                    try self.compileUnifyArg(m, c.args[0], vars, next_x, deferred);
                    try self.compileUnifyArg(m, c.args[1], vars, next_x, deferred);
                } else {
                    // Structure
                    const f = Functor{
                        .name = self.intern(c.functor) catch return error.OutOfMemory,
                        .arity = c.arity(),
                    };
                    _ = m.emit(.{ .get_structure = .{ .functor = f, .register = xi } });
                    for (c.args) |sub| {
                        try self.compileUnifyArg(m, sub, vars, next_x, deferred);
                    }
                }
            },
        }
    }

    fn compileUnifyArg(
        self: *Compiler,
        m: *Machine,
        arg: Term,
        vars: *std.ArrayListUnmanaged(VarInfo),
        next_x: *u8,
        deferred: *std.ArrayListUnmanaged(Deferred),
    ) CompileError!void {
        switch (arg) {
            .atom => |name| {
                const interned = self.intern(name) catch return error.OutOfMemory;
                _ = m.emit(.{ .unify_constant = .{ .name = interned } });
            },
            .integer => |val| {
                const name = std.fmt.allocPrint(self.intern_arena, "{d}", .{val}) catch return error.OutOfMemory;
                _ = m.emit(.{ .unify_constant = .{ .name = name } });
            },
            .variable => |name| {
                if (std.mem.eql(u8, name, "_")) {
                    _ = m.emit(.{ .unify_void = .{ .n = 1 } });
                    return;
                }
                const vi = self.findVar(vars, name) orelse return error.InvalidTerm;
                if (!vi.seen) {
                    vi.seen = true;
                    _ = m.emit(.{ .unify_variable = .{ .register = vi.reg } });
                } else {
                    _ = m.emit(.{ .unify_value = .{ .register = vi.reg } });
                }
            },
            .compound => {
                // Nested structure: defer processing
                const tmp = next_x.*;
                next_x.* += 1;
                _ = m.emit(.{ .unify_variable = .{ .register = .{ .x = tmp } } });
                deferred.append(self.allocator, .{ .reg = tmp, .term = arg }) catch return error.OutOfMemory;
            },
        }
    }

    /// Process deferred nested structures (get-path or put-path).
    fn processDeferred(
        self: *Compiler,
        m: *Machine,
        deferred: *std.ArrayListUnmanaged(Deferred),
        vars: *std.ArrayListUnmanaged(VarInfo),
        next_x: *u8,
        comptime is_head: bool,
    ) CompileError!void {
        while (deferred.items.len > 0) {
            const d = deferred.orderedRemove(0);
            if (is_head) {
                switch (d.term) {
                    .compound => |c| {
                        if (std.mem.eql(u8, c.functor, ".") and c.args.len == 2) {
                            _ = m.emit(.{ .get_list = .{ .register = d.reg } });
                            try self.compileUnifyArg(m, c.args[0], vars, next_x, deferred);
                            try self.compileUnifyArg(m, c.args[1], vars, next_x, deferred);
                        } else {
                            const f = Functor{
                                .name = self.intern(c.functor) catch return error.OutOfMemory,
                                .arity = c.arity(),
                            };
                            _ = m.emit(.{ .get_structure = .{ .functor = f, .register = d.reg } });
                            for (c.args) |sub| {
                                try self.compileUnifyArg(m, sub, vars, next_x, deferred);
                            }
                        }
                    },
                    else => {},
                }
            }
        }
    }

    // =========================================================================
    // Body compilation (put-path)
    // =========================================================================

    fn compileBodyArg(
        self: *Compiler,
        m: *Machine,
        arg: Term,
        ai: u8,
        vars: *std.ArrayListUnmanaged(VarInfo),
        next_x: *u8,
        goal_idx: u8,
        is_last_with_env: bool,
    ) CompileError!void {
        switch (arg) {
            .atom => |name| {
                const interned = self.intern(name) catch return error.OutOfMemory;
                _ = m.emit(.{ .put_constant = .{ .name = interned, .register = ai } });
            },
            .integer => |val| {
                const name = std.fmt.allocPrint(self.intern_arena, "{d}", .{val}) catch return error.OutOfMemory;
                _ = m.emit(.{ .put_constant = .{ .name = name, .register = ai } });
            },
            .variable => |name| {
                if (std.mem.eql(u8, name, "_")) {
                    _ = m.emit(.{ .put_variable = .{ .register = .{ .x = next_x.* }, .argument = ai } });
                    next_x.* += 1;
                    return;
                }
                const vi = self.findVar(vars, name) orelse return error.InvalidTerm;
                if (!vi.seen) {
                    vi.seen = true;
                    _ = m.emit(.{ .put_variable = .{ .register = vi.reg, .argument = ai } });
                } else {
                    // Check for unsafe: permanent whose last use is in the last goal
                    if (is_last_with_env and vi.is_permanent and vi.last_goal == goal_idx) {
                        _ = m.emit(.{ .put_unsafe_value = .{ .register = vi.reg, .argument = ai } });
                    } else {
                        _ = m.emit(.{ .put_value = .{ .register = vi.reg, .argument = ai } });
                    }
                }
            },
            .compound => {
                // Should have been handled as pre-build; this is for simple args only
                // If we get here, build inline
                const tmp = next_x.*;
                next_x.* += 1;
                try self.compileBodyStructure(m, arg, tmp, vars, next_x, goal_idx);
                _ = m.emit(.{ .put_value = .{ .register = .{ .x = tmp }, .argument = ai } });
            },
        }
    }

    /// Build a structure/list into a temp X register (put-path, bottom-up).
    fn compileBodyStructure(
        self: *Compiler,
        m: *Machine,
        term: Term,
        dest_reg: u8,
        vars: *std.ArrayListUnmanaged(VarInfo),
        next_x: *u8,
        goal_idx: u8,
    ) CompileError!void {
        switch (term) {
            .compound => |c| {
                if (std.mem.eql(u8, c.functor, ".") and c.args.len == 2) {
                    // List: build inner structures first, then put_list
                    var sub_regs: [2]?u8 = .{ null, null };
                    for (c.args, 0..) |sub_arg, i| {
                        switch (sub_arg) {
                            .compound => {
                                const tmp = next_x.*;
                                next_x.* += 1;
                                try self.compileBodyStructure(m, sub_arg, tmp, vars, next_x, goal_idx);
                                sub_regs[i] = tmp;
                            },
                            else => {},
                        }
                    }
                    _ = m.emit(.{ .put_list = .{ .register = dest_reg } });
                    for (c.args, 0..) |sub_arg, i| {
                        if (sub_regs[i]) |sr| {
                            _ = m.emit(.{ .set_value = .{ .register = .{ .x = sr } } });
                        } else {
                            try self.compileSetArg(m, sub_arg, vars, next_x, goal_idx);
                        }
                    }
                } else {
                    // Structure: build inner structures first, then put_structure
                    var sub_regs = std.ArrayListUnmanaged(?u8){};
                    defer sub_regs.deinit(self.allocator);
                    for (c.args) |sub_arg| {
                        switch (sub_arg) {
                            .compound => {
                                const tmp = next_x.*;
                                next_x.* += 1;
                                try self.compileBodyStructure(m, sub_arg, tmp, vars, next_x, goal_idx);
                                sub_regs.append(self.allocator, tmp) catch return error.OutOfMemory;
                            },
                            else => {
                                sub_regs.append(self.allocator, null) catch return error.OutOfMemory;
                            },
                        }
                    }
                    const f = Functor{
                        .name = self.intern(c.functor) catch return error.OutOfMemory,
                        .arity = c.arity(),
                    };
                    _ = m.emit(.{ .put_structure = .{ .functor = f, .register = dest_reg } });
                    for (c.args, 0..) |sub_arg, i| {
                        if (sub_regs.items[i]) |sr| {
                            _ = m.emit(.{ .set_value = .{ .register = .{ .x = sr } } });
                        } else {
                            try self.compileSetArg(m, sub_arg, vars, next_x, goal_idx);
                        }
                    }
                }
            },
            else => {},
        }
    }

    fn compileSetArg(
        self: *Compiler,
        m: *Machine,
        arg: Term,
        vars: *std.ArrayListUnmanaged(VarInfo),
        next_x: *u8,
        goal_idx: u8,
    ) CompileError!void {
        _ = goal_idx;
        switch (arg) {
            .atom => |name| {
                const interned = self.intern(name) catch return error.OutOfMemory;
                _ = m.emit(.{ .set_constant = .{ .name = interned } });
            },
            .integer => |val| {
                const name = std.fmt.allocPrint(self.intern_arena, "{d}", .{val}) catch return error.OutOfMemory;
                _ = m.emit(.{ .set_constant = .{ .name = name } });
            },
            .variable => |name| {
                if (std.mem.eql(u8, name, "_")) {
                    _ = m.emit(.{ .set_void = .{ .n = 1 } });
                    return;
                }
                const vi = self.findVar(vars, name) orelse return error.InvalidTerm;
                if (!vi.seen) {
                    vi.seen = true;
                    _ = m.emit(.{ .set_variable = .{ .register = vi.reg } });
                } else {
                    _ = m.emit(.{ .set_value = .{ .register = vi.reg } });
                }
            },
            .compound => {
                // Should not happen if pre-builds handled correctly
                const tmp = next_x.*;
                next_x.* += 1;
                try self.compileBodyStructure(m, arg, tmp, vars, next_x, 0);
                _ = m.emit(.{ .set_value = .{ .register = .{ .x = tmp } } });
            },
        }
    }

    // =========================================================================
    // Helpers
    // =========================================================================

    fn findVar(self: *Compiler, vars: *std.ArrayListUnmanaged(VarInfo), name: []const u8) ?*VarInfo {
        _ = self;
        for (vars.items) |*v| {
            if (std.mem.eql(u8, v.name, name)) return v;
        }
        return null;
    }

    fn findCutVar(self: *Compiler, vars: *std.ArrayListUnmanaged(VarInfo)) ?u8 {
        _ = self;
        for (vars.items) |v| {
            if (std.mem.eql(u8, v.name, "$cut")) {
                return v.reg.y;
            }
        }
        return null;
    }

    fn findOrCreateCutVar(self: *Compiler, vars: *std.ArrayListUnmanaged(VarInfo)) !u8 {
        // Find existing
        for (vars.items) |v| {
            if (std.mem.eql(u8, v.name, "$cut")) return v.reg.y;
        }
        // Create new permanent variable for cut
        var max_y: u8 = 0;
        for (vars.items) |v| {
            if (v.is_permanent and v.reg == .y and v.reg.y > max_y) {
                max_y = v.reg.y;
            }
        }
        const cut_y = max_y + 1;
        try vars.append(self.allocator, .{
            .name = "$cut",
            .reg = .{ .y = cut_y },
            .seen = true,
            .first_goal = 0,
            .last_goal = 255,
            .is_permanent = true,
        });
        return cut_y;
    }

    /// Return the highest Y register index still live after goal_idx.
    /// This is used as the N argument to `call`, which tells the WAM
    /// how many Y slots to preserve in the environment frame.
    fn countLivePerms(self: *Compiler, vars: *std.ArrayListUnmanaged(VarInfo), goal_idx: u8) u8 {
        _ = self;
        var max_y: u8 = 0;
        for (vars.items) |v| {
            if (v.is_permanent and v.last_goal > goal_idx) {
                if (v.reg == .y and v.reg.y > max_y) {
                    max_y = v.reg.y;
                }
            }
        }
        return max_y;
    }

    fn intern(self: *Compiler, name: []const u8) ![]const u8 {
        return self.intern_arena.dupe(u8, name) catch return error.OutOfMemory;
    }

    /// Compile all clauses for a predicate with choice point framing.
    /// Returns the entry address.
    pub fn compilePredicate(
        self: *Compiler,
        m: *Machine,
        clauses: []const Clause,
    ) CompileError!usize {
        if (clauses.len == 0) return error.InvalidTerm;

        if (clauses.len == 1) {
            return self.compileClause(m, clauses[0]);
        }

        // Multiple clauses: try_me_else / retry_me_else / trust_me
        var first_addr: usize = 0;
        var prev_choice_addr: usize = 0;

        for (clauses, 0..) |clause, i| {
            const is_first = i == 0;
            const is_last = i == clauses.len - 1;

            var choice_addr: usize = undefined;
            if (is_first) {
                choice_addr = m.emit(.{ .try_me_else = .{ .label = 0 } }); // placeholder
                first_addr = choice_addr;
            } else if (is_last) {
                choice_addr = m.emit(.{ .trust_me = {} });
                // Patch previous choice instruction
                m.code[prev_choice_addr] = switch (m.code[prev_choice_addr]) {
                    .try_me_else => .{ .try_me_else = .{ .label = choice_addr } },
                    .retry_me_else => .{ .retry_me_else = .{ .label = choice_addr } },
                    else => m.code[prev_choice_addr],
                };
            } else {
                choice_addr = m.emit(.{ .retry_me_else = .{ .label = 0 } }); // placeholder
                // Patch previous
                m.code[prev_choice_addr] = switch (m.code[prev_choice_addr]) {
                    .try_me_else => .{ .try_me_else = .{ .label = choice_addr } },
                    .retry_me_else => .{ .retry_me_else = .{ .label = choice_addr } },
                    else => m.code[prev_choice_addr],
                };
            }

            // Reset variable seen flags for each clause
            _ = try self.compileClause(m, clause);

            if (!is_last) {
                prev_choice_addr = choice_addr;
            }
        }

        return first_addr;
    }
};

// =============================================================================
// Tests
// =============================================================================

fn parseSingle(src: []const u8, allocator: std.mem.Allocator) !parser.TopLevel {
    var p = parser.Parser.init(src, allocator);
    return (try p.parseTopLevel()) orelse error.InvalidTerm;
}

test "compile simple fact" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var m = Machine{};
    var c = Compiler.init(alloc, alloc);

    const item = try parseSingle("color(red).", alloc);
    const addr = try c.compileClause(&m, item.clause);

    // Should produce: get_constant red, X1; proceed
    try std.testing.expectEqual(@as(usize, 0), addr);
    try std.testing.expect(m.code[0] == .get_constant);
    try std.testing.expect(m.code[1] == .proceed);
}

test "compile rule with two body goals" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var m = Machine{};
    var c = Compiler.init(alloc, alloc);

    const item = try parseSingle("p(X, Y) :- q(X, Z), r(Z, Y).", alloc);
    _ = try c.compileClause(&m, item.clause);

    // Should include: allocate, get_variable, put_value, call, put_value, deallocate, execute
    // Verify machine can at least accept the instructions
    try std.testing.expect(m.code_len > 0);

    // First instruction should be allocate (Z is permanent, appearing in goal 1 and goal 2)
    try std.testing.expect(m.code[0] == .allocate);
}

test "compile multi-clause predicate" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var m = Machine{};
    var comp = Compiler.init(alloc, alloc);

    var p = parser.Parser.init("color(red). color(green). color(blue).", alloc);
    var clauses_list = std.ArrayListUnmanaged(Clause){};
    while (try p.parseTopLevel()) |item| {
        switch (item) {
            .clause => |cl| try clauses_list.append(alloc, cl),
            else => {},
        }
    }

    const entry = try comp.compilePredicate(&m, clauses_list.items);

    // First instruction should be try_me_else
    try std.testing.expect(m.code[entry] == .try_me_else);

    // Should contain trust_me somewhere
    var has_trust = false;
    for (m.code[0..m.code_len]) |inst| {
        if (inst == .trust_me) has_trust = true;
    }
    try std.testing.expect(has_trust);
}

test "compile and run fact query" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var m = Machine{};
    var comp = Compiler.init(alloc, alloc);

    // Compile color(red).
    const item = try parseSingle("color(red).", alloc);
    const entry = try comp.compileClause(&m, item.clause);
    m.addLabel(.{ .name = "color", .arity = 1 }, entry);

    // Compile query: ?- color(red).
    const q_item = try parseSingle("?- color(red).", alloc);
    const result = try comp.compileQuery(&m, q_item.query);

    m.p = result.addr;
    m.run();
    try std.testing.expect(!m.fail);
}

test "compile and run variable query" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var m = Machine{};
    var comp = Compiler.init(alloc, alloc);

    // Compile color(red). color(green). color(blue).
    var p = parser.Parser.init("color(red). color(green). color(blue).", alloc);
    var clauses_list = std.ArrayListUnmanaged(Clause){};
    while (try p.parseTopLevel()) |item| {
        switch (item) {
            .clause => |cl| try clauses_list.append(alloc, cl),
            else => {},
        }
    }
    const entry = try comp.compilePredicate(&m, clauses_list.items);
    m.addLabel(.{ .name = "color", .arity = 1 }, entry);

    // Query: ?- color(X).
    const q_item = try parseSingle("?- color(X).", alloc);
    const result = try comp.compileQuery(&m, q_item.query);

    m.p = result.addr;
    m.run();
    try std.testing.expect(!m.fail);

    // X should be bound to "red" (first solution)
    var x_var: ?VarInfo = null;
    for (result.vars) |v| {
        if (std.mem.eql(u8, v.name, "X")) {
            x_var = v;
            break;
        }
    }
    try std.testing.expect(x_var != null);
    const x_addr = m.deref(switch (x_var.?.reg) {
        .x => |i| m.x[i],
        .y => unreachable,
    });
    const x_cell = m.heapGet(x_addr);
    try std.testing.expect(x_cell == .con);
    try std.testing.expectEqualStrings("red", x_cell.con);

    // Test backtracking for second solution
    try std.testing.expect(m.forceRetry());
    m.continueExec();
    try std.testing.expect(!m.fail);
}
