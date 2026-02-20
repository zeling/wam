const std = @import("std");
const wam = @import("wam");
const token = @import("token.zig");
const parser_mod = @import("parser.zig");
const compiler_mod = @import("compiler.zig");

const Machine = wam.Machine;
const Addr = wam.Addr;
const Cell = wam.Cell;
const Functor = wam.Functor;
const Term = parser_mod.Term;
const Clause = parser_mod.Clause;
const Parser = parser_mod.Parser;
const Compiler = compiler_mod.Compiler;
const VarInfo = compiler_mod.VarInfo;

/// Predicate entry in the database: groups all clauses for a given functor/arity.
const PredicateEntry = struct {
    name: []const u8,
    arity: u8,
    clauses: std.ArrayListUnmanaged(Clause),
};

pub const Repl = struct {
    machine: Machine,
    allocator: std.mem.Allocator,
    /// Arena for interned strings — lives for entire session.
    intern_arena: std.heap.ArenaAllocator,
    /// Arena for parsed AST nodes — reset on each recompile.
    parse_arena: std.heap.ArenaAllocator,
    /// Predicate database.
    predicates: std.ArrayListUnmanaged(PredicateEntry),

    pub fn init(allocator: std.mem.Allocator) Repl {
        return .{
            .machine = .{},
            .allocator = allocator,
            .intern_arena = std.heap.ArenaAllocator.init(allocator),
            .parse_arena = std.heap.ArenaAllocator.init(allocator),
            .predicates = .{},
        };
    }

    pub fn deinit(self: *Repl) void {
        for (self.predicates.items) |*pred| {
            pred.clauses.deinit(self.allocator);
        }
        self.predicates.deinit(self.allocator);
        self.intern_arena.deinit();
        self.parse_arena.deinit();
    }

    /// Load clauses from source text (file or input).
    pub fn loadSource(self: *Repl, src: []const u8) !void {
        // Copy source into parse_arena so AST slices remain valid
        const stable_src = try self.parse_arena.allocator().dupe(u8, src);
        var p = Parser.init(stable_src, self.parse_arena.allocator());
        while (try p.parseTopLevel()) |item| {
            switch (item) {
                .clause => |cl| try self.addClause(cl),
                .query => {},
            }
        }
    }

    /// Add a clause to the predicate database.
    fn addClause(self: *Repl, clause: Clause) !void {
        const fa = clause.head.functorArity() orelse return;
        // Find or create predicate entry
        for (self.predicates.items) |*pred| {
            if (std.mem.eql(u8, pred.name, fa.name) and pred.arity == fa.arity) {
                try pred.clauses.append(self.allocator, clause);
                return;
            }
        }
        // New predicate
        var entry = PredicateEntry{
            .name = fa.name,
            .arity = fa.arity,
            .clauses = .{},
        };
        try entry.clauses.append(self.allocator, clause);
        try self.predicates.append(self.allocator, entry);
    }

    /// Recompile all predicates into the machine.
    fn recompile(self: *Repl) !void {
        self.machine.code_len = 0;
        self.machine.label_count = 0;
        // Reset heap and other runtime state
        self.machine.h = 0;
        self.machine.e = 0;
        self.machine.b = 0;
        self.machine.hb = 0;
        self.machine.b0 = 0;
        self.machine.tr = 0;
        self.machine.fail = false;
        self.machine.halt = false;
        self.machine.pdl_top = 0;
        self.machine.num_of_args = 0;

        var comp = Compiler.init(self.parse_arena.allocator(), self.intern_arena.allocator());

        for (self.predicates.items) |pred| {
            if (pred.clauses.items.len == 0) continue;
            const entry_addr = comp.compilePredicate(&self.machine, pred.clauses.items) catch |err| {
                std.debug.print("Compilation error for {s}/{d}: {}\n", .{ pred.name, pred.arity, err });
                continue;
            };
            // Intern the predicate name for the label
            const interned_name = self.intern_arena.allocator().dupe(u8, pred.name) catch continue;
            self.machine.addLabel(.{ .name = interned_name, .arity = pred.arity }, entry_addr);
        }

        // Add built-in: true/0
        const true_addr = self.machine.emit(.{ .proceed = {} });
        const true_name = self.intern_arena.allocator().dupe(u8, "true") catch return;
        self.machine.addLabel(.{ .name = true_name, .arity = 0 }, true_addr);
    }

    /// Run the REPL loop.
    pub fn run(self: *Repl) !void {
        var stdout_buf: [8192]u8 = undefined;
        var stdout_w = std.fs.File.stdout().writer(&stdout_buf);
        const stdout = &stdout_w.interface;

        var stdin_buf: [8192]u8 = undefined;
        var stdin_r = std.fs.File.stdin().reader(&stdin_buf);
        const stdin = &stdin_r.interface;

        try stdout.writeAll("WAM Prolog\n");
        try stdout.writeAll("Enter clauses (e.g. 'color(red).') or queries (e.g. '?- color(X).').\n");
        try stdout.writeAll("Type 'halt.' to exit.\n\n");
        try stdout.flush();

        while (true) {
            try stdout.writeAll("?- ");
            try stdout.flush();

            // Read input (possibly multiple lines until we see a '.')
            var input_buf = std.ArrayListUnmanaged(u8){};
            defer input_buf.deinit(self.allocator);

            while (true) {
                const line = stdin.takeDelimiterExclusive('\n') catch |err| {
                    if (err == error.EndOfStream) return;
                    return err;
                };
                try input_buf.appendSlice(self.allocator, line);
                try input_buf.append(self.allocator, '\n');

                // Check if we have a complete sentence (ends with '.' + whitespace/EOF)
                const trimmed = std.mem.trimRight(u8, input_buf.items, " \t\n\r");
                if (trimmed.len > 0 and trimmed[trimmed.len - 1] == '.') {
                    break;
                }
                try stdout.writeAll("|  ");
                try stdout.flush();
            }

            const input = input_buf.items;
            const trimmed = std.mem.trim(u8, input, " \t\n\r");

            // Check for halt
            if (std.mem.eql(u8, trimmed, "halt.")) return;

            // Copy source into parse_arena so AST slices (atom names etc.) stay valid
            const stable_src = self.parse_arena.allocator().dupe(u8, trimmed) catch continue;

            // Try to parse
            var p = Parser.init(stable_src, self.parse_arena.allocator());
            const item = p.parseTopLevel() catch {
                try stdout.writeAll("Error: parse error.\n");
                try stdout.flush();
                continue;
            };

            if (item == null) continue;

            switch (item.?) {
                .clause => |cl| {
                    try self.addClause(cl);
                    self.recompile() catch {
                        try stdout.writeAll("Error: compilation failed.\n");
                        try stdout.flush();
                        continue;
                    };
                    // Print confirmation
                    const fa = cl.head.functorArity() orelse continue;
                    try stdout.print("{s}/{d} defined.\n", .{ fa.name, fa.arity });
                    try stdout.flush();
                },
                .query => |goals| {
                    try self.executeQuery(goals, stdout, stdin);
                    try stdout.flush();
                },
            }
        }
    }

    /// Execute a query and handle solution enumeration.
    fn executeQuery(
        self: *Repl,
        goals: []const Term,
        stdout: anytype,
        stdin: anytype,
    ) !void {
        // Recompile to ensure clean state
        self.recompile() catch {
            try stdout.writeAll("Error: compilation failed.\n");
            try stdout.flush();
            return;
        };

        // Save code_len before query compilation (to know where program ends)
        const program_end = self.machine.code_len;

        // Compile query
        var comp = Compiler.init(self.parse_arena.allocator(), self.intern_arena.allocator());
        const result = comp.compileQuery(&self.machine, goals) catch {
            try stdout.writeAll("Error: query compilation failed.\n");
            // Restore code_len
            self.machine.code_len = program_end;
            return;
        };

        // Run query
        self.machine.p = result.addr;
        self.machine.run();

        if (self.machine.fail) {
            try stdout.writeAll("false.\n");
            self.machine.code_len = program_end;
            return;
        }

        // Display first solution
        const has_vars = self.displayBindings(result.vars, stdout) catch false;

        if (!has_vars) {
            try stdout.writeAll("true.\n");
            self.machine.code_len = program_end;
            return;
        }

        // Interactive solution enumeration
        while (true) {
            try stdout.flush();
            // Read single char: ';' for more, anything else to stop
            const user_input = stdin.takeDelimiterExclusive('\n') catch {
                try stdout.writeAll(".\n");
                break;
            };
            const ch = if (user_input.len > 0) user_input[0] else '.';

            if (ch != ';') {
                break;
            }

            // Try next solution
            if (!self.machine.forceRetry()) {
                try stdout.writeAll("false.\n");
                break;
            }
            self.machine.continueExec();

            if (self.machine.fail) {
                try stdout.writeAll("false.\n");
                break;
            }

            // Display next solution
            const more_vars = self.displayBindings(result.vars, stdout) catch false;
            if (!more_vars) {
                try stdout.writeAll("true.\n");
                break;
            }
        }

        // Restore code area (remove query instructions)
        self.machine.code_len = program_end;
    }

    /// Display variable bindings. Returns true if there were any named variables.
    fn displayBindings(self: *Repl, vars: []const VarInfo, writer: anytype) !bool {
        var has_output = false;
        for (vars) |v| {
            if (std.mem.eql(u8, v.name, "_")) continue;
            if (std.mem.eql(u8, v.name, "$cut")) continue;

            const reg_addr: Addr = switch (v.reg) {
                .x => |i| self.machine.x[i],
                .y => |yi| blk: {
                    // Y registers are on the stack at e + ENV_Y_START + yi - 1
                    // The query uses call (not execute) so the environment is still alive.
                    const e = self.machine.e;
                    break :blk self.machine.stack[e + 2 + yi - 1];
                },
            };
            const addr = self.machine.deref(reg_addr);
            if (!has_output) has_output = true else try writer.writeAll(",\n");
            try writer.print("{s} = ", .{v.name});
            try writeTerm(&self.machine, addr, writer);
        }
        if (has_output) try writer.writeAll(" ");
        return has_output;
    }

    /// Load a file.
    pub fn loadFile(self: *Repl, path: []const u8) !void {
        const file = try std.fs.cwd().openFile(path, .{});
        defer file.close();
        const content = try file.readToEndAlloc(self.allocator, 1024 * 1024);
        defer self.allocator.free(content);
        try self.loadSource(content);
        self.recompile() catch return;
    }
};

// =============================================================================
// Term display
// =============================================================================

fn writeTerm(m: *const Machine, addr_init: Addr, writer: anytype) anyerror!void {
    const addr = m.deref(addr_init);
    const c = m.heapGet(addr);
    switch (c) {
        .ref => try writer.print("_{d}", .{addr}),
        .con => |name| try writer.print("{s}", .{name}),
        .lis => |a| {
            try writer.writeAll("[");
            try writeListInner(m, a, writer);
            try writer.writeAll("]");
        },
        .str => |a| {
            const f = m.heapGet(a);
            switch (f) {
                .functor => |fun| {
                    try writer.print("{s}", .{fun.name});
                    if (fun.arity > 0) {
                        try writer.writeAll("(");
                        var i: u8 = 0;
                        while (i < fun.arity) : (i += 1) {
                            if (i > 0) try writer.writeAll(", ");
                            try writeTerm(m, a + 1 + i, writer);
                        }
                        try writer.writeAll(")");
                    }
                },
                else => try writer.writeAll("?"),
            }
        },
        .functor => try writer.writeAll("<functor>"),
    }
}

fn writeListInner(m: *const Machine, pair_addr: Addr, writer: anytype) anyerror!void {
    try writeTerm(m, pair_addr, writer);
    const tail_addr = m.deref(pair_addr + 1);
    const tail = m.heapGet(tail_addr);
    switch (tail) {
        .con => |name| {
            if (!std.mem.eql(u8, name, "[]")) {
                try writer.print("|{s}", .{name});
            }
        },
        .lis => |a| {
            try writer.writeAll(", ");
            try writeListInner(m, a, writer);
        },
        .ref => try writer.print("|_{d}", .{tail_addr}),
        else => {
            try writer.writeAll("|");
            try writeTerm(m, pair_addr + 1, writer);
        },
    }
}
