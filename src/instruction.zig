const std = @import("std");
const cell = @import("cell.zig");
const Functor = cell.Functor;

/// Register index (1-indexed per WAM convention).
pub const RegIndex = u8;

/// Operand for instructions that can refer to either a temporary (X)
/// or permanent (Y) register.
pub const RegRef = union(enum) {
    x: RegIndex,
    y: RegIndex,

    pub fn format(self: RegRef, comptime _: []const u8, _: std.fmt.FormatOptions, writer: anytype) !void {
        switch (self) {
            .x => |i| try writer.print("X{d}", .{i}),
            .y => |i| try writer.print("Y{d}", .{i}),
        }
    }

    pub fn fmtStr(self: RegRef) FmtStr {
        return .{ .ref = self };
    }

    const FmtStr = struct {
        ref: RegRef,
        pub fn format(self: FmtStr, comptime _: []const u8, _: std.fmt.FormatOptions, writer: anytype) !void {
            switch (self.ref) {
                .x => |i| try writer.print("X{d}", .{i}),
                .y => |i| try writer.print("Y{d}", .{i}),
            }
        }
    };
};

/// Entry in a switch_on_constant hash table.
pub const ConstEntry = struct {
    name: []const u8,
    label: usize,
};

/// Entry in a switch_on_structure hash table.
pub const StructEntry = struct {
    functor: Functor,
    label: usize,
};

/// WAM instruction set.
pub const Instruction = union(enum) {
    // M0 query (build) instructions
    put_structure: struct { functor: Functor, register: RegIndex },
    set_variable: struct { register: RegRef },
    set_value: struct { register: RegRef },

    // M0 program (match) instructions
    get_structure: struct { functor: Functor, register: RegIndex },
    unify_variable: struct { register: RegRef },
    unify_value: struct { register: RegRef },

    // M1/M2 argument register instructions
    put_variable: struct { register: RegRef, argument: RegIndex },
    put_value: struct { register: RegRef, argument: RegIndex },
    get_variable: struct { register: RegRef, argument: RegIndex },
    get_value: struct { register: RegRef, argument: RegIndex },

    // M1/M2 control instructions
    call: struct { functor: Functor, n: u8 = 0 },
    proceed: void,
    execute: struct { functor: Functor },

    // M2 environment instructions (Chapter 3)
    allocate: void,
    deallocate: void,

    // M3 choice instructions (Chapter 4)
    try_me_else: struct { label: usize },
    retry_me_else: struct { label: usize },
    trust_me: void,

    // Chapter 5: Constants and lists
    put_constant: struct { name: []const u8, register: RegIndex },
    get_constant: struct { name: []const u8, register: RegIndex },
    set_constant: struct { name: []const u8 },
    unify_constant: struct { name: []const u8 },
    put_list: struct { register: RegIndex },
    get_list: struct { register: RegIndex },

    // Chapter 5: Anonymous variables
    set_void: struct { n: u8 },
    unify_void: struct { n: u8 },

    // Chapter 5: Unsafe variable handling
    put_unsafe_value: struct { register: RegRef, argument: RegIndex },
    set_local_value: struct { register: RegRef },
    unify_local_value: struct { register: RegRef },

    // Chapter 5: Indexing
    switch_on_term: struct { v: usize, c: usize, l: usize, s: usize },
    switch_on_constant: struct { table: []const ConstEntry },
    switch_on_structure: struct { table: []const StructEntry },
    @"try": struct { label: usize },
    retry: struct { label: usize },
    trust: struct { label: usize },

    // Chapter 5: Cut
    neck_cut: void,
    get_level: struct { register: RegRef },
    cut: struct { register: RegRef },

    fn fmtReg(reg: RegRef, writer: anytype) !void {
        switch (reg) {
            .x => |i| try writer.print("X{d}", .{i}),
            .y => |i| try writer.print("Y{d}", .{i}),
        }
    }

    pub fn format(self: Instruction, comptime _: []const u8, _: std.fmt.FormatOptions, writer: anytype) !void {
        switch (self) {
            .put_structure => |ps| try writer.print("put_structure {s}/{d}, X{d}", .{ ps.functor.name, ps.functor.arity, ps.register }),
            .set_variable => |sv| {
                try writer.print("set_variable ", .{});
                try fmtReg(sv.register, writer);
            },
            .set_value => |sv| {
                try writer.print("set_value ", .{});
                try fmtReg(sv.register, writer);
            },
            .get_structure => |gs| try writer.print("get_structure {s}/{d}, X{d}", .{ gs.functor.name, gs.functor.arity, gs.register }),
            .unify_variable => |uv| {
                try writer.print("unify_variable ", .{});
                try fmtReg(uv.register, writer);
            },
            .unify_value => |uv| {
                try writer.print("unify_value ", .{});
                try fmtReg(uv.register, writer);
            },
            .put_variable => |pv| {
                try writer.print("put_variable ", .{});
                try fmtReg(pv.register, writer);
                try writer.print(", A{d}", .{pv.argument});
            },
            .put_value => |pv| {
                try writer.print("put_value ", .{});
                try fmtReg(pv.register, writer);
                try writer.print(", A{d}", .{pv.argument});
            },
            .get_variable => |gv| {
                try writer.print("get_variable ", .{});
                try fmtReg(gv.register, writer);
                try writer.print(", A{d}", .{gv.argument});
            },
            .get_value => |gv| {
                try writer.print("get_value ", .{});
                try fmtReg(gv.register, writer);
                try writer.print(", A{d}", .{gv.argument});
            },
            .call => |c| try writer.print("call {s}/{d}", .{ c.functor.name, c.functor.arity }),
            .proceed => try writer.print("proceed", .{}),
            .execute => |ex| try writer.print("execute {s}/{d}", .{ ex.functor.name, ex.functor.arity }),
            .allocate => try writer.print("allocate", .{}),
            .deallocate => try writer.print("deallocate", .{}),
            .try_me_else => |t| try writer.print("try_me_else {d}", .{t.label}),
            .retry_me_else => |r| try writer.print("retry_me_else {d}", .{r.label}),
            .trust_me => try writer.print("trust_me", .{}),
            .put_constant => |pc| try writer.print("put_constant {s}, X{d}", .{ pc.name, pc.register }),
            .get_constant => |gc| try writer.print("get_constant {s}, X{d}", .{ gc.name, gc.register }),
            .set_constant => |sc| try writer.print("set_constant {s}", .{sc.name}),
            .unify_constant => |uc| try writer.print("unify_constant {s}", .{uc.name}),
            .put_list => |pl| try writer.print("put_list X{d}", .{pl.register}),
            .get_list => |gl| try writer.print("get_list X{d}", .{gl.register}),
            .set_void => |sv| try writer.print("set_void {d}", .{sv.n}),
            .unify_void => |uv| try writer.print("unify_void {d}", .{uv.n}),
            .put_unsafe_value => |pu| {
                try writer.print("put_unsafe_value ", .{});
                try fmtReg(pu.register, writer);
                try writer.print(", A{d}", .{pu.argument});
            },
            .set_local_value => |sl| {
                try writer.print("set_local_value ", .{});
                try fmtReg(sl.register, writer);
            },
            .unify_local_value => |ul| {
                try writer.print("unify_local_value ", .{});
                try fmtReg(ul.register, writer);
            },
            .switch_on_term => |st| try writer.print("switch_on_term {d}, {d}, {d}, {d}", .{ st.v, st.c, st.l, st.s }),
            .switch_on_constant => try writer.print("switch_on_constant", .{}),
            .switch_on_structure => try writer.print("switch_on_structure", .{}),
            .@"try" => |t| try writer.print("try {d}", .{t.label}),
            .retry => |r| try writer.print("retry {d}", .{r.label}),
            .trust => |t| try writer.print("trust {d}", .{t.label}),
            .neck_cut => try writer.print("neck_cut", .{}),
            .get_level => |gl| {
                try writer.print("get_level ", .{});
                try fmtReg(gl.register, writer);
            },
            .cut => |c| {
                try writer.print("cut ", .{});
                try fmtReg(c.register, writer);
            },
        }
    }
};

// =============================================================================
// Tests
// =============================================================================

test "Instruction construction" {
    const ps: Instruction = .{ .put_structure = .{
        .functor = .{ .name = "f", .arity = 2 },
        .register = 1,
    } };
    try std.testing.expect(ps == .put_structure);

    const pr: Instruction = .{ .proceed = {} };
    try std.testing.expect(pr == .proceed);

    const cl: Instruction = .{ .call = .{
        .functor = .{ .name = "p", .arity = 3 },
    } };
    try std.testing.expect(cl == .call);

    const al: Instruction = .{ .allocate = {} };
    try std.testing.expect(al == .allocate);

    const dl: Instruction = .{ .deallocate = {} };
    try std.testing.expect(dl == .deallocate);
}

test "Instruction.format" {
    var buf: [128]u8 = undefined;
    var stream = std.io.fixedBufferStream(&buf);
    const writer = stream.writer();

    const ps: Instruction = .{ .put_structure = .{
        .functor = .{ .name = "h", .arity = 2 },
        .register = 3,
    } };
    try ps.format("", .{}, writer);
    try std.testing.expectEqualStrings("put_structure h/2, X3", stream.getWritten());

    stream.reset();
    const pv: Instruction = .{ .put_variable = .{ .register = .{ .x = 4 }, .argument = 1 } };
    try pv.format("", .{}, writer);
    try std.testing.expectEqualStrings("put_variable X4, A1", stream.getWritten());

    stream.reset();
    const pvy: Instruction = .{ .put_variable = .{ .register = .{ .y = 2 }, .argument = 1 } };
    try pvy.format("", .{}, writer);
    try std.testing.expectEqualStrings("put_variable Y2, A1", stream.getWritten());

    stream.reset();
    const al: Instruction = .{ .allocate = {} };
    try al.format("", .{}, writer);
    try std.testing.expectEqualStrings("allocate", stream.getWritten());

    stream.reset();
    const dl: Instruction = .{ .deallocate = {} };
    try dl.format("", .{}, writer);
    try std.testing.expectEqualStrings("deallocate", stream.getWritten());
}
