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

/// WAM instruction set (M0 + M1 + M2).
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
    call: struct { functor: Functor },
    proceed: void,

    // M2 environment instructions (Chapter 3)
    allocate: struct { n: u8 },
    deallocate: void,

    // M3 choice instructions (Chapter 4)
    try_me_else: struct { label: usize },
    retry_me_else: struct { label: usize },
    trust_me: void,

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
            .allocate => |a| try writer.print("allocate {d}", .{a.n}),
            .deallocate => try writer.print("deallocate", .{}),
            .try_me_else => |t| try writer.print("try_me_else {d}", .{t.label}),
            .retry_me_else => |r| try writer.print("retry_me_else {d}", .{r.label}),
            .trust_me => try writer.print("trust_me", .{}),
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

    const al: Instruction = .{ .allocate = .{ .n = 3 } };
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
    const al: Instruction = .{ .allocate = .{ .n = 3 } };
    try al.format("", .{}, writer);
    try std.testing.expectEqualStrings("allocate 3", stream.getWritten());

    stream.reset();
    const dl: Instruction = .{ .deallocate = {} };
    try dl.format("", .{}, writer);
    try std.testing.expectEqualStrings("deallocate", stream.getWritten());
}
