const std = @import("std");
const cell = @import("cell.zig");
const Functor = cell.Functor;

/// Register index (1-indexed per WAM convention).
pub const RegIndex = u8;

/// WAM Chapter 2 instruction set (M0 + M1).
pub const Instruction = union(enum) {
    // M0 query (build) instructions
    put_structure: struct { functor: Functor, register: RegIndex },
    set_variable: struct { register: RegIndex },
    set_value: struct { register: RegIndex },

    // M0 program (match) instructions
    get_structure: struct { functor: Functor, register: RegIndex },
    unify_variable: struct { register: RegIndex },
    unify_value: struct { register: RegIndex },

    // M1 argument register instructions
    put_variable: struct { register: RegIndex, argument: RegIndex },
    put_value: struct { register: RegIndex, argument: RegIndex },
    get_variable: struct { register: RegIndex, argument: RegIndex },
    get_value: struct { register: RegIndex, argument: RegIndex },

    // M1 control instructions
    call: struct { functor: Functor },
    proceed: void,

    pub fn format(self: Instruction, comptime _: []const u8, _: std.fmt.FormatOptions, writer: anytype) !void {
        switch (self) {
            .put_structure => |ps| try writer.print("put_structure {s}/{d}, X{d}", .{ ps.functor.name, ps.functor.arity, ps.register }),
            .set_variable => |sv| try writer.print("set_variable X{d}", .{sv.register}),
            .set_value => |sv| try writer.print("set_value X{d}", .{sv.register}),
            .get_structure => |gs| try writer.print("get_structure {s}/{d}, X{d}", .{ gs.functor.name, gs.functor.arity, gs.register }),
            .unify_variable => |uv| try writer.print("unify_variable X{d}", .{uv.register}),
            .unify_value => |uv| try writer.print("unify_value X{d}", .{uv.register}),
            .put_variable => |pv| try writer.print("put_variable X{d}, A{d}", .{ pv.register, pv.argument }),
            .put_value => |pv| try writer.print("put_value X{d}, A{d}", .{ pv.register, pv.argument }),
            .get_variable => |gv| try writer.print("get_variable X{d}, A{d}", .{ gv.register, gv.argument }),
            .get_value => |gv| try writer.print("get_value X{d}, A{d}", .{ gv.register, gv.argument }),
            .call => |c| try writer.print("call {s}/{d}", .{ c.functor.name, c.functor.arity }),
            .proceed => try writer.print("proceed", .{}),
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
    const pv: Instruction = .{ .put_variable = .{ .register = 4, .argument = 1 } };
    try pv.format("", .{}, writer);
    try std.testing.expectEqualStrings("put_variable X4, A1", stream.getWritten());
}
