const std = @import("std");

/// Heap address type.
pub const Addr = u32;

/// A functor is a name/arity pair, e.g. f/2.
pub const Functor = struct {
    name: []const u8,
    arity: u8,

    pub fn eql(a: Functor, b: Functor) bool {
        return a.arity == b.arity and std.mem.eql(u8, a.name, b.name);
    }

    pub fn format(self: Functor, comptime _: []const u8, _: std.fmt.FormatOptions, writer: anytype) !void {
        try writer.print("{s}/{d}", .{ self.name, self.arity });
    }
};

/// A tagged heap cell.
/// - ref: variable cell (self-referential when unbound)
/// - str: structure pointer (points to functor cell on heap)
/// - functor: functor cell (name/arity, sits before subterm cells)
/// - con: constant (0-arity atom stored directly in cell)
/// - lis: list pointer (points to first element of a pair; second is at addr+1)
pub const Cell = union(enum) {
    ref: Addr,
    str: Addr,
    functor: Functor,
    con: []const u8,
    lis: Addr,

    /// Returns true if this is an unbound variable (self-referential REF).
    pub fn isUnbound(self: Cell, addr: Addr) bool {
        return switch (self) {
            .ref => |target| target == addr,
            else => false,
        };
    }

    pub fn format(self: Cell, comptime _: []const u8, _: std.fmt.FormatOptions, writer: anytype) !void {
        switch (self) {
            .ref => |a| try writer.print("REF({d})", .{a}),
            .str => |a| try writer.print("STR({d})", .{a}),
            .functor => |f| try writer.print("<{s}/{d}>", .{ f.name, f.arity }),
            .con => |name| try writer.print("CON({s})", .{name}),
            .lis => |a| try writer.print("LIS({d})", .{a}),
        }
    }
};

// =============================================================================
// Tests
// =============================================================================

test "Functor.eql" {
    const f1 = Functor{ .name = "f", .arity = 2 };
    const f2 = Functor{ .name = "f", .arity = 2 };
    const f3 = Functor{ .name = "f", .arity = 1 };
    const f4 = Functor{ .name = "g", .arity = 2 };

    try std.testing.expect(f1.eql(f2));
    try std.testing.expect(!f1.eql(f3));
    try std.testing.expect(!f1.eql(f4));
}

test "Cell.isUnbound" {
    const unbound: Cell = .{ .ref = 5 };
    try std.testing.expect(unbound.isUnbound(5));
    try std.testing.expect(!unbound.isUnbound(3));

    const bound: Cell = .{ .ref = 3 };
    try std.testing.expect(!bound.isUnbound(5));

    const s: Cell = .{ .str = 5 };
    try std.testing.expect(!s.isUnbound(5));
}

test "Cell.format" {
    var buf: [64]u8 = undefined;
    var stream = std.io.fixedBufferStream(&buf);
    const writer = stream.writer();

    const ref_cell: Cell = .{ .ref = 42 };
    try ref_cell.format("", .{}, writer);
    try std.testing.expectEqualStrings("REF(42)", stream.getWritten());

    stream.reset();
    const str_cell: Cell = .{ .str = 7 };
    try str_cell.format("", .{}, writer);
    try std.testing.expectEqualStrings("STR(7)", stream.getWritten());

    stream.reset();
    const fun_cell: Cell = .{ .functor = .{ .name = "h", .arity = 2 } };
    try fun_cell.format("", .{}, writer);
    try std.testing.expectEqualStrings("<h/2>", stream.getWritten());
}

test "Functor.format" {
    var buf: [64]u8 = undefined;
    var stream = std.io.fixedBufferStream(&buf);
    const writer = stream.writer();

    const f = Functor{ .name = "append", .arity = 3 };
    try f.format("", .{}, writer);
    try std.testing.expectEqualStrings("append/3", stream.getWritten());
}
