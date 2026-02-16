const std = @import("std");
const wam = @import("wam");

const Machine = wam.Machine;
const Instruction = wam.Instruction;
const Functor = wam.Functor;
const Addr = wam.Addr;

/// Print a term rooted at the given heap address, following derefs.
fn printTerm(m: *const Machine, addr_init: Addr, writer: anytype) !void {
    const addr = m.deref(addr_init);
    const c = m.heapGet(addr);
    switch (c) {
        .ref => try writer.print("_{d}", .{addr}),
        .str => |a| {
            const f = m.heapGet(a);
            switch (f) {
                .functor => |fun| {
                    try writer.print("{s}", .{fun.name});
                    if (fun.arity > 0) {
                        try writer.print("(", .{});
                        var i: u8 = 0;
                        while (i < fun.arity) : (i += 1) {
                            if (i > 0) try writer.print(", ", .{});
                            try printTerm(m, a + 1 + i, writer);
                        }
                        try writer.print(")", .{});
                    }
                },
                else => try writer.print("?", .{}),
            }
        },
        .functor => try writer.print("<functor>", .{}),
    }
}

pub fn main() !void {
    var buf: [4096]u8 = undefined;
    var stderr_writer = std.fs.File.stderr().writer(&buf);
    const stderr = &stderr_writer.interface;
    defer stderr.flush() catch {};

    try stderr.print("WAM Chapter 2: Unification\n", .{});
    try stderr.print("==========================\n\n", .{});
    try stderr.print("Query:   ?- p(Z, h(Z, W), f(W))\n", .{});
    try stderr.print("Program: p(f(X), h(Y, f(a)), Y)\n\n", .{});

    var m = Machine{};

    // === Query instructions: build p(Z, h(Z,W), f(W)) bottom-up ===
    // put_structure h/2, X3
    m.execute(.{ .put_structure = .{ .functor = .{ .name = "h", .arity = 2 }, .register = 3 } });
    // set_variable X2 (Z)
    m.execute(.{ .set_variable = .{ .register = 2 } });
    // set_variable X5 (W)
    m.execute(.{ .set_variable = .{ .register = 5 } });
    // put_structure f/1, X4
    m.execute(.{ .put_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 4 } });
    // set_value X5 (W)
    m.execute(.{ .set_value = .{ .register = 5 } });
    // put_structure p/3, X1
    m.execute(.{ .put_structure = .{ .functor = .{ .name = "p", .arity = 3 }, .register = 1 } });
    // set_value X2 (Z)
    m.execute(.{ .set_value = .{ .register = 2 } });
    // set_value X3 (h(Z,W))
    m.execute(.{ .set_value = .{ .register = 3 } });
    // set_value X4 (f(W))
    m.execute(.{ .set_value = .{ .register = 4 } });

    // Remember query variable positions
    const z_addr: Addr = 2; // Z from first set_variable
    const w_addr: Addr = 3; // W from second set_variable

    try stderr.print("After query (term built on heap):\n", .{});
    try m.dumpHeap(stderr);
    try stderr.print("\n", .{});

    // === Program instructions: match p(f(X), h(Y, f(a)), Y) top-down ===
    // get_structure p/3, X1
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "p", .arity = 3 }, .register = 1 } });
    // unify_variable X2
    m.execute(.{ .unify_variable = .{ .register = 2 } });
    // unify_variable X3
    m.execute(.{ .unify_variable = .{ .register = 3 } });
    // unify_variable X4
    m.execute(.{ .unify_variable = .{ .register = 4 } });
    // get_structure f/1, X2
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 2 } });
    // unify_variable X5
    m.execute(.{ .unify_variable = .{ .register = 5 } });
    // get_structure h/2, X3
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "h", .arity = 2 }, .register = 3 } });
    // unify_value X4 (Y)
    m.execute(.{ .unify_value = .{ .register = 4 } });
    // unify_variable X6
    m.execute(.{ .unify_variable = .{ .register = 6 } });
    // get_structure f/1, X6
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 6 } });
    // unify_variable X7
    m.execute(.{ .unify_variable = .{ .register = 7 } });
    // get_structure a/0, X7
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 7 } });

    try stderr.print("After unification:\n", .{});
    try m.dumpHeap(stderr);
    try m.dumpRegisters(7, stderr);
    try stderr.print("\n", .{});

    if (m.fail) {
        try stderr.print("RESULT: unification FAILED\n", .{});
    } else {
        try stderr.print("RESULT: unification SUCCEEDED\n\n", .{});
        try stderr.print("  Z = ", .{});
        try printTerm(&m, z_addr, stderr);
        try stderr.print("\n", .{});
        try stderr.print("  W = ", .{});
        try printTerm(&m, w_addr, stderr);
        try stderr.print("\n", .{});
    }
}
