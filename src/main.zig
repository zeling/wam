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

    try stderr.print("WAM Chapter 3: Flat Resolution\n", .{});
    try stderr.print("==============================\n\n", .{});
    try stderr.print("Program:\n", .{});
    try stderr.print("  q(a, b).\n", .{});
    try stderr.print("  r(b, c).\n", .{});
    try stderr.print("  p(X, Y) :- q(X, Z), r(Z, Y).\n\n", .{});
    try stderr.print("Query: ?- p(a, V).\n\n", .{});

    var m = Machine{};

    // --- q(a, b). ---
    const q_addr = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 2 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "q", .arity = 2 }, q_addr);

    // --- r(b, c). ---
    const r_addr = m.emit(.{ .get_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "c", .arity = 0 }, .register = 2 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "r", .arity = 2 }, r_addr);

    // --- p(X, Y) :- q(X, Z), r(Z, Y). ---
    // Permanent: Y1 = Y, Y2 = Z
    // Temporary: X4 = X
    const p_addr = m.emit(.{ .allocate = .{ .n = 2 } });
    _ = m.emit(.{ .get_variable = .{ .register = .{ .x = 4 }, .argument = 1 } });
    _ = m.emit(.{ .get_variable = .{ .register = .{ .y = 1 }, .argument = 2 } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .x = 4 }, .argument = 1 } });
    _ = m.emit(.{ .put_variable = .{ .register = .{ .y = 2 }, .argument = 2 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "q", .arity = 2 } } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .y = 2 }, .argument = 1 } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .y = 1 }, .argument = 2 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "r", .arity = 2 } } });
    _ = m.emit(.{ .deallocate = {} });
    m.addLabel(.{ .name = "p", .arity = 2 }, p_addr);

    // --- Query: ?- p(a, V). ---
    const q_start = m.emit(.{ .put_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .put_variable = .{ .register = .{ .x = 3 }, .argument = 2 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 2 } } });

    m.p = q_start;
    m.run();

    if (m.fail) {
        try stderr.print("RESULT: execution FAILED\n", .{});
    } else {
        try stderr.print("RESULT: execution SUCCEEDED\n\n", .{});
        try stderr.print("  V = ", .{});
        try printTerm(&m, m.x[3], stderr);
        try stderr.print("\n\n", .{});
        try m.dumpHeap(stderr);
    }
}
