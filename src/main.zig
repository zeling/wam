const std = @import("std");
const wam = @import("wam");
const prolog_repl = @import("prolog_repl");

const Machine = wam.Machine;
const Addr = wam.Addr;
const Repl = prolog_repl.Repl;

/// Print a term rooted at the given heap address, following derefs.
/// Renders lists in Prolog bracket notation when tail is [] or another list.
fn printTerm(m: *const Machine, addr_init: Addr, writer: anytype) anyerror!void {
    const addr = m.deref(addr_init);
    const c = m.heapGet(addr);
    switch (c) {
        .ref => try writer.print("_{d}", .{addr}),
        .con => |name| try writer.print("{s}", .{name}),
        .lis => |a| {
            try writer.print("[", .{});
            try printListInner(m, a, writer);
            try writer.print("]", .{});
        },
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

/// Helper: print the inside of a list without outer brackets.
fn printListInner(m: *const Machine, pair_addr: Addr, writer: anytype) anyerror!void {
    try printTerm(m, pair_addr, writer);
    const tail_addr = m.deref(pair_addr + 1);
    const tail = m.heapGet(tail_addr);
    switch (tail) {
        .con => |name| {
            if (!std.mem.eql(u8, name, "[]")) {
                try writer.print("|{s}", .{name});
            }
        },
        .lis => |a| {
            try writer.print(", ", .{});
            try printListInner(m, a, writer);
        },
        .ref => try writer.print("|_{d}", .{tail_addr}),
        else => {
            try writer.print("|", .{});
            try printTerm(m, pair_addr + 1, writer);
        },
    }
}

fn runExample(m: *Machine, title: []const u8, program: []const u8, query: []const u8, start: usize, bindings: []const Binding, writer: anytype) !void {
    try writer.print("--- {s} ---\n", .{title});
    try writer.print("Program:\n{s}\n", .{program});
    try writer.print("Query: {s}\n", .{query});

    m.p = start;
    m.run();

    if (m.fail) {
        try writer.print("Result: FAILED\n\n", .{});
    } else {
        try writer.print("Result: SUCCEEDED\n", .{});
        for (bindings) |b| {
            try writer.print("  {s} = ", .{b.name});
            try printTerm(m, m.x[b.reg], writer);
            try writer.print("\n", .{});
        }
        try writer.print("\n", .{});
    }
}

const Binding = struct { name: []const u8, reg: u8 };

pub fn main() !void {
    var gpa = std.heap.GeneralPurposeAllocator(.{}){};
    defer _ = gpa.deinit();
    const allocator = gpa.allocator();

    // Check for --examples flag
    const args = try std.process.argsAlloc(allocator);
    defer std.process.argsFree(allocator, args);

    var run_examples = false;
    var load_file: ?[]const u8 = null;
    for (args[1..]) |arg| {
        if (std.mem.eql(u8, arg, "--examples")) {
            run_examples = true;
        } else if (!std.mem.startsWith(u8, arg, "-")) {
            load_file = arg;
        }
    }

    if (run_examples) {
        return runExamples();
    }

    // Launch Prolog REPL
    var repl = Repl.init(allocator);
    defer repl.deinit();

    if (load_file) |path| {
        repl.loadFile(path) catch |err| {
            var errbuf: [1024]u8 = undefined;
            var err_writer = std.fs.File.stderr().writer(&errbuf);
            err_writer.interface.print("Error loading {s}: {}\n", .{ path, err }) catch {};
            err_writer.interface.flush() catch {};
        };
    }

    try repl.run();
}

fn runExamples() !void {
    var buf: [8192]u8 = undefined;
    var stderr_writer = std.fs.File.stderr().writer(&buf);
    const stderr = &stderr_writer.interface;
    defer stderr.flush() catch {};

    try stderr.print("Warren's Abstract Machine — Full Implementation\n", .{});
    try stderr.print("================================================\n\n", .{});

    // =====================================================================
    // Example 1: conc/3 — list concatenation (Ch 5: constants, lists, LCO)
    // =====================================================================
    {
        var m = Machine{};

        // conc([], L, L).
        // conc([H|T], L, [H|R]) :- conc(T, L, R).

        const conc1 = m.emit(.{ .try_me_else = .{ .label = 0 } });
        _ = m.emit(.{ .get_constant = .{ .name = "[]", .register = 1 } });
        _ = m.emit(.{ .get_value = .{ .register = .{ .x = 2 }, .argument = 3 } });
        _ = m.emit(.{ .proceed = {} });

        const conc2 = m.emit(.{ .trust_me = {} });
        _ = m.emit(.{ .allocate = {} });
        _ = m.emit(.{ .get_list = .{ .register = 1 } });
        _ = m.emit(.{ .unify_variable = .{ .register = .{ .x = 4 } } }); // H
        _ = m.emit(.{ .unify_variable = .{ .register = .{ .y = 1 } } }); // T
        _ = m.emit(.{ .get_variable = .{ .register = .{ .y = 2 }, .argument = 2 } }); // L
        _ = m.emit(.{ .get_list = .{ .register = 3 } });
        _ = m.emit(.{ .unify_value = .{ .register = .{ .x = 4 } } }); // H
        _ = m.emit(.{ .unify_variable = .{ .register = .{ .y = 3 } } }); // R
        _ = m.emit(.{ .put_value = .{ .register = .{ .y = 1 }, .argument = 1 } }); // T
        _ = m.emit(.{ .put_value = .{ .register = .{ .y = 2 }, .argument = 2 } }); // L
        _ = m.emit(.{ .put_value = .{ .register = .{ .y = 3 }, .argument = 3 } }); // R
        _ = m.emit(.{ .deallocate = {} });
        _ = m.emit(.{ .execute = .{ .functor = .{ .name = "conc", .arity = 3 } } });
        m.code[conc1] = .{ .try_me_else = .{ .label = conc2 } };
        m.addLabel(.{ .name = "conc", .arity = 3 }, conc1);

        // Query: ?- conc([a, b], [c, d], X).
        // Build [a, b] = [a|[b|[]]]
        _ = m.emit(.{ .put_list = .{ .register = 6 } }); // inner: [b|[]]
        _ = m.emit(.{ .set_constant = .{ .name = "b" } });
        _ = m.emit(.{ .set_constant = .{ .name = "[]" } });
        _ = m.emit(.{ .put_list = .{ .register = 1 } }); // outer: [a|[b|[]]]
        _ = m.emit(.{ .set_constant = .{ .name = "a" } });
        _ = m.emit(.{ .set_value = .{ .register = .{ .x = 6 } } });
        // Build [c, d] = [c|[d|[]]]
        _ = m.emit(.{ .put_list = .{ .register = 7 } }); // inner: [d|[]]
        _ = m.emit(.{ .set_constant = .{ .name = "d" } });
        _ = m.emit(.{ .set_constant = .{ .name = "[]" } });
        _ = m.emit(.{ .put_list = .{ .register = 2 } }); // outer: [c|[d|[]]]
        _ = m.emit(.{ .set_constant = .{ .name = "c" } });
        _ = m.emit(.{ .set_value = .{ .register = .{ .x = 7 } } });
        // X is unbound
        const q_start = m.code_len - 12; // start of list building
        _ = m.emit(.{ .put_variable = .{ .register = .{ .x = 5 }, .argument = 3 } });
        _ = m.emit(.{ .call = .{ .functor = .{ .name = "conc", .arity = 3 } } });

        try runExample(
            &m,
            "List concatenation (conc/3)",
            "  conc([], L, L).\n  conc([H|T], L, [H|R]) :- conc(T, L, R).",
            "?- conc([a, b], [c, d], X).",
            q_start,
            &.{.{ .name = "X", .reg = 5 }},
            stderr,
        );
    }

    // =====================================================================
    // Example 2: max/3 with cut (Ch 5.11)
    // =====================================================================
    {
        var m = Machine{};

        // We simulate max using constants and backtracking:
        // max(a, b, b).  (a < b in our ordering)
        // max(b, a, b).  (b > a)
        // But with cut to commit:
        // choose(X) :- p(X), !.
        // p(a). p(b). p(c).
        // Query: ?- choose(X). Should bind X=a and not backtrack.

        // p/1: p(a). p(b). p(c).
        const pa = m.emit(.{ .try_me_else = .{ .label = 0 } });
        _ = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
        _ = m.emit(.{ .proceed = {} });
        const pb = m.emit(.{ .retry_me_else = .{ .label = 0 } });
        _ = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
        _ = m.emit(.{ .proceed = {} });
        const pc = m.emit(.{ .trust_me = {} });
        _ = m.emit(.{ .get_constant = .{ .name = "c", .register = 1 } });
        _ = m.emit(.{ .proceed = {} });
        m.code[pa] = .{ .try_me_else = .{ .label = pb } };
        m.code[pb] = .{ .retry_me_else = .{ .label = pc } };
        m.addLabel(.{ .name = "p", .arity = 1 }, pa);

        // choose(X) :- p(X), !.
        // Y1 = X, Y2 = B0 (for deep cut)
        const ch_addr = m.emit(.{ .allocate = {} });
        _ = m.emit(.{ .get_level = .{ .register = .{ .y = 2 } } });
        _ = m.emit(.{ .get_variable = .{ .register = .{ .y = 1 }, .argument = 1 } });
        _ = m.emit(.{ .put_value = .{ .register = .{ .y = 1 }, .argument = 1 } });
        _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 }, .n = 2 } });
        _ = m.emit(.{ .cut = .{ .register = .{ .y = 2 } } });
        _ = m.emit(.{ .put_value = .{ .register = .{ .y = 1 }, .argument = 1 } }); // return X
        _ = m.emit(.{ .deallocate = {} });
        _ = m.emit(.{ .proceed = {} });
        m.addLabel(.{ .name = "choose", .arity = 1 }, ch_addr);

        // Query: ?- choose(X).
        const q_start = m.emit(.{ .put_variable = .{ .register = .{ .x = 3 }, .argument = 1 } });
        _ = m.emit(.{ .call = .{ .functor = .{ .name = "choose", .arity = 1 } } });

        try runExample(
            &m,
            "Committed choice with cut",
            "  p(a). p(b). p(c).\n  choose(X) :- p(X), !.",
            "?- choose(X).",
            q_start,
            &.{.{ .name = "X", .reg = 3 }},
            stderr,
        );
    }

    // =====================================================================
    // Example 3: flat resolution with constants (optimized Ch 3)
    // =====================================================================
    {
        var m = Machine{};

        // q(a, b). r(b, c).
        // p(X, Y) :- q(X, Z), r(Z, Y).
        // Query: ?- p(a, V).

        const q_addr = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
        _ = m.emit(.{ .get_constant = .{ .name = "b", .register = 2 } });
        _ = m.emit(.{ .proceed = {} });
        m.addLabel(.{ .name = "q", .arity = 2 }, q_addr);

        const r_addr = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
        _ = m.emit(.{ .get_constant = .{ .name = "c", .register = 2 } });
        _ = m.emit(.{ .proceed = {} });
        m.addLabel(.{ .name = "r", .arity = 2 }, r_addr);

        const p_addr = m.emit(.{ .allocate = {} });
        _ = m.emit(.{ .get_variable = .{ .register = .{ .x = 4 }, .argument = 1 } });
        _ = m.emit(.{ .get_variable = .{ .register = .{ .y = 1 }, .argument = 2 } });
        _ = m.emit(.{ .put_value = .{ .register = .{ .x = 4 }, .argument = 1 } });
        _ = m.emit(.{ .put_variable = .{ .register = .{ .y = 2 }, .argument = 2 } });
        _ = m.emit(.{ .call = .{ .functor = .{ .name = "q", .arity = 2 }, .n = 2 } });
        _ = m.emit(.{ .put_value = .{ .register = .{ .y = 2 }, .argument = 1 } });
        _ = m.emit(.{ .put_value = .{ .register = .{ .y = 1 }, .argument = 2 } });
        _ = m.emit(.{ .deallocate = {} });
        _ = m.emit(.{ .execute = .{ .functor = .{ .name = "r", .arity = 2 } } });
        m.addLabel(.{ .name = "p", .arity = 2 }, p_addr);

        const q_start = m.emit(.{ .put_constant = .{ .name = "a", .register = 1 } });
        _ = m.emit(.{ .put_variable = .{ .register = .{ .x = 3 }, .argument = 2 } });
        _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 2 } } });

        try runExample(
            &m,
            "Flat resolution with LCO (p/2 -> q/2, r/2)",
            "  q(a, b). r(b, c).\n  p(X, Y) :- q(X, Z), r(Z, Y).",
            "?- p(a, V).",
            q_start,
            &.{.{ .name = "V", .reg = 3 }},
            stderr,
        );
    }

    // =====================================================================
    // Example 4: backtracking (multi-clause)
    // =====================================================================
    {
        var m = Machine{};

        // color(red). color(green). color(blue).
        // Query: ?- color(blue). Should backtrack through red, green, succeed on blue.

        const c1 = m.emit(.{ .try_me_else = .{ .label = 0 } });
        _ = m.emit(.{ .get_constant = .{ .name = "red", .register = 1 } });
        _ = m.emit(.{ .proceed = {} });
        const c2 = m.emit(.{ .retry_me_else = .{ .label = 0 } });
        _ = m.emit(.{ .get_constant = .{ .name = "green", .register = 1 } });
        _ = m.emit(.{ .proceed = {} });
        const c3 = m.emit(.{ .trust_me = {} });
        _ = m.emit(.{ .get_constant = .{ .name = "blue", .register = 1 } });
        _ = m.emit(.{ .proceed = {} });
        m.code[c1] = .{ .try_me_else = .{ .label = c2 } };
        m.code[c2] = .{ .retry_me_else = .{ .label = c3 } };
        m.addLabel(.{ .name = "color", .arity = 1 }, c1);

        const q_start = m.emit(.{ .put_variable = .{ .register = .{ .x = 3 }, .argument = 1 } });
        _ = m.emit(.{ .call = .{ .functor = .{ .name = "color", .arity = 1 } } });

        try runExample(
            &m,
            "Multi-clause backtracking",
            "  color(red). color(green). color(blue).",
            "?- color(X). (returns first solution)",
            q_start,
            &.{.{ .name = "X", .reg = 3 }},
            stderr,
        );
    }
}
