const std = @import("std");
const token = @import("token.zig");
const Tag = token.Tag;
const Tokenizer = token.Tokenizer;

pub const Term = union(enum) {
    atom: []const u8,
    variable: []const u8, // "_" = anonymous
    integer: i64,
    compound: Compound,

    pub const Compound = struct {
        functor: []const u8,
        args: []Term,

        pub fn arity(self: Compound) u8 {
            return @intCast(self.args.len);
        }
    };

    /// Returns the functor name and arity for callable terms.
    pub fn functorArity(self: Term) ?struct { name: []const u8, arity: u8 } {
        return switch (self) {
            .atom => |name| .{ .name = name, .arity = 0 },
            .compound => |c| .{ .name = c.functor, .arity = c.arity() },
            else => null,
        };
    }

    pub fn eql(a: Term, b: Term) bool {
        if (@as(std.meta.Tag(Term), a) != @as(std.meta.Tag(Term), b)) return false;
        switch (a) {
            .atom => |na| return std.mem.eql(u8, na, b.atom),
            .variable => |na| return std.mem.eql(u8, na, b.variable),
            .integer => |na| return na == b.integer,
            .compound => |ca| {
                const cb = b.compound;
                if (!std.mem.eql(u8, ca.functor, cb.functor)) return false;
                if (ca.args.len != cb.args.len) return false;
                for (ca.args, cb.args) |aa, bb| {
                    if (!aa.eql(bb)) return false;
                }
                return true;
            },
        }
    }
};

pub const Clause = struct {
    head: Term,
    body: []Term, // empty = fact
};

pub const TopLevel = union(enum) {
    clause: Clause,
    query: []Term,
};

pub const ParseError = error{
    UnexpectedToken,
    OutOfMemory,
};

pub const Parser = struct {
    tokenizer: Tokenizer,
    allocator: std.mem.Allocator,

    pub fn init(src: []const u8, allocator: std.mem.Allocator) Parser {
        return .{
            .tokenizer = Tokenizer.init(src, allocator),
            .allocator = allocator,
        };
    }

    /// Parse a top-level item: clause or query.
    pub fn parseTopLevel(self: *Parser) ParseError!?TopLevel {
        const tok = self.tokenizer.next() catch return error.UnexpectedToken;
        if (tok.tag == .eof) return null;

        // ?- query
        if (tok.tag == .query_op) {
            const goals = try self.parseGoalList();
            try self.expect(.dot);
            return .{ .query = goals };
        }

        // :- directive (treat as query for now)
        if (tok.tag == .neck) {
            const goals = try self.parseGoalList();
            try self.expect(.dot);
            return .{ .query = goals };
        }

        // Must be a clause: head or head :- body
        self.tokenizer.peeked = tok; // put it back
        const head = try self.parseTerm();

        const next = self.tokenizer.next() catch return error.UnexpectedToken;
        if (next.tag == .dot) {
            // Fact
            return .{ .clause = .{ .head = head, .body = &.{} } };
        }
        if (next.tag == .neck) {
            // Rule
            const body = try self.parseGoalList();
            try self.expect(.dot);
            return .{ .clause = .{ .head = head, .body = body } };
        }

        return error.UnexpectedToken;
    }

    /// Parse a comma-separated list of goals.
    fn parseGoalList(self: *Parser) ParseError![]Term {
        var goals = std.ArrayListUnmanaged(Term){};
        const first = try self.parseTerm();
        goals.append(self.allocator, first) catch return error.OutOfMemory;

        while (true) {
            const tok = self.tokenizer.peek() catch return error.UnexpectedToken;
            if (tok.tag != .comma) break;
            _ = self.tokenizer.next() catch return error.UnexpectedToken; // consume comma
            const goal = try self.parseTerm();
            goals.append(self.allocator, goal) catch return error.OutOfMemory;
        }
        return goals.toOwnedSlice(self.allocator) catch return error.OutOfMemory;
    }

    /// Parse a single term.
    fn parseTerm(self: *Parser) ParseError!Term {
        const tok = self.tokenizer.next() catch return error.UnexpectedToken;

        switch (tok.tag) {
            .atom => {
                // Check for compound: atom followed by (
                const next = self.tokenizer.peek() catch return error.UnexpectedToken;
                if (next.tag == .lparen) {
                    _ = self.tokenizer.next() catch return error.UnexpectedToken; // consume (
                    const args = try self.parseArgList();
                    try self.expect(.rparen);
                    return .{ .compound = .{ .functor = tok.text, .args = args } };
                }
                return .{ .atom = tok.text };
            },
            .variable => return .{ .variable = tok.text },
            .integer => {
                const val = std.fmt.parseInt(i64, tok.text, 10) catch return error.UnexpectedToken;
                return .{ .integer = val };
            },
            .cut => return .{ .atom = "!" },
            .lbracket => return self.parseList(),
            .lparen => {
                // Parenthesized term
                const inner = try self.parseTerm();
                try self.expect(.rparen);
                return inner;
            },
            else => return error.UnexpectedToken,
        }
    }

    /// Parse comma-separated argument list (already consumed opening paren).
    fn parseArgList(self: *Parser) ParseError![]Term {
        var args = std.ArrayListUnmanaged(Term){};
        const first = try self.parseTerm();
        args.append(self.allocator, first) catch return error.OutOfMemory;

        while (true) {
            const tok = self.tokenizer.peek() catch return error.UnexpectedToken;
            if (tok.tag != .comma) break;
            _ = self.tokenizer.next() catch return error.UnexpectedToken;
            const arg = try self.parseTerm();
            args.append(self.allocator, arg) catch return error.OutOfMemory;
        }
        return args.toOwnedSlice(self.allocator) catch return error.OutOfMemory;
    }

    /// Parse a list: [ already consumed.
    /// Handles [], [a,b,c], [H|T], [a,b|T]
    fn parseList(self: *Parser) ParseError!Term {
        // Check for empty list
        const tok = self.tokenizer.peek() catch return error.UnexpectedToken;
        if (tok.tag == .rbracket) {
            _ = self.tokenizer.next() catch return error.UnexpectedToken;
            return .{ .atom = "[]" };
        }

        // Parse elements
        var elements = std.ArrayListUnmanaged(Term){};
        const first = try self.parseTerm();
        elements.append(self.allocator, first) catch return error.OutOfMemory;

        var tail: Term = .{ .atom = "[]" };

        while (true) {
            const next = self.tokenizer.peek() catch return error.UnexpectedToken;
            if (next.tag == .rbracket) {
                _ = self.tokenizer.next() catch return error.UnexpectedToken;
                break;
            }
            if (next.tag == .pipe) {
                _ = self.tokenizer.next() catch return error.UnexpectedToken;
                tail = try self.parseTerm();
                try self.expect(.rbracket);
                break;
            }
            if (next.tag == .comma) {
                _ = self.tokenizer.next() catch return error.UnexpectedToken;
                const elem = try self.parseTerm();
                elements.append(self.allocator, elem) catch return error.OutOfMemory;
                continue;
            }
            return error.UnexpectedToken;
        }

        // Build nested ./2 structure from right: [a,b|T] = .(a, .(b, T))
        const elems = elements.toOwnedSlice(self.allocator) catch return error.OutOfMemory;
        var result = tail;
        var i: usize = elems.len;
        while (i > 0) {
            i -= 1;
            const pair = self.allocator.alloc(Term, 2) catch return error.OutOfMemory;
            pair[0] = elems[i];
            pair[1] = result;
            result = .{ .compound = .{ .functor = ".", .args = pair } };
        }
        return result;
    }

    fn expect(self: *Parser, tag: Tag) ParseError!void {
        const tok = self.tokenizer.next() catch return error.UnexpectedToken;
        if (tok.tag != tag) return error.UnexpectedToken;
    }
};

// =============================================================================
// Tests
// =============================================================================

test "parse fact" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var p = Parser.init("color(red).", arena.allocator());

    const item = (try p.parseTopLevel()) orelse return error.UnexpectedToken;
    const clause = item.clause;
    try std.testing.expect(clause.head.eql(.{ .compound = .{
        .functor = "color",
        .args = @constCast(&[_]Term{.{ .atom = "red" }}),
    } }));
    try std.testing.expectEqual(@as(usize, 0), clause.body.len);
}

test "parse atom fact" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var p = Parser.init("true.", arena.allocator());

    const item = (try p.parseTopLevel()) orelse return error.UnexpectedToken;
    try std.testing.expect(item.clause.head.eql(.{ .atom = "true" }));
}

test "parse rule" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var p = Parser.init("p(X, Y) :- q(X, Z), r(Z, Y).", arena.allocator());

    const item = (try p.parseTopLevel()) orelse return error.UnexpectedToken;
    const clause = item.clause;
    try std.testing.expectEqual(@as(usize, 2), clause.body.len);
    // Head is p(X, Y)
    try std.testing.expectEqualStrings("p", clause.head.compound.functor);
    try std.testing.expectEqual(@as(usize, 2), clause.head.compound.args.len);
    // Body goal 1 is q(X, Z)
    try std.testing.expectEqualStrings("q", clause.body[0].compound.functor);
    // Body goal 2 is r(Z, Y)
    try std.testing.expectEqualStrings("r", clause.body[1].compound.functor);
}

test "parse query" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var p = Parser.init("?- color(X).", arena.allocator());

    const item = (try p.parseTopLevel()) orelse return error.UnexpectedToken;
    const goals = item.query;
    try std.testing.expectEqual(@as(usize, 1), goals.len);
    try std.testing.expectEqualStrings("color", goals[0].compound.functor);
}

test "parse empty list" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var p = Parser.init("p([]).", arena.allocator());

    const item = (try p.parseTopLevel()) orelse return error.UnexpectedToken;
    const arg = item.clause.head.compound.args[0];
    try std.testing.expect(arg.eql(.{ .atom = "[]" }));
}

test "parse list" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var p = Parser.init("p([a, b, c]).", arena.allocator());

    const item = (try p.parseTopLevel()) orelse return error.UnexpectedToken;
    // [a,b,c] = .(a, .(b, .(c, [])))
    const list = item.clause.head.compound.args[0];
    try std.testing.expectEqualStrings(".", list.compound.functor);
    try std.testing.expect(list.compound.args[0].eql(.{ .atom = "a" }));
    // Second element
    const rest1 = list.compound.args[1];
    try std.testing.expect(rest1.compound.args[0].eql(.{ .atom = "b" }));
    // Third element
    const rest2 = rest1.compound.args[1];
    try std.testing.expect(rest2.compound.args[0].eql(.{ .atom = "c" }));
    // Tail is []
    try std.testing.expect(rest2.compound.args[1].eql(.{ .atom = "[]" }));
}

test "parse list with tail" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var p = Parser.init("p([H|T]).", arena.allocator());

    const item = (try p.parseTopLevel()) orelse return error.UnexpectedToken;
    // [H|T] = .(H, T)
    const list = item.clause.head.compound.args[0];
    try std.testing.expectEqualStrings(".", list.compound.functor);
    try std.testing.expect(list.compound.args[0].eql(.{ .variable = "H" }));
    try std.testing.expect(list.compound.args[1].eql(.{ .variable = "T" }));
}

test "parse cut" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var p = Parser.init("p(X) :- q(X), !.", arena.allocator());

    const item = (try p.parseTopLevel()) orelse return error.UnexpectedToken;
    const body = item.clause.body;
    try std.testing.expectEqual(@as(usize, 2), body.len);
    try std.testing.expect(body[1].eql(.{ .atom = "!" }));
}

test "parse multiple clauses" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var p = Parser.init("color(red). color(green). color(blue).", arena.allocator());

    const c1 = (try p.parseTopLevel()) orelse return error.UnexpectedToken;
    try std.testing.expectEqualStrings("red", c1.clause.head.compound.args[0].atom);

    const c2 = (try p.parseTopLevel()) orelse return error.UnexpectedToken;
    try std.testing.expectEqualStrings("green", c2.clause.head.compound.args[0].atom);

    const c3 = (try p.parseTopLevel()) orelse return error.UnexpectedToken;
    try std.testing.expectEqualStrings("blue", c3.clause.head.compound.args[0].atom);

    try std.testing.expectEqual(@as(?TopLevel, null), try p.parseTopLevel());
}

test "parse conc/3 rule" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var p = Parser.init("conc([H|T], L, [H|R]) :- conc(T, L, R).", arena.allocator());

    const item = (try p.parseTopLevel()) orelse return error.UnexpectedToken;
    const clause = item.clause;
    try std.testing.expectEqualStrings("conc", clause.head.compound.functor);
    try std.testing.expectEqual(@as(usize, 3), clause.head.compound.args.len);
    try std.testing.expectEqual(@as(usize, 1), clause.body.len);
    try std.testing.expectEqualStrings("conc", clause.body[0].compound.functor);
}
