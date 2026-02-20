const std = @import("std");

pub const Tag = enum {
    atom, // lowercase identifier or quoted atom
    variable, // uppercase/underscore identifier
    integer, // digit sequence
    lparen, // (
    rparen, // )
    lbracket, // [
    rbracket, // ]
    pipe, // |
    comma, // ,
    dot, // . (clause terminator)
    cut, // !
    neck, // :-
    query_op, // ?-
    eof,
    err,
};

pub const Token = struct {
    tag: Tag,
    text: []const u8,
    line: u32,
};

pub const Tokenizer = struct {
    src: []const u8,
    pos: usize = 0,
    line: u32 = 1,
    /// For storing unescaped quoted atoms
    allocator: std.mem.Allocator,
    /// Peeked token (one-token lookahead)
    peeked: ?Token = null,

    pub fn init(src: []const u8, allocator: std.mem.Allocator) Tokenizer {
        return .{ .src = src, .allocator = allocator };
    }

    pub fn peek(self: *Tokenizer) !Token {
        if (self.peeked) |t| return t;
        const t = try self.next();
        self.peeked = t;
        return t;
    }

    pub fn next(self: *Tokenizer) !Token {
        if (self.peeked) |t| {
            self.peeked = null;
            return t;
        }
        return self.scan();
    }

    fn scan(self: *Tokenizer) !Token {
        self.skipWhitespaceAndComments();

        if (self.pos >= self.src.len) {
            return .{ .tag = .eof, .text = "", .line = self.line };
        }

        const ch = self.src[self.pos];

        // Single-character tokens
        switch (ch) {
            '(' => return self.single(.lparen),
            ')' => return self.single(.rparen),
            '[' => return self.single(.lbracket),
            ']' => return self.single(.rbracket),
            '|' => return self.single(.pipe),
            ',' => return self.single(.comma),
            '!' => return self.single(.cut),
            else => {},
        }

        // Dot: clause terminator only if followed by whitespace/EOF
        if (ch == '.') {
            const next_pos = self.pos + 1;
            if (next_pos >= self.src.len or isWhitespace(self.src[next_pos])) {
                return self.single(.dot);
            }
            // Otherwise treat as part of an atom/operator
        }

        // :- (neck)
        if (ch == ':' and self.pos + 1 < self.src.len and self.src[self.pos + 1] == '-') {
            const start = self.pos;
            self.pos += 2;
            return .{ .tag = .neck, .text = self.src[start .. start + 2], .line = self.line };
        }

        // ?- (query operator)
        if (ch == '?' and self.pos + 1 < self.src.len and self.src[self.pos + 1] == '-') {
            const start = self.pos;
            self.pos += 2;
            return .{ .tag = .query_op, .text = self.src[start .. start + 2], .line = self.line };
        }

        // Quoted atom
        if (ch == '\'') {
            return self.scanQuotedAtom();
        }

        // Variable: uppercase or underscore start
        if (ch == '_' or std.ascii.isUpper(ch)) {
            return self.scanVariable();
        }

        // Atom: lowercase identifier
        if (std.ascii.isLower(ch)) {
            return self.scanAtom();
        }

        // Integer (or negative integer)
        if (std.ascii.isDigit(ch)) {
            return self.scanInteger();
        }
        if (ch == '-' and self.pos + 1 < self.src.len and std.ascii.isDigit(self.src[self.pos + 1])) {
            return self.scanInteger();
        }

        // Operator atoms: =, \=, ==, \==, +, -, *, /, etc.
        if (isOperatorChar(ch)) {
            return self.scanOperatorAtom();
        }

        // Unknown character
        const start = self.pos;
        self.pos += 1;
        return .{ .tag = .err, .text = self.src[start..self.pos], .line = self.line };
    }

    fn single(self: *Tokenizer, tag: Tag) Token {
        const start = self.pos;
        self.pos += 1;
        return .{ .tag = tag, .text = self.src[start..self.pos], .line = self.line };
    }

    fn scanAtom(self: *Tokenizer) Token {
        const start = self.pos;
        while (self.pos < self.src.len and isIdentChar(self.src[self.pos])) {
            self.pos += 1;
        }
        return .{ .tag = .atom, .text = self.src[start..self.pos], .line = self.line };
    }

    fn scanVariable(self: *Tokenizer) Token {
        const start = self.pos;
        while (self.pos < self.src.len and isIdentChar(self.src[self.pos])) {
            self.pos += 1;
        }
        return .{ .tag = .variable, .text = self.src[start..self.pos], .line = self.line };
    }

    fn scanInteger(self: *Tokenizer) Token {
        const start = self.pos;
        if (self.src[self.pos] == '-') self.pos += 1;
        while (self.pos < self.src.len and std.ascii.isDigit(self.src[self.pos])) {
            self.pos += 1;
        }
        return .{ .tag = .integer, .text = self.src[start..self.pos], .line = self.line };
    }

    fn scanQuotedAtom(self: *Tokenizer) !Token {
        self.pos += 1; // skip opening quote
        const content_start = self.pos;
        var needs_unescape = false;

        // First pass: find end and check if unescaping is needed
        while (self.pos < self.src.len) {
            const c = self.src[self.pos];
            if (c == '\'') {
                self.pos += 1;
                if (self.pos < self.src.len and self.src[self.pos] == '\'') {
                    needs_unescape = true;
                    self.pos += 1;
                    continue;
                }
                // End of quoted atom
                if (!needs_unescape) {
                    return .{ .tag = .atom, .text = self.src[content_start .. self.pos - 1], .line = self.line };
                }
                // Need to build unescaped string
                const raw = self.src[content_start .. self.pos - 1];
                var len: usize = 0;
                for (raw) |_| len += 1;
                // Count actual chars (removing one of each '')
                var actual_len: usize = 0;
                var i: usize = 0;
                while (i < raw.len) : (i += 1) {
                    actual_len += 1;
                    if (raw[i] == '\'' and i + 1 < raw.len and raw[i + 1] == '\'') {
                        i += 1; // skip second quote
                    }
                }
                const buf = try self.allocator.alloc(u8, actual_len);
                var j: usize = 0;
                i = 0;
                while (i < raw.len) : (i += 1) {
                    buf[j] = raw[i];
                    j += 1;
                    if (raw[i] == '\'' and i + 1 < raw.len and raw[i + 1] == '\'') {
                        i += 1;
                    }
                }
                return .{ .tag = .atom, .text = buf[0..actual_len], .line = self.line };
            }
            if (c == '\n') self.line += 1;
            self.pos += 1;
        }
        // Unterminated quote
        return .{ .tag = .err, .text = "unterminated quoted atom", .line = self.line };
    }

    fn scanOperatorAtom(self: *Tokenizer) Token {
        const start = self.pos;
        while (self.pos < self.src.len and isOperatorChar(self.src[self.pos])) {
            self.pos += 1;
        }
        return .{ .tag = .atom, .text = self.src[start..self.pos], .line = self.line };
    }

    fn skipWhitespaceAndComments(self: *Tokenizer) void {
        while (self.pos < self.src.len) {
            const ch = self.src[self.pos];
            if (ch == '\n') {
                self.line += 1;
                self.pos += 1;
            } else if (isWhitespace(ch)) {
                self.pos += 1;
            } else if (ch == '%') {
                // Line comment
                while (self.pos < self.src.len and self.src[self.pos] != '\n') {
                    self.pos += 1;
                }
            } else if (ch == '/' and self.pos + 1 < self.src.len and self.src[self.pos + 1] == '*') {
                // Block comment
                self.pos += 2;
                while (self.pos + 1 < self.src.len) {
                    if (self.src[self.pos] == '\n') self.line += 1;
                    if (self.src[self.pos] == '*' and self.src[self.pos + 1] == '/') {
                        self.pos += 2;
                        break;
                    }
                    self.pos += 1;
                }
            } else {
                break;
            }
        }
    }

    fn isWhitespace(ch: u8) bool {
        return ch == ' ' or ch == '\t' or ch == '\n' or ch == '\r';
    }

    fn isIdentChar(ch: u8) bool {
        return std.ascii.isAlphanumeric(ch) or ch == '_';
    }

    fn isOperatorChar(ch: u8) bool {
        return switch (ch) {
            '+', '-', '*', '/', '\\', '=', '<', '>', '@', '#', '^', '~' => true,
            else => false,
        };
    }
};

// =============================================================================
// Tests
// =============================================================================

test "tokenize simple fact" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var t = Tokenizer.init("foo(X, Y).", arena.allocator());

    const t1 = try t.next();
    try std.testing.expectEqual(Tag.atom, t1.tag);
    try std.testing.expectEqualStrings("foo", t1.text);

    const t2 = try t.next();
    try std.testing.expectEqual(Tag.lparen, t2.tag);

    const t3 = try t.next();
    try std.testing.expectEqual(Tag.variable, t3.tag);
    try std.testing.expectEqualStrings("X", t3.text);

    const t4 = try t.next();
    try std.testing.expectEqual(Tag.comma, t4.tag);

    const t5 = try t.next();
    try std.testing.expectEqual(Tag.variable, t5.tag);
    try std.testing.expectEqualStrings("Y", t5.text);

    const t6 = try t.next();
    try std.testing.expectEqual(Tag.rparen, t6.tag);

    const t7 = try t.next();
    try std.testing.expectEqual(Tag.dot, t7.tag);

    const t8 = try t.next();
    try std.testing.expectEqual(Tag.eof, t8.tag);
}

test "tokenize rule with neck" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var t = Tokenizer.init("p(X) :- q(X).", arena.allocator());

    try std.testing.expectEqual(Tag.atom, (try t.next()).tag);
    try std.testing.expectEqual(Tag.lparen, (try t.next()).tag);
    try std.testing.expectEqual(Tag.variable, (try t.next()).tag);
    try std.testing.expectEqual(Tag.rparen, (try t.next()).tag);
    try std.testing.expectEqual(Tag.neck, (try t.next()).tag);
    try std.testing.expectEqual(Tag.atom, (try t.next()).tag);
    try std.testing.expectEqual(Tag.lparen, (try t.next()).tag);
    try std.testing.expectEqual(Tag.variable, (try t.next()).tag);
    try std.testing.expectEqual(Tag.rparen, (try t.next()).tag);
    try std.testing.expectEqual(Tag.dot, (try t.next()).tag);
}

test "tokenize list" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var t = Tokenizer.init("[H|T]", arena.allocator());

    try std.testing.expectEqual(Tag.lbracket, (try t.next()).tag);
    const h = try t.next();
    try std.testing.expectEqual(Tag.variable, h.tag);
    try std.testing.expectEqualStrings("H", h.text);
    try std.testing.expectEqual(Tag.pipe, (try t.next()).tag);
    const tv = try t.next();
    try std.testing.expectEqual(Tag.variable, tv.tag);
    try std.testing.expectEqualStrings("T", tv.text);
    try std.testing.expectEqual(Tag.rbracket, (try t.next()).tag);
}

test "tokenize query" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var t = Tokenizer.init("?- color(X).", arena.allocator());

    try std.testing.expectEqual(Tag.query_op, (try t.next()).tag);
    try std.testing.expectEqual(Tag.atom, (try t.next()).tag);
    try std.testing.expectEqual(Tag.lparen, (try t.next()).tag);
    try std.testing.expectEqual(Tag.variable, (try t.next()).tag);
    try std.testing.expectEqual(Tag.rparen, (try t.next()).tag);
    try std.testing.expectEqual(Tag.dot, (try t.next()).tag);
}

test "tokenize cut" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var t = Tokenizer.init("p(X) :- q(X), !.", arena.allocator());

    try std.testing.expectEqual(Tag.atom, (try t.next()).tag); // p
    try std.testing.expectEqual(Tag.lparen, (try t.next()).tag);
    try std.testing.expectEqual(Tag.variable, (try t.next()).tag);
    try std.testing.expectEqual(Tag.rparen, (try t.next()).tag);
    try std.testing.expectEqual(Tag.neck, (try t.next()).tag);
    try std.testing.expectEqual(Tag.atom, (try t.next()).tag); // q
    try std.testing.expectEqual(Tag.lparen, (try t.next()).tag);
    try std.testing.expectEqual(Tag.variable, (try t.next()).tag);
    try std.testing.expectEqual(Tag.rparen, (try t.next()).tag);
    try std.testing.expectEqual(Tag.comma, (try t.next()).tag);
    try std.testing.expectEqual(Tag.cut, (try t.next()).tag);
    try std.testing.expectEqual(Tag.dot, (try t.next()).tag);
}

test "peek does not consume" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var t = Tokenizer.init("a b", arena.allocator());

    const p = try t.peek();
    try std.testing.expectEqualStrings("a", p.text);
    const n = try t.next();
    try std.testing.expectEqualStrings("a", n.text);
    const n2 = try t.next();
    try std.testing.expectEqualStrings("b", n2.text);
}

test "tokenize quoted atom" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var t = Tokenizer.init("'hello world'", arena.allocator());

    const tok = try t.next();
    try std.testing.expectEqual(Tag.atom, tok.tag);
    try std.testing.expectEqualStrings("hello world", tok.text);
}

test "tokenize comment" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var t = Tokenizer.init("a % comment\nb", arena.allocator());

    const t1 = try t.next();
    try std.testing.expectEqualStrings("a", t1.text);
    const t2 = try t.next();
    try std.testing.expectEqualStrings("b", t2.text);
}

test "tokenize empty list atom" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var t = Tokenizer.init("[]", arena.allocator());

    try std.testing.expectEqual(Tag.lbracket, (try t.next()).tag);
    try std.testing.expectEqual(Tag.rbracket, (try t.next()).tag);
}

test "tokenize integer" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var t = Tokenizer.init("42", arena.allocator());

    const tok = try t.next();
    try std.testing.expectEqual(Tag.integer, tok.tag);
    try std.testing.expectEqualStrings("42", tok.text);
}
