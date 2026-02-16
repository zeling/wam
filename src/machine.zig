const std = @import("std");
const cell = @import("cell.zig");
const instruction = @import("instruction.zig");

const Addr = cell.Addr;
const Cell = cell.Cell;
const Functor = cell.Functor;
const Instruction = instruction.Instruction;

pub const Mode = enum { read, write };

pub const MAX_HEAP_SIZE: usize = 4096;
pub const MAX_REGISTERS: usize = 256;
pub const MAX_PDL_SIZE: usize = 1024;
pub const MAX_CODE_SIZE: usize = 4096;
pub const MAX_LABELS: usize = 64;

pub const Machine = struct {
    // Heap
    heap: [MAX_HEAP_SIZE]Cell = @splat(.{ .ref = 0 }),
    h: Addr = 0,

    // Registers (1-indexed; x[0] is unused). Store heap addresses.
    x: [MAX_REGISTERS]Addr = .{0} ** MAX_REGISTERS,

    // Unification state
    mode: Mode = .read,
    s: Addr = 0,
    fail: bool = false,

    // PDL (push-down list for unify)
    pdl: [MAX_PDL_SIZE]Addr = undefined,
    pdl_top: usize = 0,

    // Code area (M1)
    code: [MAX_CODE_SIZE]Instruction = undefined,
    code_len: usize = 0,
    p: usize = 0,
    halt: bool = false,

    // Label table (M1)
    labels: [MAX_LABELS]LabelEntry = undefined,
    label_count: usize = 0,

    const LabelEntry = struct {
        functor: Functor,
        address: usize,
    };

    // =========================================================================
    // Heap helpers
    // =========================================================================

    /// Push a cell onto the heap, return its address, advance H.
    pub fn heapPush(self: *Machine, c: Cell) Addr {
        const addr = self.h;
        self.heap[addr] = c;
        self.h += 1;
        return addr;
    }

    /// Read a cell from the heap.
    pub fn heapGet(self: *const Machine, addr: Addr) Cell {
        return self.heap[addr];
    }

    /// Write a cell to the heap at a specific address.
    pub fn heapSet(self: *Machine, addr: Addr, c: Cell) void {
        self.heap[addr] = c;
    }

    // =========================================================================
    // PDL helpers
    // =========================================================================

    fn pdlPush(self: *Machine, addr: Addr) void {
        self.pdl[self.pdl_top] = addr;
        self.pdl_top += 1;
    }

    fn pdlPop(self: *Machine) Addr {
        self.pdl_top -= 1;
        return self.pdl[self.pdl_top];
    }

    fn pdlEmpty(self: *const Machine) bool {
        return self.pdl_top == 0;
    }

    // =========================================================================
    // Core operations
    // =========================================================================

    /// Follow REF chains to their end.
    pub fn deref(self: *const Machine, addr_init: Addr) Addr {
        var addr = addr_init;
        while (true) {
            switch (self.heap[addr]) {
                .ref => |target| {
                    if (target != addr) {
                        addr = target;
                        continue;
                    }
                },
                else => {},
            }
            return addr;
        }
    }

    /// Bind an unbound REF cell to another address.
    pub fn bind(self: *Machine, a1: Addr, a2: Addr) void {
        const c1 = self.heap[a1];
        const c2 = self.heap[a2];
        if (c1 == .ref and (c2 != .ref or a2 < a1)) {
            self.heap[a1] = .{ .ref = a2 };
        } else {
            self.heap[a2] = .{ .ref = a1 };
        }
    }

    /// Full unification of two heap addresses (iterative UNION/FIND via PDL).
    pub fn unify(self: *Machine, a1: Addr, a2: Addr) void {
        self.pdlPush(a1);
        self.pdlPush(a2);
        self.fail = false;
        while (!self.pdlEmpty() and !self.fail) {
            const d1 = self.deref(self.pdlPop());
            const d2 = self.deref(self.pdlPop());
            if (d1 != d2) {
                const c1 = self.heap[d1];
                const c2 = self.heap[d2];
                if (c1 == .ref or c2 == .ref) {
                    self.bind(d1, d2);
                } else {
                    // Both must be STR cells
                    const f1_addr = switch (c1) {
                        .str => |a| a,
                        else => {
                            self.fail = true;
                            continue;
                        },
                    };
                    const f2_addr = switch (c2) {
                        .str => |a| a,
                        else => {
                            self.fail = true;
                            continue;
                        },
                    };
                    const f1 = switch (self.heap[f1_addr]) {
                        .functor => |f| f,
                        else => {
                            self.fail = true;
                            continue;
                        },
                    };
                    const f2 = switch (self.heap[f2_addr]) {
                        .functor => |f| f,
                        else => {
                            self.fail = true;
                            continue;
                        },
                    };
                    if (f1.eql(f2)) {
                        var i: u8 = 1;
                        while (i <= f1.arity) : (i += 1) {
                            self.pdlPush(f1_addr + i);
                            self.pdlPush(f2_addr + i);
                        }
                    } else {
                        self.fail = true;
                    }
                }
            }
        }
    }

    // =========================================================================
    // M0 query instructions
    // =========================================================================

    /// put_structure f/n, Xi: push STR+functor onto heap, set Xi = H.
    fn execPutStructure(self: *Machine, functor: Functor, xi: u8) void {
        const addr = self.h;
        _ = self.heapPush(.{ .str = addr + 1 });
        _ = self.heapPush(.{ .functor = functor });
        self.x[xi] = addr;
    }

    /// set_variable Xi: push unbound REF onto heap, set Xi = H.
    fn execSetVariable(self: *Machine, xi: u8) void {
        const addr = self.h;
        _ = self.heapPush(.{ .ref = addr });
        self.x[xi] = addr;
    }

    /// set_value Xi: push copy of heap[Xi] onto heap.
    fn execSetValue(self: *Machine, xi: u8) void {
        _ = self.heapPush(self.heap[self.x[xi]]);
    }

    // =========================================================================
    // M0 program instructions
    // =========================================================================

    /// get_structure f/n, Xi: deref Xi, switch to read or write mode.
    fn execGetStructure(self: *Machine, functor: Functor, xi: u8) void {
        const addr = self.deref(self.x[xi]);
        const c = self.heap[addr];
        switch (c) {
            .ref => {
                // Unbound variable: build structure in write mode
                const new_addr = self.h;
                _ = self.heapPush(.{ .str = new_addr + 1 });
                _ = self.heapPush(.{ .functor = functor });
                self.bind(addr, new_addr);
                self.mode = .write;
            },
            .str => |a| {
                // Structure: check functor matches
                switch (self.heap[a]) {
                    .functor => |f| {
                        if (f.eql(functor)) {
                            self.s = a + 1;
                            self.mode = .read;
                        } else {
                            self.fail = true;
                        }
                    },
                    else => self.fail = true,
                }
            },
            else => self.fail = true,
        }
    }

    /// unify_variable Xi: read mode -> Xi=S; write mode -> push unbound REF, Xi=H. S+=1.
    fn execUnifyVariable(self: *Machine, xi: u8) void {
        switch (self.mode) {
            .read => {
                self.x[xi] = self.s;
            },
            .write => {
                const addr = self.h;
                _ = self.heapPush(.{ .ref = addr });
                self.x[xi] = addr;
            },
        }
        self.s += 1;
    }

    /// unify_value Xi: read mode -> unify(Xi, S); write mode -> push heap[Xi]. S+=1.
    fn execUnifyValue(self: *Machine, xi: u8) void {
        switch (self.mode) {
            .read => {
                self.unify(self.x[xi], self.s);
            },
            .write => {
                _ = self.heapPush(self.heap[self.x[xi]]);
            },
        }
        self.s += 1;
    }

    // =========================================================================
    // M1 argument register instructions
    // =========================================================================

    /// put_variable Xn, Ai: push unbound REF, set both Xn and Ai to H.
    fn execPutVariable(self: *Machine, xn: u8, ai: u8) void {
        const addr = self.h;
        _ = self.heapPush(.{ .ref = addr });
        self.x[xn] = addr;
        self.x[ai] = addr;
    }

    /// put_value Xn, Ai: Ai = Xn.
    fn execPutValue(self: *Machine, xn: u8, ai: u8) void {
        self.x[ai] = self.x[xn];
    }

    /// get_variable Xn, Ai: Xn = Ai.
    fn execGetVariable(self: *Machine, xn: u8, ai: u8) void {
        self.x[xn] = self.x[ai];
    }

    /// get_value Xn, Ai: unify(Xn, Ai).
    fn execGetValue(self: *Machine, xn: u8, ai: u8) void {
        self.unify(self.x[xn], self.x[ai]);
    }

    /// call f/n: jump to procedure code.
    fn execCall(self: *Machine, functor: Functor) void {
        if (self.lookupLabel(functor)) |addr| {
            self.p = addr;
        } else {
            self.fail = true;
        }
    }

    /// proceed: halt execution (no CP in Chapter 2).
    fn execProceed(self: *Machine) void {
        self.halt = true;
    }

    // =========================================================================
    // Instruction dispatch
    // =========================================================================

    /// Execute a single instruction.
    pub fn execute(self: *Machine, inst: Instruction) void {
        if (self.fail) return;
        switch (inst) {
            .put_structure => |ps| self.execPutStructure(ps.functor, ps.register),
            .set_variable => |sv| self.execSetVariable(sv.register),
            .set_value => |sv| self.execSetValue(sv.register),
            .get_structure => |gs| self.execGetStructure(gs.functor, gs.register),
            .unify_variable => |uv| self.execUnifyVariable(uv.register),
            .unify_value => |uv| self.execUnifyValue(uv.register),
            .put_variable => |pv| self.execPutVariable(pv.register, pv.argument),
            .put_value => |pv| self.execPutValue(pv.register, pv.argument),
            .get_variable => |gv| self.execGetVariable(gv.register, gv.argument),
            .get_value => |gv| self.execGetValue(gv.register, gv.argument),
            .call => |c| self.execCall(c.functor),
            .proceed => self.execProceed(),
        }
    }

    // =========================================================================
    // Code area / run loop (M1)
    // =========================================================================

    /// Append an instruction to the code area. Returns its address.
    pub fn emit(self: *Machine, inst: Instruction) usize {
        const addr = self.code_len;
        self.code[addr] = inst;
        self.code_len += 1;
        return addr;
    }

    /// Register a label (procedure entry point) for a functor.
    pub fn addLabel(self: *Machine, functor: Functor, address: usize) void {
        self.labels[self.label_count] = .{ .functor = functor, .address = address };
        self.label_count += 1;
    }

    /// Look up the code address for a functor.
    fn lookupLabel(self: *const Machine, functor: Functor) ?usize {
        for (self.labels[0..self.label_count]) |entry| {
            if (entry.functor.eql(functor)) return entry.address;
        }
        return null;
    }

    /// Execute instructions from the code area starting at P until halt or fail.
    pub fn run(self: *Machine) void {
        self.halt = false;
        self.fail = false;
        while (!self.halt and !self.fail) {
            if (self.p >= self.code_len) break;
            const inst = self.code[self.p];
            self.p += 1;
            self.execute(inst);
        }
    }

    // =========================================================================
    // Debug / display
    // =========================================================================

    /// Format a cell as a string for display.
    fn fmtCell(c: Cell, writer: anytype) !void {
        switch (c) {
            .ref => |a| try writer.print("REF({d})", .{a}),
            .str => |a| try writer.print("STR({d})", .{a}),
            .functor => |f| try writer.print("<{s}/{d}>", .{ f.name, f.arity }),
        }
    }

    /// Dump heap contents from 0 to H-1.
    pub fn dumpHeap(self: *const Machine, writer: anytype) !void {
        try writer.print("HEAP (H={d}):\n", .{self.h});
        var i: Addr = 0;
        while (i < self.h) : (i += 1) {
            try writer.print("  [{d:>4}] ", .{i});
            try fmtCell(self.heap[i], writer);
            try writer.print("\n", .{});
        }
    }

    /// Dump registers X1..Xn, showing the heap cell each points to.
    pub fn dumpRegisters(self: *const Machine, n: usize, writer: anytype) !void {
        try writer.print("REGISTERS:\n", .{});
        for (1..n + 1) |i| {
            const addr = self.x[i];
            try writer.print("  X{d} = addr {d} -> ", .{ i, addr });
            try fmtCell(self.heap[addr], writer);
            try writer.print("\n", .{});
        }
    }

    /// Reset machine to initial state.
    pub fn reset(self: *Machine) void {
        self.h = 0;
        self.s = 0;
        self.mode = .read;
        self.fail = false;
        self.halt = false;
        self.pdl_top = 0;
        self.p = 0;
        self.code_len = 0;
        self.label_count = 0;
        self.x = .{0} ** MAX_REGISTERS;
    }
};

// =============================================================================
// Tests
// =============================================================================

test "deref: unbound REF returns same address" {
    var m = Machine{};
    _ = m.heapPush(.{ .ref = 0 }); // heap[0] = REF(0) — unbound
    try std.testing.expectEqual(0, m.deref(0));
}

test "deref: follows REF chain" {
    var m = Machine{};
    _ = m.heapPush(.{ .ref = 1 }); // heap[0] = REF(1)
    _ = m.heapPush(.{ .ref = 2 }); // heap[1] = REF(2)
    _ = m.heapPush(.{ .str = 3 }); // heap[2] = STR(3)
    _ = m.heapPush(.{ .functor = .{ .name = "a", .arity = 0 } }); // heap[3] = a/0
    try std.testing.expectEqual(2, m.deref(0));
}

test "bind: unbound REF to STR" {
    var m = Machine{};
    _ = m.heapPush(.{ .ref = 0 }); // heap[0] = REF(0) — unbound
    _ = m.heapPush(.{ .str = 2 }); // heap[1] = STR(2)
    _ = m.heapPush(.{ .functor = .{ .name = "a", .arity = 0 } }); // heap[2]
    m.bind(0, 1);
    // REF(0) should now point to 1
    try std.testing.expectEqual(Cell{ .ref = 1 }, m.heap[0]);
}

test "bind: two unbound REFs, higher binds to lower" {
    var m = Machine{};
    _ = m.heapPush(.{ .ref = 0 }); // heap[0] = REF(0)
    _ = m.heapPush(.{ .ref = 1 }); // heap[1] = REF(1)
    m.bind(0, 1);
    // Higher address (1) should bind to lower (0)
    try std.testing.expectEqual(Cell{ .ref = 0 }, m.heap[1]);
    // Lower stays self-referential
    try std.testing.expectEqual(Cell{ .ref = 0 }, m.heap[0]);
}

test "unify: variable with structure" {
    var m = Machine{};
    // Build: heap[0] = REF(0) (unbound X)
    _ = m.heapPush(.{ .ref = 0 });
    // Build: heap[1] = STR(2), heap[2] = a/0
    _ = m.heapPush(.{ .str = 2 });
    _ = m.heapPush(.{ .functor = .{ .name = "a", .arity = 0 } });
    m.unify(0, 1);
    try std.testing.expect(!m.fail);
    // X (addr 0) should now deref to addr 1 (the STR cell)
    try std.testing.expectEqual(1, m.deref(0));
}

test "unify: different functors fail" {
    var m = Machine{};
    // f(…) at 0
    _ = m.heapPush(.{ .str = 1 });
    _ = m.heapPush(.{ .functor = .{ .name = "f", .arity = 0 } });
    // g(…) at 2
    _ = m.heapPush(.{ .str = 3 });
    _ = m.heapPush(.{ .functor = .{ .name = "g", .arity = 0 } });
    m.unify(0, 2);
    try std.testing.expect(m.fail);
}

test "unify: nested structures" {
    var m = Machine{};
    // Build f(a): STR(1), f/1, STR(4), a/0  at positions 0..3
    _ = m.heapPush(.{ .str = 1 }); // 0
    _ = m.heapPush(.{ .functor = .{ .name = "f", .arity = 1 } }); // 1
    _ = m.heapPush(.{ .str = 3 }); // 2: subterm cell points to a/0
    _ = m.heapPush(.{ .functor = .{ .name = "a", .arity = 0 } }); // 3

    // Build f(X) where X is unbound: STR(5), f/1, REF(6)  at positions 4..6
    _ = m.heapPush(.{ .str = 5 }); // 4
    _ = m.heapPush(.{ .functor = .{ .name = "f", .arity = 1 } }); // 5
    _ = m.heapPush(.{ .ref = 6 }); // 6: unbound X

    m.unify(0, 4);
    try std.testing.expect(!m.fail);
    // X (at addr 6) should deref to the STR for a (addr 2)
    try std.testing.expectEqual(2, m.deref(6));
}

test "M0: put_structure + set_variable + set_value build term" {
    // Build f(X, Y) on the heap
    var m = Machine{};

    // put_structure f/2, X1
    m.execute(.{ .put_structure = .{ .functor = .{ .name = "f", .arity = 2 }, .register = 1 } });
    // set_variable X2
    m.execute(.{ .set_variable = .{ .register = 2 } });
    // set_variable X3
    m.execute(.{ .set_variable = .{ .register = 3 } });

    // Heap should be: [0]=STR(1), [1]=f/2, [2]=REF(2), [3]=REF(3)
    try std.testing.expectEqual(4, m.h);
    try std.testing.expectEqual(Cell{ .str = 1 }, m.heap[0]);
    try std.testing.expectEqual(Cell{ .functor = .{ .name = "f", .arity = 2 } }, m.heap[1]);
    try std.testing.expect(m.heap[2].isUnbound(2));
    try std.testing.expect(m.heap[3].isUnbound(3));
    try std.testing.expectEqual(0, m.x[1]); // X1 points to STR cell at 0
    try std.testing.expectEqual(2, m.x[2]); // X2 points to REF at 2
    try std.testing.expectEqual(3, m.x[3]); // X3 points to REF at 3
}

test "M0: get_structure in read mode" {
    var m = Machine{};
    // First build f(a) on heap via query instructions
    // put_structure a/0, X2
    m.execute(.{ .put_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 2 } });
    // put_structure f/1, X1
    m.execute(.{ .put_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 1 } });
    // set_value X2
    m.execute(.{ .set_value = .{ .register = 2 } });
    // Heap: [0]=STR(1), [1]=a/0, [2]=STR(3), [3]=f/1, [4]=STR(1) (copy of X2's cell)

    // Now match with get_structure f/1, X1
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 1 } });
    try std.testing.expect(!m.fail);
    try std.testing.expectEqual(Mode.read, m.mode);
    try std.testing.expectEqual(4, m.s); // S points to first subterm after f/1
}

test "M0: get_structure in write mode" {
    var m = Machine{};
    // Heap: [0]=REF(0) — unbound variable
    _ = m.heapPush(.{ .ref = 0 });
    m.x[1] = 0; // X1 points to unbound var

    // get_structure f/2, X1 — should switch to write mode
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 2 }, .register = 1 } });
    try std.testing.expect(!m.fail);
    try std.testing.expectEqual(Mode.write, m.mode);
    // Should have pushed STR + functor onto heap
    try std.testing.expectEqual(Cell{ .str = 2 }, m.heap[1]);
    try std.testing.expectEqual(Cell{ .functor = .{ .name = "f", .arity = 2 } }, m.heap[2]);
    // The unbound var at 0 should now be bound to the new STR at 1
    try std.testing.expectEqual(1, m.deref(0));
}

test "M0: full tutorial example" {
    // Query:   ?- p(Z, h(Z,W), f(W))
    // Program: p(f(X), h(Y, f(a)), Y)
    var m = Machine{};

    // === Query instructions (build bottom-up) ===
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

    // === Program instructions (match top-down) ===
    // get_structure p/3, X1
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "p", .arity = 3 }, .register = 1 } });
    try std.testing.expect(!m.fail);
    // unify_variable X2 (now X2 = first arg of p, i.e., Z's address)
    m.execute(.{ .unify_variable = .{ .register = 2 } });
    // unify_variable X3 (second arg, h(Z,W))
    m.execute(.{ .unify_variable = .{ .register = 3 } });
    // unify_variable X4 (third arg, f(W))
    m.execute(.{ .unify_variable = .{ .register = 4 } });

    // get_structure f/1, X2
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 2 } });
    try std.testing.expect(!m.fail);
    // unify_variable X5 (X in program)
    m.execute(.{ .unify_variable = .{ .register = 5 } });

    // get_structure h/2, X3
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "h", .arity = 2 }, .register = 3 } });
    try std.testing.expect(!m.fail);
    // unify_value X4 (Y = third arg)
    m.execute(.{ .unify_value = .{ .register = 4 } });
    try std.testing.expect(!m.fail);
    // unify_variable X6 (f(a) position)
    m.execute(.{ .unify_variable = .{ .register = 6 } });

    // get_structure f/1, X6
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 6 } });
    try std.testing.expect(!m.fail);
    // unify_variable X7 (a)
    m.execute(.{ .unify_variable = .{ .register = 7 } });

    // get_structure a/0, X7
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 7 } });
    try std.testing.expect(!m.fail);

    // Verify: unification succeeded
    try std.testing.expect(!m.fail);

    // Expected bindings (per Exercise 2.3 of the tutorial):
    //   Z = f(f(a)), W = f(a), X = f(a), Y = f(f(a))
    // Z was allocated at heap[2], W at heap[3].
    const z_addr: Addr = 2;
    const w_addr: Addr = 3;

    // Z should deref to f(f(a)) — outer functor is f/1
    const z_deref = m.deref(z_addr);
    const z_cell = m.heapGet(z_deref);
    try std.testing.expect(z_cell == .str);
    const z_functor = m.heapGet(z_cell.str);
    try std.testing.expect(z_functor == .functor);
    try std.testing.expect(z_functor.functor.eql(.{ .name = "f", .arity = 1 }));
    // Z's subterm should also be f/1 (i.e., f(a))
    const z_sub = m.deref(z_cell.str + 1);
    const z_sub_cell = m.heapGet(z_sub);
    try std.testing.expect(z_sub_cell == .str);
    const z_sub_functor = m.heapGet(z_sub_cell.str);
    try std.testing.expect(z_sub_functor == .functor);
    try std.testing.expect(z_sub_functor.functor.eql(.{ .name = "f", .arity = 1 }));

    // W should deref to f(a) — functor f/1, subterm a/0
    const w_deref = m.deref(w_addr);
    const w_cell = m.heapGet(w_deref);
    try std.testing.expect(w_cell == .str);
    const w_functor = m.heapGet(w_cell.str);
    try std.testing.expect(w_functor == .functor);
    try std.testing.expect(w_functor.functor.eql(.{ .name = "f", .arity = 1 }));
    // W's subterm should be a/0
    const w_sub = m.deref(w_cell.str + 1);
    const w_sub_cell = m.heapGet(w_sub);
    try std.testing.expect(w_sub_cell == .str);
    const w_sub_functor = m.heapGet(w_sub_cell.str);
    try std.testing.expect(w_sub_functor == .functor);
    try std.testing.expect(w_sub_functor.functor.eql(.{ .name = "a", .arity = 0 }));
}

test "M1: call and proceed" {
    var m = Machine{};

    // Program: p(a). compiled as:
    //   p/1: get_structure a/0, A1
    //        proceed
    const label_addr = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "p", .arity = 1 }, label_addr);

    // Query: ?- p(a). compiled as:
    //   put_structure a/0, A1
    //   call p/1
    _ = m.emit(.{ .put_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    // Run from the query code (instruction 2)
    m.p = 2;
    m.run();

    try std.testing.expect(!m.fail);
    try std.testing.expect(m.halt);
}

test "M1: call with unification" {
    var m = Machine{};

    // Program: p(f(a)). compiled as:
    //   p/1: get_structure f/1, A1
    //        unify_variable X2
    //        get_structure a/0, X2
    //        proceed
    const label_addr = m.emit(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 1 } });
    _ = m.emit(.{ .unify_variable = .{ .register = 2 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 2 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "p", .arity = 1 }, label_addr);

    // Query: ?- p(X). compiled as:
    //   put_variable X1, A1
    //   call p/1
    const q_start = m.emit(.{ .put_variable = .{ .register = 1, .argument = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();

    try std.testing.expect(!m.fail);
    try std.testing.expect(m.halt);

    // X (at the heap address stored in x[1]) should deref to f(a)
    const x_deref = m.deref(m.x[1]);
    const x_cell = m.heapGet(x_deref);
    try std.testing.expect(x_cell == .str);
    const x_functor = m.heapGet(x_cell.str);
    try std.testing.expect(x_functor == .functor);
    try std.testing.expect(x_functor.functor.eql(.{ .name = "f", .arity = 1 }));
}
