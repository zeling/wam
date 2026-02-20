const std = @import("std");
const cell = @import("cell.zig");
const instruction = @import("instruction.zig");

const Addr = cell.Addr;
const Cell = cell.Cell;
const Functor = cell.Functor;
const Instruction = instruction.Instruction;
const RegRef = instruction.RegRef;
const ConstEntry = instruction.ConstEntry;
const StructEntry = instruction.StructEntry;

pub const Mode = enum { read, write };

pub const MAX_HEAP_SIZE: usize = 4096;
pub const MAX_REGISTERS: usize = 256;
pub const MAX_PDL_SIZE: usize = 1024;
pub const MAX_CODE_SIZE: usize = 4096;
pub const MAX_LABELS: usize = 64;
pub const MAX_STACK_SIZE: usize = 8192;
pub const MAX_TRAIL_SIZE: usize = 4096;

/// Environment frame layout on stack (definitive per Ch 5.7):
///   stack[e + 0] = CE  (continuation environment — previous E)
///   stack[e + 1] = CP  (continuation point — return address)
///   stack[e + 2..] = Y1..YN  (permanent variables)
/// The size N is derived dynamically from CODE[STACK[E+1] - 1] (the n argument
/// of the call instruction preceding the continuation point).
const ENV_CE: usize = 0;
const ENV_CP: usize = 1;
const ENV_Y_START: usize = 2;

/// Choice point frame layout on stack:
///   stack[b + 0]       = N   (number of argument registers saved)
///   stack[b + 1..N]    = A1..AN
///   stack[b + N + 1]   = CE  (continuation environment)
///   stack[b + N + 2]   = CP  (continuation pointer)
///   stack[b + N + 3]   = B   (previous choice point)
///   stack[b + N + 4]   = BP  (next clause — code address)
///   stack[b + N + 5]   = TR  (trail pointer)
///   stack[b + N + 6]   = H   (heap pointer)
///   stack[b + N + 7]   = B0  (cut register)
const CP_N: usize = 0;
// A1..AN at offsets 1..N
// Then fixed fields at N+1..N+7:
const CP_CE_OFF: usize = 1;
const CP_CP_OFF: usize = 2;
const CP_B_OFF: usize = 3;
const CP_BP_OFF: usize = 4;
const CP_TR_OFF: usize = 5;
const CP_H_OFF: usize = 6;
const CP_B0_OFF: usize = 7;
const CP_FIXED_FIELDS: usize = 8; // total fixed overhead = N slot + 7 saved fields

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

    // Code area
    code: [MAX_CODE_SIZE]Instruction = undefined,
    code_len: usize = 0,
    p: usize = 0,
    cp: usize = 0,
    halt: bool = false,

    // Label table
    labels: [MAX_LABELS]LabelEntry = undefined,
    label_count: usize = 0,

    // Stack
    stack: [MAX_STACK_SIZE]Addr = .{0} ** MAX_STACK_SIZE,
    e: Addr = 0,

    // Choice point registers (Chapter 4)
    b: Addr = 0, // current choice point
    hb: Addr = 0, // heap pointer at latest choice point
    b0: Addr = 0, // cut register (B at call time)
    num_of_args: u8 = 0,

    // Trail (Chapter 4)
    trail: [MAX_TRAIL_SIZE]Addr = .{0} ** MAX_TRAIL_SIZE,
    tr: Addr = 0,

    const LabelEntry = struct {
        functor: Functor,
        address: usize,
    };

    // =========================================================================
    // Heap helpers
    // =========================================================================

    pub fn heapPush(self: *Machine, c: Cell) Addr {
        const addr = self.h;
        self.heap[addr] = c;
        self.h += 1;
        return addr;
    }

    pub fn heapGet(self: *const Machine, addr: Addr) Cell {
        return self.heap[addr];
    }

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
    // Register access (X and Y)
    // =========================================================================

    fn getReg(self: *const Machine, reg: RegRef) Addr {
        return switch (reg) {
            .x => |i| self.x[i],
            .y => |i| self.stackGetY(i),
        };
    }

    fn setReg(self: *Machine, reg: RegRef, val: Addr) void {
        switch (reg) {
            .x => |i| self.x[i] = val,
            .y => |i| self.stackSetY(i, val),
        }
    }

    // =========================================================================
    // Stack helpers
    // =========================================================================

    fn stackGetY(self: *const Machine, yi: u8) Addr {
        return self.stack[self.e + ENV_Y_START + yi - 1];
    }

    fn stackSetY(self: *Machine, yi: u8, val: Addr) void {
        self.stack[self.e + ENV_Y_START + yi - 1] = val;
    }

    /// Derive the number of permanent variables in the environment at e_addr.
    /// Per Ch 5.7, the CP slot points to the instruction after "call f/n, N".
    /// The N (env size) is the .n field of that call instruction.
    fn envN(self: *const Machine, e_addr: Addr) usize {
        const cp_val = self.stack[e_addr + ENV_CP];
        if (cp_val == 0) return 0;
        // The call instruction is at cp_val - 1.
        const call_inst = self.code[cp_val - 1];
        return switch (call_inst) {
            .call => |c| c.n,
            else => 0,
        };
    }

    /// Size of the environment frame at e_addr.
    fn envSize(self: *const Machine, e_addr: Addr) usize {
        return ENV_Y_START + self.envN(e_addr);
    }

    /// Size of the choice point frame at b_addr.
    fn choiceSize(self: *const Machine, b_addr: Addr) usize {
        const n = self.stack[b_addr + CP_N];
        return n + CP_FIXED_FIELDS;
    }

    /// Compute the top of stack (next free address) considering both E and B.
    fn stackTop(self: *const Machine) Addr {
        if (self.e == 0 and self.b == 0) return 1;
        // For the current environment, use the current CP to determine
        // the number of live Y registers (not the saved CP from allocate,
        // which refers to the outer caller's N).
        const e_top: Addr = if (self.e == 0) 0 else blk: {
            const current_n: usize = if (self.cp == 0) 0 else switch (self.code[self.cp - 1]) {
                .call => |c| c.n,
                else => 0,
            };
            const saved_n = self.envN(self.e);
            break :blk @intCast(self.e + ENV_Y_START + @max(current_n, saved_n));
        };
        const b_top: Addr = if (self.b == 0) 0 else @intCast(self.b + self.choiceSize(self.b));
        return @max(e_top, b_top);
    }

    // =========================================================================
    // Trail operations (Chapter 4)
    // =========================================================================

    /// Record a conditional binding in the trail.
    fn trailPush(self: *Machine, addr: Addr) void {
        // Trail if the variable is older than the current choice point.
        // A heap variable needs trailing if addr < HB.
        // A stack variable needs trailing if addr < B.
        if ((addr < self.hb) or (self.h <= addr and addr < self.b)) {
            self.trail[self.tr] = addr;
            self.tr += 1;
        }
    }

    /// Unwind the trail from saved_tr to current tr, resetting variables.
    fn unwindTrail(self: *Machine, saved_tr: Addr) void {
        var i = saved_tr;
        while (i < self.tr) : (i += 1) {
            const addr = self.trail[i];
            // Reset to unbound REF (handles both REF-bound and CON-bound cases)
            self.heap[addr] = .{ .ref = addr };
        }
    }

    // =========================================================================
    // Core operations
    // =========================================================================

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

    /// Bind an unbound REF cell to another address, with trailing.
    pub fn bind(self: *Machine, a1: Addr, a2: Addr) void {
        const c1 = self.heap[a1];
        const c2 = self.heap[a2];
        if (c1 == .ref and (c2 != .ref or a2 < a1)) {
            self.heap[a1] = .{ .ref = a2 };
            self.trailPush(a1);
        } else {
            self.heap[a2] = .{ .ref = a1 };
            self.trailPush(a2);
        }
    }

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
                } else if (c1 == .con and c2 == .con) {
                    if (!std.mem.eql(u8, c1.con, c2.con)) {
                        self.fail = true;
                    }
                } else if (c1 == .lis and c2 == .lis) {
                    self.pdlPush(c1.lis);
                    self.pdlPush(c2.lis);
                    self.pdlPush(c1.lis + 1);
                    self.pdlPush(c2.lis + 1);
                } else if (c1 == .str and c2 == .str) {
                    const f1 = switch (self.heap[c1.str]) {
                        .functor => |f| f,
                        else => {
                            self.fail = true;
                            continue;
                        },
                    };
                    const f2 = switch (self.heap[c2.str]) {
                        .functor => |f| f,
                        else => {
                            self.fail = true;
                            continue;
                        },
                    };
                    if (f1.eql(f2)) {
                        var i: u8 = 1;
                        while (i <= f1.arity) : (i += 1) {
                            self.pdlPush(c1.str + i);
                            self.pdlPush(c2.str + i);
                        }
                    } else {
                        self.fail = true;
                    }
                } else {
                    self.fail = true;
                }
            }
        }
    }

    /// Backtrack: restore state from the current choice point.
    fn backtrack(self: *Machine) void {
        if (self.b == 0) {
            // No choice point — terminal failure
            self.fail = true;
            return;
        }
        self.b0 = self.stack[self.b + self.stack[self.b] + CP_B0_OFF];
        self.p = self.stack[self.b + self.stack[self.b] + CP_BP_OFF];
        self.fail = false;
    }

    // =========================================================================
    // M0 query instructions
    // =========================================================================

    fn execPutStructure(self: *Machine, functor: Functor, xi: u8) void {
        const addr = self.h;
        _ = self.heapPush(.{ .str = addr + 1 });
        _ = self.heapPush(.{ .functor = functor });
        self.x[xi] = addr;
    }

    fn execSetVariable(self: *Machine, reg: RegRef) void {
        const addr = self.h;
        _ = self.heapPush(.{ .ref = addr });
        self.setReg(reg, addr);
    }

    fn execSetValue(self: *Machine, reg: RegRef) void {
        _ = self.heapPush(self.heap[self.getReg(reg)]);
    }

    // =========================================================================
    // M0 program instructions
    // =========================================================================

    fn execGetStructure(self: *Machine, functor: Functor, xi: u8) void {
        const addr = self.deref(self.x[xi]);
        const c = self.heap[addr];
        switch (c) {
            .ref => {
                const new_addr = self.h;
                _ = self.heapPush(.{ .str = new_addr + 1 });
                _ = self.heapPush(.{ .functor = functor });
                self.bind(addr, new_addr);
                self.mode = .write;
            },
            .str => |a| {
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

    fn execUnifyVariable(self: *Machine, reg: RegRef) void {
        switch (self.mode) {
            .read => {
                self.setReg(reg, self.s);
            },
            .write => {
                const addr = self.h;
                _ = self.heapPush(.{ .ref = addr });
                self.setReg(reg, addr);
            },
        }
        self.s += 1;
    }

    fn execUnifyValue(self: *Machine, reg: RegRef) void {
        switch (self.mode) {
            .read => {
                self.unify(self.getReg(reg), self.s);
            },
            .write => {
                _ = self.heapPush(self.heap[self.getReg(reg)]);
            },
        }
        self.s += 1;
    }

    // =========================================================================
    // Argument register instructions
    // =========================================================================

    fn execPutVariable(self: *Machine, reg: RegRef, ai: u8) void {
        const addr = self.h;
        _ = self.heapPush(.{ .ref = addr });
        self.setReg(reg, addr);
        self.x[ai] = addr;
    }

    fn execPutValue(self: *Machine, reg: RegRef, ai: u8) void {
        self.x[ai] = self.getReg(reg);
    }

    fn execGetVariable(self: *Machine, reg: RegRef, ai: u8) void {
        self.setReg(reg, self.x[ai]);
    }

    fn execGetValue(self: *Machine, reg: RegRef, ai: u8) void {
        self.unify(self.getReg(reg), self.x[ai]);
    }

    // =========================================================================
    // Control instructions
    // =========================================================================

    fn execCall(self: *Machine, functor: Functor) void {
        if (self.lookupLabel(functor)) |addr| {
            self.cp = self.p;
            self.num_of_args = functor.arity;
            self.b0 = self.b;
            self.p = addr;
        } else {
            self.fail = true;
        }
    }

    fn execProceed(self: *Machine) void {
        self.p = self.cp;
    }

    fn execAllocate(self: *Machine) void {
        const new_e = self.stackTop();
        self.stack[new_e + ENV_CE] = self.e;
        self.stack[new_e + ENV_CP] = @intCast(self.cp);
        self.e = new_e;
    }

    /// LCO-compatible deallocate: sets CP (not P) from continuation,
    /// then restores E and advances P.
    fn execDeallocate(self: *Machine) void {
        self.cp = self.stack[self.e + ENV_CP];
        self.e = self.stack[self.e + ENV_CE];
    }

    // =========================================================================
    // Choice instructions (Chapter 4)
    // =========================================================================

    /// try_me_else L: create a choice point, set BP = L.
    fn execTryMeElse(self: *Machine, label: usize) void {
        const new_b = self.stackTop();
        const n: Addr = self.num_of_args;
        self.stack[new_b + CP_N] = n;
        // Save argument registers A1..AN
        var i: Addr = 1;
        while (i <= n) : (i += 1) {
            self.stack[new_b + i] = self.x[i];
        }
        self.stack[new_b + n + CP_CE_OFF] = self.e;
        self.stack[new_b + n + CP_CP_OFF] = @intCast(self.cp);
        self.stack[new_b + n + CP_B_OFF] = self.b;
        self.stack[new_b + n + CP_BP_OFF] = @intCast(label);
        self.stack[new_b + n + CP_TR_OFF] = self.tr;
        self.stack[new_b + n + CP_H_OFF] = self.h;
        self.stack[new_b + n + CP_B0_OFF] = self.b0;
        self.b = new_b;
        self.hb = self.h;
    }

    /// retry_me_else L: restore state from choice point, set BP = L.
    fn execRetryMeElse(self: *Machine, label: usize) void {
        const n = self.stack[self.b + CP_N];
        // Restore argument registers
        var i: Addr = 1;
        while (i <= n) : (i += 1) {
            self.x[i] = self.stack[self.b + i];
        }
        self.e = self.stack[self.b + n + CP_CE_OFF];
        self.cp = self.stack[self.b + n + CP_CP_OFF];
        self.stack[self.b + n + CP_BP_OFF] = @intCast(label);
        self.unwindTrail(self.stack[self.b + n + CP_TR_OFF]);
        self.tr = self.stack[self.b + n + CP_TR_OFF];
        self.h = @intCast(self.stack[self.b + n + CP_H_OFF]);
        self.hb = self.h;
    }

    /// trust_me: restore state from choice point, then discard it.
    fn execTrustMe(self: *Machine) void {
        const n = self.stack[self.b + CP_N];
        // Restore argument registers
        var i: Addr = 1;
        while (i <= n) : (i += 1) {
            self.x[i] = self.stack[self.b + i];
        }
        self.e = self.stack[self.b + n + CP_CE_OFF];
        self.cp = self.stack[self.b + n + CP_CP_OFF];
        self.unwindTrail(self.stack[self.b + n + CP_TR_OFF]);
        self.tr = self.stack[self.b + n + CP_TR_OFF];
        self.h = @intCast(self.stack[self.b + n + CP_H_OFF]);
        self.b = self.stack[self.b + n + CP_B_OFF];
        self.hb = if (self.b == 0) 0 else @intCast(self.stack[self.b + self.stack[self.b] + CP_H_OFF]);
    }

    // =========================================================================
    // Execute (LCO) — Chapter 5.5
    // =========================================================================

    fn execExecute(self: *Machine, functor: Functor) void {
        if (self.lookupLabel(functor)) |addr| {
            self.num_of_args = functor.arity;
            self.b0 = self.b;
            self.p = addr;
        } else {
            self.fail = true;
        }
    }

    // =========================================================================
    // Constant instructions — Chapter 5.1-5.2
    // =========================================================================

    fn execPutConstant(self: *Machine, name: []const u8, xi: u8) void {
        self.x[xi] = self.heapPush(.{ .con = name });
    }

    fn execGetConstant(self: *Machine, name: []const u8, xi: u8) void {
        const addr = self.deref(self.x[xi]);
        const c = self.heap[addr];
        switch (c) {
            .ref => {
                self.heap[addr] = .{ .con = name };
                self.trailPush(addr);
            },
            .con => |n| {
                if (!std.mem.eql(u8, n, name)) self.fail = true;
            },
            else => self.fail = true,
        }
    }

    fn execSetConstant(self: *Machine, name: []const u8) void {
        _ = self.heapPush(.{ .con = name });
    }

    fn execUnifyConstant(self: *Machine, name: []const u8) void {
        switch (self.mode) {
            .read => {
                const addr = self.deref(self.s);
                const c = self.heap[addr];
                switch (c) {
                    .ref => {
                        self.heap[addr] = .{ .con = name };
                        self.trailPush(addr);
                    },
                    .con => |n| {
                        if (!std.mem.eql(u8, n, name)) self.fail = true;
                    },
                    else => self.fail = true,
                }
            },
            .write => {
                _ = self.heapPush(.{ .con = name });
            },
        }
        self.s += 1;
    }

    // =========================================================================
    // List instructions — Chapter 5.2
    // =========================================================================

    /// put_list Xi: set Xi to <LIS, H>. The next two set instructions
    /// will fill in head (at H) and tail (at H+1).
    fn execPutList(self: *Machine, xi: u8) void {
        // Store a LIS cell on the heap pointing to where head will be written.
        const addr = self.h;
        _ = self.heapPush(.{ .lis = addr + 1 });
        self.x[xi] = addr;
    }

    /// get_list Xi: match/build list from Xi.
    fn execGetList(self: *Machine, xi: u8) void {
        const addr = self.deref(self.x[xi]);
        const c = self.heap[addr];
        switch (c) {
            .ref => {
                // Write mode: create a list cell
                const new_addr = self.h;
                _ = self.heapPush(.{ .lis = new_addr + 1 });
                self.bind(addr, new_addr);
                self.mode = .write;
            },
            .lis => |a| {
                // Read mode: set S to point to the first element
                self.s = a;
                self.mode = .read;
            },
            else => self.fail = true,
        }
    }

    // =========================================================================
    // Anonymous variable instructions — Chapter 5.2
    // =========================================================================

    fn execSetVoid(self: *Machine, n: u8) void {
        var i: u8 = 0;
        while (i < n) : (i += 1) {
            const addr = self.h;
            _ = self.heapPush(.{ .ref = addr });
        }
    }

    fn execUnifyVoid(self: *Machine, n: u8) void {
        switch (self.mode) {
            .read => self.s += n,
            .write => {
                var i: u8 = 0;
                while (i < n) : (i += 1) {
                    const addr = self.h;
                    _ = self.heapPush(.{ .ref = addr });
                }
            },
        }
    }

    // =========================================================================
    // Unsafe variable instructions — Chapter 5.8
    // =========================================================================

    fn execPutUnsafeValue(self: *Machine, reg: RegRef, ai: u8) void {
        const addr = self.deref(self.getReg(reg));
        if (addr >= self.e) {
            // Variable is in current environment — globalize it
            const new_addr = self.h;
            _ = self.heapPush(.{ .ref = new_addr });
            self.bind(addr, new_addr);
            self.x[ai] = new_addr;
        } else {
            self.x[ai] = addr;
        }
    }

    fn execSetLocalValue(self: *Machine, reg: RegRef) void {
        const addr = self.deref(self.getReg(reg));
        if (addr >= self.e) {
            // Stack variable — globalize
            const new_addr = self.h;
            _ = self.heapPush(.{ .ref = new_addr });
            self.bind(addr, new_addr);
        } else {
            _ = self.heapPush(self.heap[addr]);
        }
    }

    fn execUnifyLocalValue(self: *Machine, reg: RegRef) void {
        switch (self.mode) {
            .read => {
                self.unify(self.getReg(reg), self.s);
            },
            .write => {
                const addr = self.deref(self.getReg(reg));
                if (addr >= self.e) {
                    const new_addr = self.h;
                    _ = self.heapPush(.{ .ref = new_addr });
                    self.bind(addr, new_addr);
                } else {
                    _ = self.heapPush(self.heap[addr]);
                }
            },
        }
        self.s += 1;
    }

    // =========================================================================
    // Indexing instructions — Chapter 5.10
    // =========================================================================

    fn execSwitchOnTerm(self: *Machine, v: usize, c: usize, l: usize, s: usize) void {
        const addr = self.deref(self.x[1]);
        const cell_val = self.heap[addr];
        self.p = switch (cell_val) {
            .ref => v,
            .con => c,
            .lis => l,
            .str => s,
            .functor => v, // shouldn't happen, treat as variable
        };
    }

    fn execSwitchOnConstant(self: *Machine, table: []const ConstEntry) void {
        const addr = self.deref(self.x[1]);
        const cell_val = self.heap[addr];
        switch (cell_val) {
            .con => |name| {
                for (table) |entry| {
                    if (std.mem.eql(u8, entry.name, name)) {
                        self.p = entry.label;
                        return;
                    }
                }
                self.fail = true;
                self.backtrack();
            },
            else => {
                self.fail = true;
                self.backtrack();
            },
        }
    }

    fn execSwitchOnStructure(self: *Machine, table: []const StructEntry) void {
        const addr = self.deref(self.x[1]);
        const cell_val = self.heap[addr];
        switch (cell_val) {
            .str => |a| {
                switch (self.heap[a]) {
                    .functor => |f| {
                        for (table) |entry| {
                            if (entry.functor.eql(f)) {
                                self.p = entry.label;
                                return;
                            }
                        }
                        self.fail = true;
                        self.backtrack();
                    },
                    else => {
                        self.fail = true;
                        self.backtrack();
                    },
                }
            },
            else => {
                self.fail = true;
                self.backtrack();
            },
        }
    }

    /// try L: like try_me_else but jumps to L, saving next instruction as alternative.
    fn execTry(self: *Machine, label: usize) void {
        const new_b = self.stackTop();
        const n: Addr = self.num_of_args;
        self.stack[new_b + CP_N] = n;
        var i: Addr = 1;
        while (i <= n) : (i += 1) {
            self.stack[new_b + i] = self.x[i];
        }
        self.stack[new_b + n + CP_CE_OFF] = self.e;
        self.stack[new_b + n + CP_CP_OFF] = @intCast(self.cp);
        self.stack[new_b + n + CP_B_OFF] = self.b;
        self.stack[new_b + n + CP_BP_OFF] = @intCast(self.p); // next instruction
        self.stack[new_b + n + CP_TR_OFF] = self.tr;
        self.stack[new_b + n + CP_H_OFF] = self.h;
        self.stack[new_b + n + CP_B0_OFF] = self.b0;
        self.b = new_b;
        self.hb = self.h;
        self.p = label;
    }

    /// retry L: like retry_me_else but jumps to L, saving next instruction as alternative.
    fn execRetry(self: *Machine, label: usize) void {
        const n = self.stack[self.b + CP_N];
        var i: Addr = 1;
        while (i <= n) : (i += 1) {
            self.x[i] = self.stack[self.b + i];
        }
        self.e = self.stack[self.b + n + CP_CE_OFF];
        self.cp = self.stack[self.b + n + CP_CP_OFF];
        self.stack[self.b + n + CP_BP_OFF] = @intCast(self.p); // next instruction
        self.unwindTrail(self.stack[self.b + n + CP_TR_OFF]);
        self.tr = self.stack[self.b + n + CP_TR_OFF];
        self.h = @intCast(self.stack[self.b + n + CP_H_OFF]);
        self.hb = self.h;
        self.p = label;
    }

    /// trust L: like trust_me but jumps to L.
    fn execTrust(self: *Machine, label: usize) void {
        const n = self.stack[self.b + CP_N];
        var i: Addr = 1;
        while (i <= n) : (i += 1) {
            self.x[i] = self.stack[self.b + i];
        }
        self.e = self.stack[self.b + n + CP_CE_OFF];
        self.cp = self.stack[self.b + n + CP_CP_OFF];
        self.unwindTrail(self.stack[self.b + n + CP_TR_OFF]);
        self.tr = self.stack[self.b + n + CP_TR_OFF];
        self.h = @intCast(self.stack[self.b + n + CP_H_OFF]);
        self.b = self.stack[self.b + n + CP_B_OFF];
        self.hb = if (self.b == 0) 0 else @intCast(self.stack[self.b + self.stack[self.b] + CP_H_OFF]);
        self.p = label;
    }

    // =========================================================================
    // Cut instructions — Chapter 5.11
    // =========================================================================

    /// Tidy the trail: remove entries between old_tr and self.tr that are
    /// no longer conditional (addresses >= HB for heap vars, >= B for stack vars).
    fn tidyTrail(self: *Machine) void {
        var i = self.stack[self.b + self.stack[self.b] + CP_TR_OFF];
        while (i < self.tr) {
            const addr = self.trail[i];
            if ((addr < self.hb) or (self.h <= addr and addr < self.b)) {
                i += 1;
            } else {
                // Remove this entry by replacing with the last
                self.tr -= 1;
                self.trail[i] = self.trail[self.tr];
            }
        }
    }

    fn execNeckCut(self: *Machine) void {
        if (self.b > self.b0) {
            self.b = self.b0;
            self.hb = if (self.b == 0) 0 else @intCast(self.stack[self.b + self.stack[self.b] + CP_H_OFF]);
            self.tidyTrail();
        }
    }

    fn execGetLevel(self: *Machine, reg: RegRef) void {
        self.setReg(reg, self.b0);
    }

    fn execCut(self: *Machine, reg: RegRef) void {
        const saved_b = self.getReg(reg);
        if (self.b > saved_b) {
            self.b = saved_b;
            self.hb = if (self.b == 0) 0 else @intCast(self.stack[self.b + self.stack[self.b] + CP_H_OFF]);
            self.tidyTrail();
        }
    }

    // =========================================================================
    // Instruction dispatch
    // =========================================================================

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
            .execute => |ex| self.execExecute(ex.functor),
            .allocate => self.execAllocate(),
            .deallocate => self.execDeallocate(),
            .try_me_else => |t| self.execTryMeElse(t.label),
            .retry_me_else => |r| self.execRetryMeElse(r.label),
            .trust_me => self.execTrustMe(),
            .put_constant => |pc| self.execPutConstant(pc.name, pc.register),
            .get_constant => |gc| self.execGetConstant(gc.name, gc.register),
            .set_constant => |sc| self.execSetConstant(sc.name),
            .unify_constant => |uc| self.execUnifyConstant(uc.name),
            .put_list => |pl| self.execPutList(pl.register),
            .get_list => |gl| self.execGetList(gl.register),
            .set_void => |sv| self.execSetVoid(sv.n),
            .unify_void => |uv| self.execUnifyVoid(uv.n),
            .put_unsafe_value => |pu| self.execPutUnsafeValue(pu.register, pu.argument),
            .set_local_value => |sl| self.execSetLocalValue(sl.register),
            .unify_local_value => |ul| self.execUnifyLocalValue(ul.register),
            .switch_on_term => |st| self.execSwitchOnTerm(st.v, st.c, st.l, st.s),
            .switch_on_constant => |sc| self.execSwitchOnConstant(sc.table),
            .switch_on_structure => |ss| self.execSwitchOnStructure(ss.table),
            .@"try" => |t| self.execTry(t.label),
            .retry => |r| self.execRetry(r.label),
            .trust => |t| self.execTrust(t.label),
            .neck_cut => self.execNeckCut(),
            .get_level => |gl| self.execGetLevel(gl.register),
            .cut => |c| self.execCut(c.register),
        }
    }

    // =========================================================================
    // Code area / run loop
    // =========================================================================

    pub fn emit(self: *Machine, inst: Instruction) usize {
        const addr = self.code_len;
        self.code[addr] = inst;
        self.code_len += 1;
        return addr;
    }

    pub fn addLabel(self: *Machine, functor: Functor, address: usize) void {
        self.labels[self.label_count] = .{ .functor = functor, .address = address };
        self.label_count += 1;
    }

    fn lookupLabel(self: *const Machine, functor: Functor) ?usize {
        for (self.labels[0..self.label_count]) |entry| {
            if (entry.functor.eql(functor)) return entry.address;
        }
        return null;
    }

    /// Execute instructions from the code area starting at P until halt or fail.
    pub fn run(self: *Machine) void {
        self.cp = self.code_len;
        self.continueExec();
    }

    /// Resume execution from current P without reinitializing CP.
    /// Used after forceRetry() to continue searching for solutions.
    pub fn continueExec(self: *Machine) void {
        self.halt = false;
        self.fail = false;
        while (!self.halt) {
            if (self.p >= self.code_len) break;
            const inst = self.code[self.p];
            self.p += 1;
            self.execute(inst);
            if (self.fail) {
                self.backtrack();
                if (self.fail) break;
            }
        }
    }

    /// Force backtracking to find the next solution.
    /// Returns true if a choice point was available (call resume() next),
    /// false if no more solutions exist.
    pub fn forceRetry(self: *Machine) bool {
        if (self.b == 0) return false;
        self.backtrack();
        return !self.fail;
    }

    // =========================================================================
    // Debug / display
    // =========================================================================

    fn fmtCell(c: Cell, writer: anytype) !void {
        switch (c) {
            .ref => |a| try writer.print("REF({d})", .{a}),
            .str => |a| try writer.print("STR({d})", .{a}),
            .functor => |f| try writer.print("<{s}/{d}>", .{ f.name, f.arity }),
            .con => |name| try writer.print("CON({s})", .{name}),
            .lis => |a| try writer.print("LIS({d})", .{a}),
        }
    }

    pub fn dumpHeap(self: *const Machine, writer: anytype) !void {
        try writer.print("HEAP (H={d}):\n", .{self.h});
        var i: Addr = 0;
        while (i < self.h) : (i += 1) {
            try writer.print("  [{d:>4}] ", .{i});
            try fmtCell(self.heap[i], writer);
            try writer.print("\n", .{});
        }
    }

    pub fn dumpRegisters(self: *const Machine, n: usize, writer: anytype) !void {
        try writer.print("REGISTERS:\n", .{});
        for (1..n + 1) |i| {
            const addr = self.x[i];
            try writer.print("  X{d} = addr {d} -> ", .{ i, addr });
            try fmtCell(self.heap[addr], writer);
            try writer.print("\n", .{});
        }
    }

    pub fn dumpStack(self: *const Machine, writer: anytype) !void {
        try writer.print("STACK (E={d}, B={d}):\n", .{ self.e, self.b });
    }

    pub fn reset(self: *Machine) void {
        self.h = 0;
        self.s = 0;
        self.mode = .read;
        self.fail = false;
        self.halt = false;
        self.pdl_top = 0;
        self.p = 0;
        self.cp = 0;
        self.e = 0;
        self.b = 0;
        self.hb = 0;
        self.b0 = 0;
        self.num_of_args = 0;
        self.tr = 0;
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
    _ = m.heapPush(.{ .ref = 0 });
    try std.testing.expectEqual(0, m.deref(0));
}

test "deref: follows REF chain" {
    var m = Machine{};
    _ = m.heapPush(.{ .ref = 1 });
    _ = m.heapPush(.{ .ref = 2 });
    _ = m.heapPush(.{ .str = 3 });
    _ = m.heapPush(.{ .functor = .{ .name = "a", .arity = 0 } });
    try std.testing.expectEqual(2, m.deref(0));
}

test "bind: unbound REF to STR" {
    var m = Machine{};
    _ = m.heapPush(.{ .ref = 0 });
    _ = m.heapPush(.{ .str = 2 });
    _ = m.heapPush(.{ .functor = .{ .name = "a", .arity = 0 } });
    m.bind(0, 1);
    try std.testing.expectEqual(Cell{ .ref = 1 }, m.heap[0]);
}

test "bind: two unbound REFs, higher binds to lower" {
    var m = Machine{};
    _ = m.heapPush(.{ .ref = 0 });
    _ = m.heapPush(.{ .ref = 1 });
    m.bind(0, 1);
    try std.testing.expectEqual(Cell{ .ref = 0 }, m.heap[1]);
    try std.testing.expectEqual(Cell{ .ref = 0 }, m.heap[0]);
}

test "unify: variable with structure" {
    var m = Machine{};
    _ = m.heapPush(.{ .ref = 0 });
    _ = m.heapPush(.{ .str = 2 });
    _ = m.heapPush(.{ .functor = .{ .name = "a", .arity = 0 } });
    m.unify(0, 1);
    try std.testing.expect(!m.fail);
    try std.testing.expectEqual(1, m.deref(0));
}

test "unify: different functors fail" {
    var m = Machine{};
    _ = m.heapPush(.{ .str = 1 });
    _ = m.heapPush(.{ .functor = .{ .name = "f", .arity = 0 } });
    _ = m.heapPush(.{ .str = 3 });
    _ = m.heapPush(.{ .functor = .{ .name = "g", .arity = 0 } });
    m.unify(0, 2);
    try std.testing.expect(m.fail);
}

test "unify: nested structures" {
    var m = Machine{};
    _ = m.heapPush(.{ .str = 1 });
    _ = m.heapPush(.{ .functor = .{ .name = "f", .arity = 1 } });
    _ = m.heapPush(.{ .str = 3 });
    _ = m.heapPush(.{ .functor = .{ .name = "a", .arity = 0 } });
    _ = m.heapPush(.{ .str = 5 });
    _ = m.heapPush(.{ .functor = .{ .name = "f", .arity = 1 } });
    _ = m.heapPush(.{ .ref = 6 });
    m.unify(0, 4);
    try std.testing.expect(!m.fail);
    try std.testing.expectEqual(2, m.deref(6));
}

test "M0: put_structure + set_variable + set_value build term" {
    var m = Machine{};
    m.execute(.{ .put_structure = .{ .functor = .{ .name = "f", .arity = 2 }, .register = 1 } });
    m.execute(.{ .set_variable = .{ .register = .{ .x = 2 } } });
    m.execute(.{ .set_variable = .{ .register = .{ .x = 3 } } });
    try std.testing.expectEqual(4, m.h);
    try std.testing.expectEqual(Cell{ .str = 1 }, m.heap[0]);
    try std.testing.expectEqual(0, m.x[1]);
    try std.testing.expectEqual(2, m.x[2]);
    try std.testing.expectEqual(3, m.x[3]);
}

test "M0: get_structure in read mode" {
    var m = Machine{};
    m.execute(.{ .put_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 2 } });
    m.execute(.{ .put_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 1 } });
    m.execute(.{ .set_value = .{ .register = .{ .x = 2 } } });
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 1 } });
    try std.testing.expect(!m.fail);
    try std.testing.expectEqual(Mode.read, m.mode);
    try std.testing.expectEqual(4, m.s);
}

test "M0: get_structure in write mode" {
    var m = Machine{};
    _ = m.heapPush(.{ .ref = 0 });
    m.x[1] = 0;
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 2 }, .register = 1 } });
    try std.testing.expect(!m.fail);
    try std.testing.expectEqual(Mode.write, m.mode);
    try std.testing.expectEqual(Cell{ .str = 2 }, m.heap[1]);
    try std.testing.expectEqual(1, m.deref(0));
}

test "M0: full tutorial example" {
    var m = Machine{};

    m.execute(.{ .put_structure = .{ .functor = .{ .name = "h", .arity = 2 }, .register = 3 } });
    m.execute(.{ .set_variable = .{ .register = .{ .x = 2 } } });
    m.execute(.{ .set_variable = .{ .register = .{ .x = 5 } } });
    m.execute(.{ .put_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 4 } });
    m.execute(.{ .set_value = .{ .register = .{ .x = 5 } } });
    m.execute(.{ .put_structure = .{ .functor = .{ .name = "p", .arity = 3 }, .register = 1 } });
    m.execute(.{ .set_value = .{ .register = .{ .x = 2 } } });
    m.execute(.{ .set_value = .{ .register = .{ .x = 3 } } });
    m.execute(.{ .set_value = .{ .register = .{ .x = 4 } } });

    m.execute(.{ .get_structure = .{ .functor = .{ .name = "p", .arity = 3 }, .register = 1 } });
    try std.testing.expect(!m.fail);
    m.execute(.{ .unify_variable = .{ .register = .{ .x = 2 } } });
    m.execute(.{ .unify_variable = .{ .register = .{ .x = 3 } } });
    m.execute(.{ .unify_variable = .{ .register = .{ .x = 4 } } });
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 2 } });
    try std.testing.expect(!m.fail);
    m.execute(.{ .unify_variable = .{ .register = .{ .x = 5 } } });
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "h", .arity = 2 }, .register = 3 } });
    try std.testing.expect(!m.fail);
    m.execute(.{ .unify_value = .{ .register = .{ .x = 4 } } });
    try std.testing.expect(!m.fail);
    m.execute(.{ .unify_variable = .{ .register = .{ .x = 6 } } });
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 6 } });
    try std.testing.expect(!m.fail);
    m.execute(.{ .unify_variable = .{ .register = .{ .x = 7 } } });
    m.execute(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 7 } });
    try std.testing.expect(!m.fail);

    const z_deref = m.deref(2);
    const z_cell = m.heapGet(z_deref);
    try std.testing.expect(z_cell == .str);
    try std.testing.expect(m.heapGet(z_cell.str).functor.eql(.{ .name = "f", .arity = 1 }));

    const w_deref = m.deref(3);
    const w_cell = m.heapGet(w_deref);
    try std.testing.expect(w_cell == .str);
    try std.testing.expect(m.heapGet(w_cell.str).functor.eql(.{ .name = "f", .arity = 1 }));
}

test "M1: call and proceed" {
    var m = Machine{};

    const label_addr = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "p", .arity = 1 }, label_addr);

    _ = m.emit(.{ .put_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = 2;
    m.run();

    try std.testing.expect(!m.fail);
}

test "M1: call with unification" {
    var m = Machine{};

    const label_addr = m.emit(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 1 } });
    _ = m.emit(.{ .unify_variable = .{ .register = .{ .x = 2 } } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 2 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "p", .arity = 1 }, label_addr);

    const q_start = m.emit(.{ .put_variable = .{ .register = .{ .x = 1 }, .argument = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();

    try std.testing.expect(!m.fail);
    const x_deref = m.deref(m.x[1]);
    const x_cell = m.heapGet(x_deref);
    try std.testing.expect(x_cell == .str);
    try std.testing.expect(m.heapGet(x_cell.str).functor.eql(.{ .name = "f", .arity = 1 }));
}

test "M2: allocate and deallocate" {
    var m = Machine{};
    m.cp = 42;
    m.execAllocate();
    try std.testing.expect(m.e != 0);
    try std.testing.expectEqual(42, m.stack[m.e + ENV_CP]);
    m.stackSetY(1, 100);
    m.stackSetY(2, 200);
    try std.testing.expectEqual(100, m.stackGetY(1));
    try std.testing.expectEqual(200, m.stackGetY(2));
    m.execDeallocate();
    try std.testing.expectEqual(42, m.cp);
    try std.testing.expectEqual(0, m.e);
}

test "M2: nested environments" {
    var m = Machine{};
    // Set up a fake call instruction at code[0] with .n = 1 so envN works
    m.code[0] = .{ .call = .{ .functor = .{ .name = "x", .arity = 0 }, .n = 1 } };
    m.code_len = 2;
    m.cp = 1; // CP points after code[0]
    m.execAllocate();
    const e1 = m.e;
    m.stackSetY(1, 100);
    // Set up second call instruction at code[1] with .n = 2
    m.code[1] = .{ .call = .{ .functor = .{ .name = "y", .arity = 0 }, .n = 2 } };
    m.cp = 2; // CP points after code[1]
    m.execAllocate();
    const e2 = m.e;
    try std.testing.expect(e2 > e1);
    m.stackSetY(1, 300);
    m.stackSetY(2, 400);
    m.execDeallocate();
    try std.testing.expectEqual(2, m.cp);
    try std.testing.expectEqual(e1, m.e);
    try std.testing.expectEqual(100, m.stackGetY(1));
    m.execDeallocate();
    try std.testing.expectEqual(1, m.cp);
    try std.testing.expectEqual(0, m.e);
}

test "M2: Exercise 3.1 — p(X,Y) :- q(X,Z), r(Z,Y)" {
    var m = Machine{};

    const q_addr = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 2 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "q", .arity = 2 }, q_addr);

    const r_addr = m.emit(.{ .get_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "c", .arity = 0 }, .register = 2 } });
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

    const q_start = m.emit(.{ .put_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .put_variable = .{ .register = .{ .x = 3 }, .argument = 2 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 2 } } });

    m.p = q_start;
    m.run();

    try std.testing.expect(!m.fail);
    const v_deref = m.deref(m.x[3]);
    const v_cell = m.heapGet(v_deref);
    try std.testing.expect(v_cell == .str);
    try std.testing.expect(m.heapGet(v_cell.str).functor.eql(.{ .name = "c", .arity = 0 }));
}

test "M2: fact with call and proceed continuation" {
    var m = Machine{};

    const q_label = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "q", .arity = 1 }, q_label);

    const r_label = m.emit(.{ .get_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "r", .arity = 1 }, r_label);

    const q_start = m.emit(.{ .allocate = {} });
    _ = m.emit(.{ .put_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "q", .arity = 1 }, .n = 0 } });
    _ = m.emit(.{ .put_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .deallocate = {} });
    _ = m.emit(.{ .execute = .{ .functor = .{ .name = "r", .arity = 1 } } });

    m.p = q_start;
    m.run();

    try std.testing.expect(!m.fail);
}

test "M2: chain rule p(X) :- q(X) with fact q(a)" {
    var m = Machine{};

    const q_label = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "q", .arity = 1 }, q_label);

    // Chain rule: no allocate/deallocate needed (Ch 5.6)
    const p_label = m.emit(.{ .get_variable = .{ .register = .{ .x = 4 }, .argument = 1 } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .x = 4 }, .argument = 1 } });
    _ = m.emit(.{ .execute = .{ .functor = .{ .name = "q", .arity = 1 } } });
    m.addLabel(.{ .name = "p", .arity = 1 }, p_label);

    const q_start = m.emit(.{ .put_variable = .{ .register = .{ .x = 3 }, .argument = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();

    try std.testing.expect(!m.fail);
    const v_deref = m.deref(m.x[3]);
    const v_cell = m.heapGet(v_deref);
    try std.testing.expect(v_cell == .str);
    try std.testing.expect(m.heapGet(v_cell.str).functor.eql(.{ .name = "a", .arity = 0 }));
}

// =============================================================================
// Chapter 4 Tests
// =============================================================================

test "M3: two-clause definition with backtracking" {
    // Program:
    //   p(a).
    //   p(b).
    // Query: ?- p(b).
    // Should succeed: first clause fails (b != a), backtracks, second succeeds.
    var m = Machine{};

    // p/1:  try_me_else L2
    //       get_structure a/0, A1
    //       proceed
    // L2:   trust_me
    //       get_structure b/0, A1
    //       proceed
    const p_addr = m.emit(.{ .try_me_else = .{ .label = 0 } }); // placeholder
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    const l2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    // Patch the try_me_else label
    m.code[p_addr] = .{ .try_me_else = .{ .label = l2 } };
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    // Query: ?- p(b).
    const q_start = m.emit(.{ .put_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();

    try std.testing.expect(!m.fail);
}

test "M3: three-clause definition" {
    // Program:
    //   p(a).
    //   p(b).
    //   p(c).
    // Query: ?- p(c).
    // Should backtrack through a and b, succeed on c.
    var m = Machine{};

    const p_addr = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    const l2 = m.emit(.{ .retry_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    const l3 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "c", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[p_addr] = .{ .try_me_else = .{ .label = l2 } };
    m.code[l2] = .{ .retry_me_else = .{ .label = l3 } };
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    const q_start = m.emit(.{ .put_structure = .{ .functor = .{ .name = "c", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();

    try std.testing.expect(!m.fail);
}

test "M3: all clauses fail — terminal failure" {
    // p(a). p(b).
    // Query: ?- p(c). Should fail.
    var m = Machine{};

    const p_addr = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    const l2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[p_addr] = .{ .try_me_else = .{ .label = l2 } };
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    const q_start = m.emit(.{ .put_structure = .{ .functor = .{ .name = "c", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();

    try std.testing.expect(m.fail);
}

test "M3: backtracking undoes bindings" {
    // Program:
    //   p(a, b).
    //   p(c, d).
    // Query: ?- p(c, X).
    // First clause: X binds to b, then fails on a != c. Must unbind X.
    // Second clause: X binds to d, succeeds.
    var m = Machine{};

    // p/2: try_me_else L2
    //      get_structure a/0, A1
    //      get_structure b/0, A2
    //      proceed
    // L2:  trust_me
    //      get_structure c/0, A1
    //      get_structure d/0, A2
    //      proceed
    const p_addr = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 2 } });
    _ = m.emit(.{ .proceed = {} });
    const l2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "c", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "d", .arity = 0 }, .register = 2 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[p_addr] = .{ .try_me_else = .{ .label = l2 } };
    m.addLabel(.{ .name = "p", .arity = 2 }, p_addr);

    // Query: ?- p(c, X).
    const q_start = m.emit(.{ .put_structure = .{ .functor = .{ .name = "c", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .put_variable = .{ .register = .{ .x = 3 }, .argument = 2 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 2 } } });

    m.p = q_start;
    m.run();

    try std.testing.expect(!m.fail);
    // X should be d
    const x_deref = m.deref(m.x[3]);
    const x_cell = m.heapGet(x_deref);
    try std.testing.expect(x_cell == .str);
    try std.testing.expect(m.heapGet(x_cell.str).functor.eql(.{ .name = "d", .arity = 0 }));
}

test "M3: Exercise 4.1 — p(X,a). p(b,X). p(X,Y) :- p(X,a), p(b,Y)" {
    // From Figure 4.4 in the tutorial.
    // Query: ?- p(b, a). Should succeed on the first clause.
    var m = Machine{};

    // p/2: try_me_else L1
    //      get_variable X3, A1       % p(X, a)  — X is X3 (don't care)
    //      get_structure a/0, A2
    //      proceed
    // L1:  retry_me_else L2
    //      get_structure b/0, A1     % p(b, X)
    //      get_variable X3, A2
    //      proceed
    // L2:  trust_me                  % p(X,Y) :- p(X,a), p(b,Y)
    //      allocate 1
    //      get_variable X3, A1
    //      get_variable Y1, A2
    //      put_value X3, A1
    //      put_structure a/0, A2
    //      call p/2
    //      put_structure b/0, A1
    //      put_value Y1, A2
    //      call p/2
    //      deallocate
    const p_addr = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_variable = .{ .register = .{ .x = 3 }, .argument = 1 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 2 } });
    _ = m.emit(.{ .proceed = {} });
    const l1 = m.emit(.{ .retry_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .get_variable = .{ .register = .{ .x = 3 }, .argument = 2 } });
    _ = m.emit(.{ .proceed = {} });
    const l2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .allocate = {} });
    _ = m.emit(.{ .get_variable = .{ .register = .{ .x = 3 }, .argument = 1 } });
    _ = m.emit(.{ .get_variable = .{ .register = .{ .y = 1 }, .argument = 2 } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .x = 3 }, .argument = 1 } });
    _ = m.emit(.{ .put_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 2 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 2 }, .n = 1 } });
    _ = m.emit(.{ .put_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .y = 1 }, .argument = 2 } });
    _ = m.emit(.{ .deallocate = {} });
    _ = m.emit(.{ .execute = .{ .functor = .{ .name = "p", .arity = 2 } } });
    m.code[p_addr] = .{ .try_me_else = .{ .label = l1 } };
    m.code[l1] = .{ .retry_me_else = .{ .label = l2 } };
    m.addLabel(.{ .name = "p", .arity = 2 }, p_addr);

    // Query: ?- p(b, a).
    const q_start = m.emit(.{ .put_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .put_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 2 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 2 } } });

    m.p = q_start;
    m.run();

    try std.testing.expect(!m.fail);
}

test "M3: backtracking with rules — p(X) :- q(X). q(a). q(b)." {
    // Query: ?- p(b). Should fail on q(a), backtrack, succeed on q(b).
    var m = Machine{};

    // q/1: try_me_else L2
    //      get_structure a/0, A1
    //      proceed
    // L2:  trust_me
    //      get_structure b/0, A1
    //      proceed
    const q_addr = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    const q_l2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[q_addr] = .{ .try_me_else = .{ .label = q_l2 } };
    m.addLabel(.{ .name = "q", .arity = 1 }, q_addr);

    // p/1: allocate 0
    //      get_variable X4, A1
    //      put_value X4, A1
    //      call q/1
    //      deallocate
    // Chain rule: p(X) :- q(X), no allocate needed
    const p_addr = m.emit(.{ .get_variable = .{ .register = .{ .x = 4 }, .argument = 1 } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .x = 4 }, .argument = 1 } });
    _ = m.emit(.{ .execute = .{ .functor = .{ .name = "q", .arity = 1 } } });
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    // Query: ?- p(b).
    const q_start = m.emit(.{ .put_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();

    try std.testing.expect(!m.fail);
}

test "M3: heap recovery on backtracking" {
    // Verify that H is restored on backtracking (garbage collection of failed structures)
    var m = Machine{};

    // p/1: try_me_else L2
    //      get_structure f/1, A1    (builds structure on heap in write mode)
    //      unify_variable X2
    //      get_structure a/0, X2
    //      proceed
    // L2:  trust_me
    //      get_structure b/0, A1
    //      proceed
    const p_addr = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 1 } });
    _ = m.emit(.{ .unify_variable = .{ .register = .{ .x = 2 } } });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "a", .arity = 0 }, .register = 2 } });
    _ = m.emit(.{ .proceed = {} });
    const l2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[p_addr] = .{ .try_me_else = .{ .label = l2 } };
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    // Query: ?- p(b).
    const q_start = m.emit(.{ .put_structure = .{ .functor = .{ .name = "b", .arity = 0 }, .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    const h_before = m.h; // 0 before query
    m.run();

    try std.testing.expect(!m.fail);
    // After the first clause fails and backtracks, H should have been restored.
    // The final heap should only contain the b/0 structure from the query
    // plus whatever the second clause creates. Not the garbage from the first clause's
    // write-mode get_structure f/1.
    // Specifically, the query builds: STR(1), b/0 => h=2
    // The second clause matches in read mode, so H stays at 2.
    try std.testing.expectEqual(h_before + 2, m.h);
}

// =============================================================================
// Chapter 5 Tests
// =============================================================================

test "Ch5: put_constant and get_constant" {
    // Program: p(hello).
    // Query: ?- p(hello). Should succeed.
    var m = Machine{};

    const p_addr = m.emit(.{ .get_constant = .{ .name = "hello", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    const q_start = m.emit(.{ .put_constant = .{ .name = "hello", .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
}

test "Ch5: get_constant fails on mismatch" {
    var m = Machine{};

    const p_addr = m.emit(.{ .get_constant = .{ .name = "hello", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    const q_start = m.emit(.{ .put_constant = .{ .name = "world", .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(m.fail);
}

test "Ch5: get_constant unifies with unbound variable" {
    var m = Machine{};

    const p_addr = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    const q_start = m.emit(.{ .put_variable = .{ .register = .{ .x = 3 }, .argument = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
    const addr = m.deref(m.x[3]);
    try std.testing.expect(m.heap[addr] == .con);
    try std.testing.expectEqualStrings("a", m.heap[addr].con);
}

test "Ch5: set_constant and unify_constant" {
    // Program: p(f(a)).
    // Query: ?- p(f(a)). Should succeed.
    var m = Machine{};

    const p_addr = m.emit(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 1 } });
    _ = m.emit(.{ .unify_constant = .{ .name = "a" } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    const q_start = m.emit(.{ .put_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 1 } });
    _ = m.emit(.{ .set_constant = .{ .name = "a" } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
}

test "Ch5: unify_constant fails on mismatch" {
    // Program: p(f(a)).
    // Query: ?- p(f(b)). Should fail.
    var m = Machine{};

    const p_addr = m.emit(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 1 } });
    _ = m.emit(.{ .unify_constant = .{ .name = "a" } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    const q_start = m.emit(.{ .put_structure = .{ .functor = .{ .name = "f", .arity = 1 }, .register = 1 } });
    _ = m.emit(.{ .set_constant = .{ .name = "b" } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(m.fail);
}

test "Ch5: put_list and get_list" {
    // Program: p([H|T]) — get_list matches a list
    // Query: ?- p([a|b]).
    var m = Machine{};

    // p/1: get_list A1, unify_constant a, unify_constant b, proceed
    const p_addr = m.emit(.{ .get_list = .{ .register = 1 } });
    _ = m.emit(.{ .unify_constant = .{ .name = "a" } });
    _ = m.emit(.{ .unify_constant = .{ .name = "b" } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    // Query: put_list X1, set_constant a, set_constant b, call p/1
    const q_start = m.emit(.{ .put_list = .{ .register = 1 } });
    _ = m.emit(.{ .set_constant = .{ .name = "a" } });
    _ = m.emit(.{ .set_constant = .{ .name = "b" } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
}

test "Ch5: get_list binds unbound variable" {
    // Program: p([a|[]]).
    // Query: ?- p(X). X should be [a|[]]
    var m = Machine{};

    const p_addr = m.emit(.{ .get_list = .{ .register = 1 } });
    _ = m.emit(.{ .unify_constant = .{ .name = "a" } });
    _ = m.emit(.{ .unify_constant = .{ .name = "[]" } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    const q_start = m.emit(.{ .put_variable = .{ .register = .{ .x = 3 }, .argument = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
    const addr = m.deref(m.x[3]);
    try std.testing.expect(m.heap[addr] == .lis);
}

test "Ch5: set_void and unify_void" {
    // Program: p(f(_, _)) — uses unify_void 2
    // Query: ?- p(f(a, b)). Should succeed.
    var m = Machine{};

    const p_addr = m.emit(.{ .get_structure = .{ .functor = .{ .name = "f", .arity = 2 }, .register = 1 } });
    _ = m.emit(.{ .unify_void = .{ .n = 2 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    const q_start = m.emit(.{ .put_structure = .{ .functor = .{ .name = "f", .arity = 2 }, .register = 1 } });
    _ = m.emit(.{ .set_constant = .{ .name = "a" } });
    _ = m.emit(.{ .set_constant = .{ .name = "b" } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
}

test "Ch5: set_void creates unbound variables" {
    // Build f(_, _) with set_void 2
    var m = Machine{};

    m.execute(.{ .put_structure = .{ .functor = .{ .name = "f", .arity = 2 }, .register = 1 } });
    m.execute(.{ .set_void = .{ .n = 2 } });

    try std.testing.expectEqual(4, m.h);
    // Cells 2 and 3 should be unbound REFs
    try std.testing.expect(m.heap[2].isUnbound(2));
    try std.testing.expect(m.heap[3].isUnbound(3));
}

test "Ch5: execute (LCO) — tail call optimization" {
    // p(X, Y) :- q(X, Z), r(Z, Y).
    // Same as Exercise 3.1 but using LCO
    var m = Machine{};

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

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
    const v_deref = m.deref(m.x[3]);
    try std.testing.expect(m.heap[v_deref] == .con);
    try std.testing.expectEqualStrings("c", m.heap[v_deref].con);
}

test "Ch5: put_unsafe_value globalizes stack variable" {
    // p(X,Y) :- q(X,Z), r(Z,Y).
    // Where Z is unsafe (first occurs in body, last in last goal)
    // We test that put_unsafe_value properly globalizes Z.
    var m = Machine{};

    // q/2: q(a, b).
    const q_addr = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .get_constant = .{ .name = "b", .register = 2 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "q", .arity = 2 }, q_addr);

    // r/2: r(b, c).
    const r_addr = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .get_constant = .{ .name = "c", .register = 2 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "r", .arity = 2 }, r_addr);

    // p(X,Y) :- q(X,Z), r(Z,Y).
    // Y1=Y (safe, appears in head), Y2=Z (unsafe, first in body)
    const p_addr = m.emit(.{ .allocate = {} });
    _ = m.emit(.{ .get_variable = .{ .register = .{ .x = 4 }, .argument = 1 } });
    _ = m.emit(.{ .get_variable = .{ .register = .{ .y = 1 }, .argument = 2 } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .x = 4 }, .argument = 1 } });
    _ = m.emit(.{ .put_variable = .{ .register = .{ .y = 2 }, .argument = 2 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "q", .arity = 2 }, .n = 2 } });
    _ = m.emit(.{ .put_unsafe_value = .{ .register = .{ .y = 2 }, .argument = 1 } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .y = 1 }, .argument = 2 } });
    _ = m.emit(.{ .deallocate = {} });
    _ = m.emit(.{ .execute = .{ .functor = .{ .name = "r", .arity = 2 } } });
    m.addLabel(.{ .name = "p", .arity = 2 }, p_addr);

    const q_start = m.emit(.{ .put_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .put_variable = .{ .register = .{ .x = 3 }, .argument = 2 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 2 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
    const v_deref = m.deref(m.x[3]);
    try std.testing.expect(m.heap[v_deref] == .con);
    try std.testing.expectEqualStrings("c", m.heap[v_deref].con);
}

test "Ch5: switch_on_term dispatches on constant" {
    // p(a) :- !. p(b) :- !.
    // With indexing: switch_on_term -> switch_on_constant -> clause
    var m = Machine{};

    // Clause code
    const c1 = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    const c2 = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });

    // Sequential search (for variable key)
    const seq = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    const seq2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[seq] = .{ .try_me_else = .{ .label = seq2 } };

    const con_table = [_]ConstEntry{
        .{ .name = "a", .label = c1 },
        .{ .name = "b", .label = c2 },
    };

    // First level dispatch (placeholder, then patch)
    const p_addr = m.emit(.{ .switch_on_term = .{ .v = seq, .c = 0, .l = 0, .s = 0 } });
    const soc_addr = m.emit(.{ .switch_on_constant = .{ .table = &con_table } });
    m.code[p_addr] = .{ .switch_on_term = .{
        .v = seq,
        .c = soc_addr,
        .l = 0,
        .s = 0,
    } };
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    // Query: ?- p(b).
    const q_start = m.emit(.{ .put_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
}

test "Ch5: switch_on_term dispatches on variable (sequential search)" {
    var m = Machine{};

    // Sequential clauses: p(a). p(b).
    const seq = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    const seq2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[seq] = .{ .try_me_else = .{ .label = seq2 } };

    // Indexing dispatch
    const p_addr = m.emit(.{ .switch_on_term = .{ .v = seq, .c = seq, .l = 0, .s = 0 } });
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    // Query: ?- p(X). X is unbound, should go to sequential search, succeed on first clause
    const q_start = m.emit(.{ .put_variable = .{ .register = .{ .x = 3 }, .argument = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
    const v_deref = m.deref(m.x[3]);
    try std.testing.expect(m.heap[v_deref] == .con);
    try std.testing.expectEqualStrings("a", m.heap[v_deref].con);
}

test "Ch5: try/retry/trust indexing" {
    // p(a). p(b). p(c).
    // With try/retry/trust for third-level indexing on constants
    var m = Machine{};

    const c1 = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    const c2 = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    const c3 = m.emit(.{ .get_constant = .{ .name = "c", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });

    // try/retry/trust chain
    const chain = m.emit(.{ .@"try" = .{ .label = c1 } });
    _ = m.emit(.{ .retry = .{ .label = c2 } });
    _ = m.emit(.{ .trust = .{ .label = c3 } });

    // Query: ?- p(c). Use try/retry/trust to find the right clause.
    m.num_of_args = 1;
    const q_start = m.emit(.{ .put_constant = .{ .name = "c", .register = 1 } });
    const call_addr = m.emit(.{ .call = .{ .functor = .{ .name = "chain", .arity = 1 } } });
    _ = call_addr;
    m.addLabel(.{ .name = "chain", .arity = 1 }, chain);

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
}

test "Ch5: neck_cut — shallow cut" {
    // p(X) :- !, q(X).
    // p(b).
    // q(a).
    // Query: ?- p(a). Should succeed via first clause, cut prevents second.
    var m = Machine{};

    // q(a).
    const q_addr = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "q", .arity = 1 }, q_addr);

    // p/1: try_me_else L2
    //      neck_cut
    //      execute q/1
    // L2:  trust_me
    //      get_constant b, A1
    //      proceed
    const p_addr = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .neck_cut = {} });
    _ = m.emit(.{ .execute = .{ .functor = .{ .name = "q", .arity = 1 } } });
    const l2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[p_addr] = .{ .try_me_else = .{ .label = l2 } };
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    // Query: ?- p(a).
    const q_start = m.emit(.{ .put_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
}

test "Ch5: neck_cut prevents backtracking to second clause" {
    // p(X) :- !, q(X).
    // p(b).
    // q(a).
    // Query: ?- p(b). First clause cuts, q(b) fails, p(b) should fail
    // because cut removed the second clause.
    var m = Machine{};

    const q_addr = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "q", .arity = 1 }, q_addr);

    const p_addr = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .neck_cut = {} });
    _ = m.emit(.{ .execute = .{ .functor = .{ .name = "q", .arity = 1 } } });
    const l2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[p_addr] = .{ .try_me_else = .{ .label = l2 } };
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    const q_start = m.emit(.{ .put_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(m.fail);
}

test "Ch5: deep cut with get_level and cut" {
    // p(X) :- q(X), !, r(X).
    // p(b).
    // q(a). q(b).
    // r(a).
    // Query: ?- p(a). q(a) succeeds, cut, r(a) succeeds.
    var m = Machine{};

    // q/1: q(a). q(b).
    const qa = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    const qb = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[qa] = .{ .try_me_else = .{ .label = qb } };
    m.addLabel(.{ .name = "q", .arity = 1 }, qa);

    // r(a).
    const r_addr = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "r", .arity = 1 }, r_addr);

    // p(X) :- q(X), !, r(X).
    // Y1 = X, Y2 = B0 (cut register)
    const p_addr = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .allocate = {} });
    _ = m.emit(.{ .get_level = .{ .register = .{ .y = 2 } } });
    _ = m.emit(.{ .get_variable = .{ .register = .{ .y = 1 }, .argument = 1 } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .y = 1 }, .argument = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "q", .arity = 1 }, .n = 2 } });
    _ = m.emit(.{ .cut = .{ .register = .{ .y = 2 } } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .y = 1 }, .argument = 1 } });
    _ = m.emit(.{ .deallocate = {} });
    _ = m.emit(.{ .execute = .{ .functor = .{ .name = "r", .arity = 1 } } });
    // p(b).
    const p2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[p_addr] = .{ .try_me_else = .{ .label = p2 } };
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    // Query: ?- p(a).
    const q_start = m.emit(.{ .put_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);
}

test "Ch5: deep cut prevents backtracking past cut point" {
    // p(X) :- q(X), !, r(X).
    // p(fallback).
    // q(a). q(b).
    // r(b).   (note: r(a) does NOT exist)
    // Query: ?- p(a). q(a) succeeds, cut, r(a) fails.
    // Cut prevents backtracking to q(b) AND to p(fallback). Should fail.
    var m = Machine{};

    const qa = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    const qb = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[qa] = .{ .try_me_else = .{ .label = qb } };
    m.addLabel(.{ .name = "q", .arity = 1 }, qa);

    const r_addr = m.emit(.{ .get_constant = .{ .name = "b", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.addLabel(.{ .name = "r", .arity = 1 }, r_addr);

    const p_addr = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .allocate = {} });
    _ = m.emit(.{ .get_level = .{ .register = .{ .y = 2 } } });
    _ = m.emit(.{ .get_variable = .{ .register = .{ .y = 1 }, .argument = 1 } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .y = 1 }, .argument = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "q", .arity = 1 }, .n = 2 } });
    _ = m.emit(.{ .cut = .{ .register = .{ .y = 2 } } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .y = 1 }, .argument = 1 } });
    _ = m.emit(.{ .deallocate = {} });
    _ = m.emit(.{ .execute = .{ .functor = .{ .name = "r", .arity = 1 } } });
    const p2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .get_constant = .{ .name = "fallback", .register = 1 } });
    _ = m.emit(.{ .proceed = {} });
    m.code[p_addr] = .{ .try_me_else = .{ .label = p2 } };
    m.addLabel(.{ .name = "p", .arity = 1 }, p_addr);

    const q_start = m.emit(.{ .put_constant = .{ .name = "a", .register = 1 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "p", .arity = 1 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(m.fail);
}

test "Ch5: conc/3 with constants and lists" {
    // conc([], L, L).
    // conc([H|T], L, [H|R]) :- conc(T, L, R).
    // Query: ?- conc([a], [b], X).
    // Expected: X = [a|[b|[]]] = [a, b]
    var m = Machine{};

    // conc/3, clause 1: conc([], L, L).
    //   get_constant [], A1
    //   get_value A2, A3
    //   proceed
    const conc1 = m.emit(.{ .try_me_else = .{ .label = 0 } });
    _ = m.emit(.{ .get_constant = .{ .name = "[]", .register = 1 } });
    _ = m.emit(.{ .get_value = .{ .register = .{ .x = 2 }, .argument = 3 } });
    _ = m.emit(.{ .proceed = {} });

    // conc/3, clause 2: conc([H|T], L, [H|R]) :- conc(T, L, R).
    //   allocate
    //   get_list A1
    //   unify_variable X4          % H
    //   unify_variable Y1          % T (permanent — used across call)
    //   get_variable Y2, A2        % L
    //   get_list A3
    //   unify_value X4             % H
    //   unify_variable Y3          % R
    //   put_value Y1, A1           % T -> A1
    //   put_value Y2, A2           % L -> A2
    //   put_value Y3, A3           % R -> A3
    //   deallocate
    //   execute conc/3
    const conc2 = m.emit(.{ .trust_me = {} });
    _ = m.emit(.{ .allocate = {} });
    _ = m.emit(.{ .get_list = .{ .register = 1 } });
    _ = m.emit(.{ .unify_variable = .{ .register = .{ .x = 4 } } });
    _ = m.emit(.{ .unify_variable = .{ .register = .{ .y = 1 } } });
    _ = m.emit(.{ .get_variable = .{ .register = .{ .y = 2 }, .argument = 2 } });
    _ = m.emit(.{ .get_list = .{ .register = 3 } });
    _ = m.emit(.{ .unify_value = .{ .register = .{ .x = 4 } } });
    _ = m.emit(.{ .unify_variable = .{ .register = .{ .y = 3 } } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .y = 1 }, .argument = 1 } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .y = 2 }, .argument = 2 } });
    _ = m.emit(.{ .put_value = .{ .register = .{ .y = 3 }, .argument = 3 } });
    _ = m.emit(.{ .deallocate = {} });
    _ = m.emit(.{ .execute = .{ .functor = .{ .name = "conc", .arity = 3 } } });
    m.code[conc1] = .{ .try_me_else = .{ .label = conc2 } };
    m.addLabel(.{ .name = "conc", .arity = 3 }, conc1);

    // Query: ?- conc([a], [b], X).
    // Build [a] = [a|[]]
    const q_start = m.emit(.{ .put_list = .{ .register = 1 } });
    _ = m.emit(.{ .set_constant = .{ .name = "a" } });
    _ = m.emit(.{ .set_constant = .{ .name = "[]" } });
    // Build [b] = [b|[]]
    _ = m.emit(.{ .put_list = .{ .register = 2 } });
    _ = m.emit(.{ .set_constant = .{ .name = "b" } });
    _ = m.emit(.{ .set_constant = .{ .name = "[]" } });
    // X is unbound
    _ = m.emit(.{ .put_variable = .{ .register = .{ .x = 5 }, .argument = 3 } });
    _ = m.emit(.{ .call = .{ .functor = .{ .name = "conc", .arity = 3 } } });

    m.p = q_start;
    m.run();
    try std.testing.expect(!m.fail);

    // X should be [a|[b|[]]]
    const x_addr = m.deref(m.x[5]);
    const x_cell = m.heap[x_addr];
    try std.testing.expect(x_cell == .lis);
    // Head of outer list should be 'a'
    const head_addr = m.deref(x_cell.lis);
    try std.testing.expect(m.heap[head_addr] == .con);
    try std.testing.expectEqualStrings("a", m.heap[head_addr].con);
    // Tail should be [b|[]]
    const tail_addr = m.deref(x_cell.lis + 1);
    const tail_cell = m.heap[tail_addr];
    try std.testing.expect(tail_cell == .lis);
    // Head of inner list should be 'b'
    const inner_head = m.deref(tail_cell.lis);
    try std.testing.expect(m.heap[inner_head] == .con);
    try std.testing.expectEqualStrings("b", m.heap[inner_head].con);
    // Tail of inner list should be []
    const inner_tail = m.deref(tail_cell.lis + 1);
    try std.testing.expect(m.heap[inner_tail] == .con);
    try std.testing.expectEqualStrings("[]", m.heap[inner_tail].con);
}
