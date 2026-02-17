pub const cell = @import("cell.zig");
pub const Addr = cell.Addr;
pub const Cell = cell.Cell;
pub const Functor = cell.Functor;

pub const instruction = @import("instruction.zig");
pub const Instruction = instruction.Instruction;
pub const RegIndex = instruction.RegIndex;
pub const RegRef = instruction.RegRef;
pub const ConstEntry = instruction.ConstEntry;
pub const StructEntry = instruction.StructEntry;

pub const machine = @import("machine.zig");
pub const Machine = machine.Machine;
pub const Mode = machine.Mode;

test {
    @import("std").testing.refAllDecls(@This());
}
