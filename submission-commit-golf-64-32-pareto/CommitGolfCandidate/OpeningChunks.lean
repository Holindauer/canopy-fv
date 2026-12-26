import CommitGolfCandidate.OpeningSlices

/-!
# Pre-Decoded Instruction Chunks for `submission.image .opening` (`0..860`)

Partitions `openingMainInstrs` (861 instructions) into 13 small literal `List Instr`
chunks (each ≤ 100 instructions), verified once against `opening_hasMainSlice`.
Downstream phase proofs extract sub-slices and fetches directly from their chunk
without re-evaluating `assemble (openingCode 24)`.
-/

namespace CommitGolfCandidate.OpeningChunks

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.OpeningSlices

def chunkDispatch : List Instr :=
  [.ADDI .x9 .x12 0x000#12, .ADDI .x24 .x13 0x000#12, .ADDI .x25 .x15 0x000#12,
   .ADDI .x27 .x16 0x000#12, .ADDI .x3 .x0 0x000#12, .SLLI .x3 .x3 0x0b#6,
   .ADDI .x3 .x3 0x005#12, .SLLI .x3 .x3 0x0b#6, .ADDI .x3 .x3 0x000#12,
   .SD .x3 .x15 0x318#12, .ADDI .x19 .x0 0x000#12, .SLLI .x19 .x19 0x0b#6,
   .ADDI .x19 .x19 0x004#12, .SLLI .x19 .x19 0x0b#6, .ADDI .x19 .x19 0x000#12,
   .SLLI .x19 .x19 0x0b#6, .ADDI .x19 .x19 0x000#12, .ADDI .x6 .x0 0x000#12,
   .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x100#12, .SLLI .x6 .x6 0x0b#6,
   .ADDI .x6 .x6 0x000#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x000#12,
   .ADD .x18 .x9 .x6, .ADDI .x21 .x0 0x000#12, .SLLI .x21 .x21 0x0b#6,
   .ADDI .x21 .x21 0x100#12, .BEQ .x27 .x0 0x0cf4#13, .ADDI .x6 .x0 0x080#12,
   .BGEU .x27 .x6 0x0044#13, .ADDI .x20 .x0 0x000#12, .ADDI .x23 .x9 0x200#12,
   .LD .x6 .x23 0x000#12, .SD .x25 .x6 0x000#12, .LD .x6 .x23 0x008#12,
   .SD .x25 .x6 0x008#12, .LD .x6 .x23 0x010#12, .SD .x25 .x6 0x010#12,
   .LD .x6 .x23 0x018#12, .SD .x25 .x6 0x018#12, .ADDI .x23 .x23 0x020#12,
   .ADDI .x25 .x25 0x020#12, .ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x010#12,
   .BNE .x20 .x6 0x1fd0#13, .JAL .x0 0x000c0c#21]

def chunkMask : List Instr :=
  [.ADDI .x20 .x0 0x000#12, .ADDI .x22 .x0 0x000#12, .SLLI .x6 .x20 0x03#6,
   .ADD .x6 .x24 .x6, .LD .x6 .x6 0x000#12, .SRLI .x6 .x6 0x14#6,
   .ADDI .x7 .x0 0x001#12, .SLL .x7 .x7 .x6, .OR .x22 .x22 .x7,
   .ADDI .x20 .x20 0x001#12, .BNE .x20 .x27 0x1fe0#13, .SD .x3 .x22 0x308#12]

def chunkCaps : List Instr :=
  [.ADDI .x20 .x0 0x000#12, .ADDI .x23 .x9 0x200#12, .ADDI .x14 .x0 0x200#12,
   .ADDI .x15 .x0 0x000#12, .LD .x6 .x23 0x000#12, .SD .x14 .x6 0x000#12,
   .LD .x6 .x23 0x008#12, .SD .x14 .x6 0x008#12, .LD .x6 .x23 0x010#12,
   .SD .x14 .x6 0x010#12, .LD .x6 .x23 0x018#12, .SD .x14 .x6 0x018#12,
   .SRL .x6 .x22 .x20, .ANDI .x6 .x6 0x001#12, .BEQ .x6 .x0 0x002c#13,
   .LD .x6 .x23 0x000#12, .SD .x25 .x6 0x000#12, .LD .x6 .x23 0x008#12,
   .SD .x25 .x6 0x008#12, .LD .x6 .x23 0x010#12, .SD .x25 .x6 0x010#12,
   .LD .x6 .x23 0x018#12, .SD .x25 .x6 0x018#12, .ADDI .x25 .x25 0x020#12,
   .ADDI .x15 .x15 0x001#12, .ADDI .x23 .x23 0x020#12, .ADDI .x14 .x14 0x020#12,
   .ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x010#12, .BNE .x20 .x6 0x1f9c#13,
   .SD .x3 .x15 0x310#12]

def chunkEncode : List Instr :=
  [.JAL .x1 0x000d68#21, .ADDI .x14 .x0 0x000#12, .SLLI .x14 .x14 0x0b#6,
   .ADDI .x14 .x14 0x001#12, .SLLI .x14 .x14 0x0b#6, .ADDI .x14 .x14 0x000#12,
   .ADDI .x15 .x0 0x000#12, .SLLI .x15 .x15 0x0b#6, .ADDI .x15 .x15 0x002#12,
   .SLLI .x15 .x15 0x0b#6, .ADDI .x15 .x15 0x000#12, .ADDI .x16 .x0 0x020#12,
   .JAL .x1 0x000c8c#21, .ADDI .x7 .x0 0x000#12, .SLLI .x7 .x7 0x0b#6,
   .ADDI .x7 .x7 0x002#12, .SLLI .x7 .x7 0x0b#6, .ADDI .x7 .x7 0x020#12,
   .LD .x6 .x7 0x000#12, .SD .x3 .x6 0x000#12, .LD .x6 .x7 0x008#12,
   .SD .x3 .x6 0x008#12, .LD .x6 .x7 0x010#12, .SD .x3 .x6 0x010#12,
   .LD .x6 .x7 0x018#12, .SD .x3 .x6 0x018#12]

def chunkFs : List Instr :=
  [.ADDI .x6 .x0 0x000#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x086#12,
   .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x414#12, .SLLI .x6 .x6 0x0b#6,
   .ADDI .x6 .x6 0x727#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x541#12,
   .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x320#12, .SLLI .x6 .x6 0x0b#6,
   .ADDI .x6 .x6 0x000#12, .LD .x7 .x3 0x308#12, .ADD .x6 .x6 .x7,
   .SD .x21 .x6 0x000#12, .SD .x21 .x0 0x008#12, .SD .x21 .x0 0x010#12,
   .SD .x21 .x0 0x018#12, .LD .x6 .x3 0x000#12, .SD .x21 .x6 0x020#12,
   .LD .x6 .x3 0x008#12, .SD .x21 .x6 0x028#12, .LD .x6 .x3 0x010#12,
   .SD .x21 .x6 0x030#12, .LD .x6 .x3 0x018#12, .SD .x21 .x6 0x038#12,
   .ADDI .x5 .x0 0x000#12, .ADDI .x10 .x21 0x000#12, .ADDI .x11 .x0 0x040#12,
   .ADDI .x12 .x21 0x000#12, .ADDI .x13 .x0 0x000#12, .ECALL,
   .LD .x6 .x21 0x000#12, .SD .x3 .x6 0x0c0#12, .LD .x6 .x21 0x008#12,
   .SD .x3 .x6 0x0c8#12, .LD .x6 .x21 0x010#12, .SD .x3 .x6 0x0d0#12,
   .LD .x6 .x21 0x018#12, .SD .x3 .x6 0x0d8#12, .ADDI .x20 .x0 0x000#12,
   .LD .x6 .x3 0x308#12, .SRL .x6 .x6 .x20, .ANDI .x6 .x6 0x001#12,
   .BEQ .x6 .x0 0x0084#13, .SLLI .x6 .x20 0x05#6, .ADDI .x22 .x6 0x200#12,
   .LD .x6 .x3 0x0c0#12, .SD .x21 .x6 0x000#12, .LD .x6 .x3 0x0c8#12,
   .SD .x21 .x6 0x008#12, .LD .x6 .x3 0x0d0#12, .SD .x21 .x6 0x010#12,
   .LD .x6 .x3 0x0d8#12, .SD .x21 .x6 0x018#12, .LD .x6 .x22 0x000#12,
   .SD .x21 .x6 0x020#12, .LD .x6 .x22 0x008#12, .SD .x21 .x6 0x028#12,
   .LD .x6 .x22 0x010#12, .SD .x21 .x6 0x030#12, .LD .x6 .x22 0x018#12,
   .SD .x21 .x6 0x038#12, .ADDI .x5 .x0 0x000#12, .ADDI .x10 .x21 0x000#12,
   .ADDI .x11 .x0 0x040#12, .ADDI .x12 .x21 0x000#12, .ADDI .x13 .x0 0x000#12,
   .ECALL, .LD .x6 .x21 0x000#12, .SD .x3 .x6 0x0c0#12,
   .LD .x6 .x21 0x008#12, .SD .x3 .x6 0x0c8#12, .LD .x6 .x21 0x010#12,
   .SD .x3 .x6 0x0d0#12, .LD .x6 .x21 0x018#12, .SD .x3 .x6 0x0d8#12,
   .ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x010#12, .BNE .x20 .x6 0x1f68#13,
   .LD .x6 .x3 0x0c0#12, .SD .x3 .x6 0x020#12, .LD .x6 .x3 0x0c8#12,
   .SD .x3 .x6 0x028#12, .LD .x6 .x3 0x0d0#12, .SD .x3 .x6 0x030#12,
   .LD .x6 .x3 0x0d8#12, .SD .x3 .x6 0x038#12]

def chunkWeight : List Instr :=
  [.ADDI .x6 .x0 0x001#12, .SD .x3 .x6 0x1e0#12, .SD .x3 .x0 0x1e8#12,
   .SD .x3 .x0 0x1f0#12, .SD .x3 .x0 0x1f8#12, .ADDI .x20 .x0 0x000#12,
   .LD .x6 .x3 0x308#12, .SRL .x6 .x6 .x20, .ANDI .x6 .x6 0x001#12,
   .BEQ .x6 .x0 0x003c#13, .SLLI .x6 .x20 0x05#6, .ADDI .x22 .x6 0x400#12,
   .LD .x6 .x3 0x1e0#12, .SD .x22 .x6 0x000#12, .LD .x6 .x3 0x1e8#12,
   .SD .x22 .x6 0x008#12, .LD .x6 .x3 0x1f0#12, .SD .x22 .x6 0x010#12,
   .LD .x6 .x3 0x1f8#12, .SD .x22 .x6 0x018#12, .ADDI .x10 .x3 0x1e0#12,
   .ADDI .x11 .x3 0x020#12, .ADDI .x12 .x3 0x1e0#12, .JAL .x1 0x0009e4#21,
   .ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x010#12, .BNE .x20 .x6 0x1fb0#13,
   .SD .x3 .x0 0x320#12, .ADDI .x6 .x0 0x008#12, .SD .x3 .x6 0x358#12,
   .ADDI .x6 .x0 0x020#12, .SD .x3 .x6 0x360#12, .ADDI .x6 .x0 0x000#12,
   .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x001#12, .SLLI .x6 .x6 0x0b#6,
   .ADDI .x6 .x6 0x000#12, .SD .x3 .x6 0x340#12, .ADDI .x6 .x0 0x000#12,
   .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x003#12, .SLLI .x6 .x6 0x0b#6,
   .ADDI .x6 .x6 0x000#12, .SD .x3 .x6 0x348#12, .ADDI .x6 .x0 0x000#12,
   .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x003#12, .SLLI .x6 .x6 0x0b#6,
   .ADDI .x6 .x6 0x400#12, .SD .x3 .x6 0x350#12]

def chunkRound0 : List Instr :=
  [.SD .x3 .x0 0x1e0#12, .SD .x3 .x0 0x1e8#12, .SD .x3 .x0 0x1f0#12,
   .SD .x3 .x0 0x1f8#12, .SD .x3 .x0 0x460#12, .SD .x3 .x0 0x468#12,
   .SD .x3 .x0 0x470#12, .SD .x3 .x0 0x478#12, .ADDI .x20 .x0 0x000#12,
   .SLLI .x6 .x20 0x05#6, .ADDI .x10 .x6 0x200#12, .ADDI .x11 .x6 0x400#12,
   .ADDI .x12 .x3 0x1c0#12, .JAL .x1 0x000944#21, .LD .x6 .x3 0x1e0#12,
   .LD .x7 .x3 0x1c0#12, .XOR .x6 .x6 .x7, .SD .x3 .x6 0x1e0#12,
   .LD .x6 .x3 0x1e8#12, .LD .x7 .x3 0x1c8#12, .XOR .x6 .x6 .x7,
   .SD .x3 .x6 0x1e8#12, .LD .x6 .x3 0x1f0#12, .LD .x7 .x3 0x1d0#12,
   .XOR .x6 .x6 .x7, .SD .x3 .x6 0x1f0#12, .LD .x6 .x3 0x1f8#12,
   .LD .x7 .x3 0x1d8#12, .XOR .x6 .x6 .x7, .SD .x3 .x6 0x1f8#12,
   .LD .x7 .x3 0x358#12, .SLLI .x7 .x7 0x05#6, .SLLI .x6 .x20 0x05#6,
   .ADDI .x10 .x6 0x200#12, .ADD .x11 .x10 .x7, .LD .x6 .x10 0x000#12,
   .LD .x7 .x11 0x000#12, .XOR .x6 .x6 .x7, .SD .x3 .x6 0x180#12,
   .LD .x6 .x10 0x008#12, .LD .x7 .x11 0x008#12, .XOR .x6 .x6 .x7,
   .SD .x3 .x6 0x188#12, .LD .x6 .x10 0x010#12, .LD .x7 .x11 0x010#12,
   .XOR .x6 .x6 .x7, .SD .x3 .x6 0x190#12, .LD .x6 .x10 0x018#12,
   .LD .x7 .x11 0x018#12, .XOR .x6 .x6 .x7, .SD .x3 .x6 0x198#12,
   .LD .x7 .x3 0x358#12, .SLLI .x7 .x7 0x05#6, .SLLI .x6 .x20 0x05#6,
   .ADDI .x10 .x6 0x400#12, .ADD .x11 .x10 .x7, .LD .x6 .x10 0x000#12,
   .LD .x7 .x11 0x000#12, .XOR .x6 .x6 .x7, .SD .x3 .x6 0x1a0#12,
   .LD .x6 .x10 0x008#12, .LD .x7 .x11 0x008#12, .XOR .x6 .x6 .x7,
   .SD .x3 .x6 0x1a8#12, .LD .x6 .x10 0x010#12, .LD .x7 .x11 0x010#12,
   .XOR .x6 .x6 .x7, .SD .x3 .x6 0x1b0#12, .LD .x6 .x10 0x018#12,
   .LD .x7 .x11 0x018#12, .XOR .x6 .x6 .x7, .SD .x3 .x6 0x1b8#12,
   .ADDI .x10 .x3 0x180#12, .ADDI .x11 .x3 0x1a0#12, .ADDI .x12 .x3 0x1c0#12,
   .JAL .x1 0x00084c#21, .LD .x6 .x3 0x460#12, .LD .x7 .x3 0x1c0#12,
   .XOR .x6 .x6 .x7, .SD .x3 .x6 0x460#12, .LD .x6 .x3 0x468#12,
   .LD .x7 .x3 0x1c8#12, .XOR .x6 .x6 .x7, .SD .x3 .x6 0x468#12,
   .LD .x6 .x3 0x470#12, .LD .x7 .x3 0x1d0#12, .XOR .x6 .x6 .x7,
   .SD .x3 .x6 0x470#12, .LD .x6 .x3 0x478#12, .LD .x7 .x3 0x1d8#12,
   .XOR .x6 .x6 .x7, .SD .x3 .x6 0x478#12, .ADDI .x20 .x20 0x001#12,
   .LD .x6 .x3 0x358#12, .BNE .x20 .x6 0x1eac#13, .LD .x6 .x3 0x1e0#12,
   .SD .x25 .x6 0x000#12, .LD .x6 .x3 0x1e8#12, .SD .x25 .x6 0x008#12,
   .LD .x6 .x3 0x1f0#12]

def chunkRound1 : List Instr :=
  [.SD .x25 .x6 0x010#12, .LD .x6 .x3 0x1f8#12, .SD .x25 .x6 0x018#12,
   .ADDI .x25 .x25 0x020#12, .LD .x6 .x3 0x0c0#12, .SD .x21 .x6 0x000#12,
   .LD .x6 .x3 0x0c8#12, .SD .x21 .x6 0x008#12, .LD .x6 .x3 0x0d0#12,
   .SD .x21 .x6 0x010#12, .LD .x6 .x3 0x0d8#12, .SD .x21 .x6 0x018#12,
   .LD .x6 .x3 0x1e0#12, .SD .x21 .x6 0x020#12, .LD .x6 .x3 0x1e8#12,
   .SD .x21 .x6 0x028#12, .LD .x6 .x3 0x1f0#12, .SD .x21 .x6 0x030#12,
   .LD .x6 .x3 0x1f8#12, .SD .x21 .x6 0x038#12, .ADDI .x5 .x0 0x000#12,
   .ADDI .x10 .x21 0x000#12, .ADDI .x11 .x0 0x040#12, .ADDI .x12 .x21 0x000#12,
   .ADDI .x13 .x0 0x000#12, .ECALL, .LD .x6 .x21 0x000#12,
   .SD .x3 .x6 0x0c0#12, .LD .x6 .x21 0x008#12, .SD .x3 .x6 0x0c8#12,
   .LD .x6 .x21 0x010#12, .SD .x3 .x6 0x0d0#12, .LD .x6 .x21 0x018#12,
   .SD .x3 .x6 0x0d8#12, .LD .x6 .x3 0x460#12, .SD .x25 .x6 0x000#12,
   .LD .x6 .x3 0x468#12, .SD .x25 .x6 0x008#12, .LD .x6 .x3 0x470#12,
   .SD .x25 .x6 0x010#12, .LD .x6 .x3 0x478#12, .SD .x25 .x6 0x018#12,
   .ADDI .x25 .x25 0x020#12, .LD .x6 .x3 0x0c0#12, .SD .x21 .x6 0x000#12,
   .LD .x6 .x3 0x0c8#12, .SD .x21 .x6 0x008#12, .LD .x6 .x3 0x0d0#12,
   .SD .x21 .x6 0x010#12, .LD .x6 .x3 0x0d8#12, .SD .x21 .x6 0x018#12,
   .LD .x6 .x3 0x460#12, .SD .x21 .x6 0x020#12, .LD .x6 .x3 0x468#12,
   .SD .x21 .x6 0x028#12, .LD .x6 .x3 0x470#12, .SD .x21 .x6 0x030#12,
   .LD .x6 .x3 0x478#12, .SD .x21 .x6 0x038#12, .ADDI .x5 .x0 0x000#12,
   .ADDI .x10 .x21 0x000#12, .ADDI .x11 .x0 0x040#12, .ADDI .x12 .x21 0x000#12,
   .ADDI .x13 .x0 0x000#12, .ECALL, .LD .x6 .x21 0x000#12,
   .SD .x3 .x6 0x0c0#12, .LD .x6 .x21 0x008#12, .SD .x3 .x6 0x0c8#12,
   .LD .x6 .x21 0x010#12, .SD .x3 .x6 0x0d0#12, .LD .x6 .x21 0x018#12,
   .SD .x3 .x6 0x0d8#12, .LD .x6 .x3 0x320#12, .SLLI .x6 .x6 0x05#6,
   .ADDI .x6 .x6 0x040#12, .ADD .x22 .x3 .x6, .LD .x6 .x3 0x0c0#12,
   .SD .x22 .x6 0x000#12, .LD .x6 .x3 0x0c8#12, .SD .x22 .x6 0x008#12,
   .LD .x6 .x3 0x0d0#12, .SD .x22 .x6 0x010#12, .LD .x6 .x3 0x0d8#12,
   .SD .x22 .x6 0x018#12, .ADDI .x14 .x0 0x200#12, .LD .x15 .x3 0x358#12,
   .ADDI .x16 .x22 0x000#12, .JAL .x1 0x000b28#21, .LD .x6 .x3 0x320#12,
   .SLLI .x6 .x6 0x05#6, .ADDI .x6 .x6 0x040#12, .ADD .x22 .x3 .x6,
   .ADDI .x14 .x0 0x400#12, .LD .x15 .x3 0x358#12, .ADDI .x16 .x22 0x000#12,
   .JAL .x1 0x000b08#21, .LD .x6 .x3 0x320#12, .ADDI .x7 .x0 0x003#12,
   .BEQ .x6 .x7 0x0164#13]

def chunkRound2 : List Instr :=
  [.ADDI .x23 .x0 0x000#12, .LD .x14 .x3 0x340#12, .LD .x15 .x3 0x360#12,
   .SLLI .x6 .x23 0x05#6, .ADD .x10 .x14 .x6, .SLLI .x7 .x15 0x05#6,
   .ADD .x11 .x10 .x7, .LD .x6 .x3 0x320#12, .SLLI .x6 .x6 0x05#6,
   .ADDI .x6 .x6 0x040#12, .ADD .x12 .x3 .x6, .LD .x14 .x3 0x348#12,
   .SLLI .x6 .x23 0x05#6, .ADD .x13 .x14 .x6, .SLLI .x6 .x15 0x04#6,
   .ADDI .x7 .x0 0x200#12, .SUB .x20 .x7 .x6, .SLLI .x6 .x23 0x03#6,
   .ADD .x20 .x20 .x6, .JAL .x1 0x000954#21, .ADDI .x23 .x23 0x001#12,
   .LD .x15 .x3 0x360#12, .BNE .x23 .x15 0x1fac#13, .LD .x14 .x3 0x348#12,
   .LD .x15 .x3 0x350#12, .LD .x16 .x3 0x360#12, .SRLI .x16 .x16 0x01#6,
   .JAL .x1 0x00069c#21, .LD .x22 .x3 0x350#12, .ADDI .x22 .x22 0x020#12,
   .LD .x6 .x22 0x000#12, .SD .x25 .x6 0x000#12, .LD .x6 .x22 0x008#12,
   .SD .x25 .x6 0x008#12, .LD .x6 .x22 0x010#12, .SD .x25 .x6 0x010#12,
   .LD .x6 .x22 0x018#12, .SD .x25 .x6 0x018#12, .ADDI .x25 .x25 0x020#12,
   .LD .x6 .x3 0x0c0#12, .SD .x21 .x6 0x000#12, .LD .x6 .x3 0x0c8#12,
   .SD .x21 .x6 0x008#12, .LD .x6 .x3 0x0d0#12, .SD .x21 .x6 0x010#12,
   .LD .x6 .x3 0x0d8#12, .SD .x21 .x6 0x018#12, .LD .x6 .x22 0x000#12,
   .SD .x21 .x6 0x020#12, .LD .x6 .x22 0x008#12, .SD .x21 .x6 0x028#12,
   .LD .x6 .x22 0x010#12, .SD .x21 .x6 0x030#12, .LD .x6 .x22 0x018#12,
   .SD .x21 .x6 0x038#12, .ADDI .x5 .x0 0x000#12, .ADDI .x10 .x21 0x000#12,
   .ADDI .x11 .x0 0x040#12, .ADDI .x12 .x21 0x000#12, .ADDI .x13 .x0 0x000#12,
   .ECALL, .LD .x6 .x21 0x000#12, .SD .x3 .x6 0x0c0#12,
   .LD .x6 .x21 0x008#12, .SD .x3 .x6 0x0c8#12, .LD .x6 .x21 0x010#12,
   .SD .x3 .x6 0x0d0#12, .LD .x6 .x21 0x018#12, .SD .x3 .x6 0x0d8#12,
   .LD .x6 .x3 0x348#12, .SD .x3 .x6 0x340#12, .LD .x7 .x3 0x360#12,
   .SLLI .x6 .x7 0x05#6, .LD .x14 .x3 0x350#12, .ADD .x6 .x14 .x6,
   .SD .x3 .x6 0x348#12, .SRLI .x7 .x7 0x01#6, .SD .x3 .x7 0x360#12,
   .SLLI .x14 .x7 0x05#6, .ADD .x6 .x6 .x14, .SD .x3 .x6 0x350#12,
   .LD .x6 .x3 0x358#12, .SRLI .x6 .x6 0x01#6, .SD .x3 .x6 0x358#12,
   .LD .x6 .x3 0x320#12, .ADDI .x6 .x6 0x001#12, .SD .x3 .x6 0x320#12,
   .JAL .x0 0x1ffb84#21, .ADDI .x22 .x0 0x200#12, .LD .x6 .x22 0x000#12,
   .SD .x25 .x6 0x000#12, .LD .x6 .x22 0x008#12, .SD .x25 .x6 0x008#12,
   .LD .x6 .x22 0x010#12, .SD .x25 .x6 0x010#12, .LD .x6 .x22 0x018#12,
   .SD .x25 .x6 0x018#12, .ADDI .x25 .x25 0x020#12, .LD .x6 .x3 0x0c0#12,
   .SD .x21 .x6 0x000#12]

def chunkRound3 : List Instr :=
  [.LD .x6 .x3 0x0c8#12, .SD .x21 .x6 0x008#12, .LD .x6 .x3 0x0d0#12,
   .SD .x21 .x6 0x010#12, .LD .x6 .x3 0x0d8#12, .SD .x21 .x6 0x018#12,
   .LD .x6 .x22 0x000#12, .SD .x21 .x6 0x020#12, .LD .x6 .x22 0x008#12,
   .SD .x21 .x6 0x028#12, .LD .x6 .x22 0x010#12, .SD .x21 .x6 0x030#12,
   .LD .x6 .x22 0x018#12, .SD .x21 .x6 0x038#12, .ADDI .x5 .x0 0x000#12,
   .ADDI .x10 .x21 0x000#12, .ADDI .x11 .x0 0x040#12, .ADDI .x12 .x21 0x000#12,
   .ADDI .x13 .x0 0x000#12, .ECALL, .LD .x6 .x21 0x000#12,
   .SD .x3 .x6 0x0c0#12, .LD .x6 .x21 0x008#12, .SD .x3 .x6 0x0c8#12,
   .LD .x6 .x21 0x010#12, .SD .x3 .x6 0x0d0#12, .LD .x6 .x21 0x018#12,
   .SD .x3 .x6 0x0d8#12, .ADDI .x20 .x0 0x000#12, .LD .x6 .x3 0x0c0#12,
   .SD .x21 .x6 0x000#12, .LD .x6 .x3 0x0c8#12, .SD .x21 .x6 0x008#12,
   .LD .x6 .x3 0x0d0#12, .SD .x21 .x6 0x010#12, .LD .x6 .x3 0x0d8#12,
   .SD .x21 .x6 0x018#12, .ADDI .x6 .x0 0x000#12, .SLLI .x6 .x6 0x0b#6,
   .ADDI .x6 .x6 0x0a2#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x554#12,
   .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x2a9#12, .SLLI .x6 .x6 0x0b#6,
   .ADDI .x6 .x6 0x164#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x000#12,
   .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x000#12, .ADD .x6 .x6 .x20,
   .SD .x21 .x6 0x020#12, .SD .x21 .x0 0x028#12, .SD .x21 .x0 0x030#12,
   .SD .x21 .x0 0x038#12, .SLLI .x7 .x20 0x05#6, .ADDI .x7 .x7 0x200#12,
   .ADD .x12 .x3 .x7, .ADDI .x5 .x0 0x000#12, .ADDI .x10 .x21 0x000#12,
   .ADDI .x11 .x0 0x040#12, .ADDI .x13 .x0 0x000#12, .ECALL,
   .ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x007#12, .BNE .x20 .x6 0x1f70#13,
   .SD .x3 .x0 0x328#12, .SD .x3 .x0 0x330#12, .LD .x6 .x3 0x328#12,
   .SLLI .x6 .x6 0x05#6, .ADDI .x6 .x6 0x200#12, .ADD .x10 .x3 .x6,
   .LD .x11 .x3 0x330#12, .JAL .x1 0x000920#21, .SD .x3 .x10 0x338#12,
   .SLLI .x6 .x10 0x05#6, .ADDI .x7 .x0 0x000#12, .SLLI .x7 .x7 0x0b#6,
   .ADDI .x7 .x7 0x001#12, .SLLI .x7 .x7 0x0b#6, .ADDI .x7 .x7 0x000#12,
   .ADD .x22 .x7 .x6, .LD .x6 .x22 0x000#12, .SD .x25 .x6 0x000#12,
   .LD .x6 .x22 0x008#12, .SD .x25 .x6 0x008#12, .LD .x6 .x22 0x010#12,
   .SD .x25 .x6 0x010#12, .LD .x6 .x22 0x018#12, .SD .x25 .x6 0x018#12,
   .ADDI .x25 .x25 0x020#12, .ADDI .x22 .x22 0x400#12, .LD .x6 .x22 0x000#12,
   .SD .x25 .x6 0x000#12, .LD .x6 .x22 0x008#12, .SD .x25 .x6 0x008#12,
   .LD .x6 .x22 0x010#12, .SD .x25 .x6 0x010#12, .LD .x6 .x22 0x018#12,
   .SD .x25 .x6 0x018#12]

def chunkSeeds : List Instr :=
  [.ADDI .x25 .x25 0x020#12, .ADDI .x14 .x0 0x000#12, .SLLI .x14 .x14 0x0b#6,
   .ADDI .x14 .x14 0x002#12, .SLLI .x14 .x14 0x0b#6, .ADDI .x14 .x14 0x000#12,
   .LD .x20 .x3 0x338#12, .ADDI .x20 .x20 0x020#12, .ADDI .x28 .x0 0x005#12,
   .XORI .x6 .x20 0x001#12, .SLLI .x6 .x6 0x05#6, .ADD .x22 .x14 .x6,
   .LD .x6 .x22 0x000#12, .SD .x25 .x6 0x000#12, .LD .x6 .x22 0x008#12,
   .SD .x25 .x6 0x008#12, .LD .x6 .x22 0x010#12, .SD .x25 .x6 0x010#12,
   .LD .x6 .x22 0x018#12, .SD .x25 .x6 0x018#12, .ADDI .x25 .x25 0x020#12,
   .SRLI .x20 .x20 0x01#6, .ADDI .x28 .x28 0xfff#12, .BNE .x28 .x0 0x1fc8#13,
   .LD .x6 .x3 0x338#12, .XORI .x6 .x6 0x010#12, .SLLI .x6 .x6 0x05#6,
   .ADDI .x7 .x0 0x000#12, .SLLI .x7 .x7 0x0b#6, .ADDI .x7 .x7 0x003#12,
   .SLLI .x7 .x7 0x0b#6, .ADDI .x7 .x7 0x000#12, .ADD .x22 .x7 .x6,
   .LD .x6 .x22 0x000#12, .SD .x25 .x6 0x000#12, .LD .x6 .x22 0x008#12,
   .SD .x25 .x6 0x008#12, .LD .x6 .x22 0x010#12, .SD .x25 .x6 0x010#12,
   .LD .x6 .x22 0x018#12, .SD .x25 .x6 0x018#12, .ADDI .x25 .x25 0x020#12,
   .ADDI .x14 .x0 0x000#12, .SLLI .x14 .x14 0x0b#6, .ADDI .x14 .x14 0x003#12,
   .SLLI .x14 .x14 0x0b#6, .ADDI .x14 .x14 0x400#12, .LD .x20 .x3 0x338#12,
   .ANDI .x20 .x20 0x00f#12, .ADDI .x20 .x20 0x010#12, .ADDI .x28 .x0 0x004#12,
   .XORI .x6 .x20 0x001#12, .SLLI .x6 .x6 0x05#6, .ADD .x22 .x14 .x6,
   .LD .x6 .x22 0x000#12, .SD .x25 .x6 0x000#12, .LD .x6 .x22 0x008#12,
   .SD .x25 .x6 0x008#12, .LD .x6 .x22 0x010#12, .SD .x25 .x6 0x010#12,
   .LD .x6 .x22 0x018#12, .SD .x25 .x6 0x018#12, .ADDI .x25 .x25 0x020#12,
   .SRLI .x20 .x20 0x01#6, .ADDI .x28 .x28 0xfff#12, .BNE .x28 .x0 0x1fc8#13,
   .LD .x6 .x3 0x338#12, .ANDI .x6 .x6 0x00f#12, .XORI .x6 .x6 0x008#12,
   .SLLI .x6 .x6 0x05#6, .ADDI .x7 .x0 0x000#12, .SLLI .x7 .x7 0x0b#6,
   .ADDI .x7 .x7 0x004#12, .SLLI .x7 .x7 0x0b#6, .ADDI .x7 .x7 0x000#12,
   .ADD .x22 .x7 .x6, .LD .x6 .x22 0x000#12, .SD .x25 .x6 0x000#12,
   .LD .x6 .x22 0x008#12, .SD .x25 .x6 0x008#12, .LD .x6 .x22 0x010#12,
   .SD .x25 .x6 0x010#12, .LD .x6 .x22 0x018#12, .SD .x25 .x6 0x018#12,
   .ADDI .x25 .x25 0x020#12, .ADDI .x14 .x0 0x000#12, .SLLI .x14 .x14 0x0b#6,
   .ADDI .x14 .x14 0x004#12, .SLLI .x14 .x14 0x0b#6, .ADDI .x14 .x14 0x200#12,
   .LD .x20 .x3 0x338#12, .ANDI .x20 .x20 0x007#12, .ADDI .x20 .x20 0x008#12,
   .ADDI .x28 .x0 0x003#12, .XORI .x6 .x20 0x001#12, .SLLI .x6 .x6 0x05#6,
   .ADD .x22 .x14 .x6, .LD .x6 .x22 0x000#12, .SD .x25 .x6 0x000#12,
   .LD .x6 .x22 0x008#12]

def chunkQueries : List Instr :=
  [.SD .x25 .x6 0x008#12, .LD .x6 .x22 0x010#12, .SD .x25 .x6 0x010#12,
   .LD .x6 .x22 0x018#12, .SD .x25 .x6 0x018#12, .ADDI .x25 .x25 0x020#12,
   .SRLI .x20 .x20 0x01#6, .ADDI .x28 .x28 0xfff#12, .BNE .x28 .x0 0x1fc8#13,
   .LD .x6 .x3 0x338#12, .ANDI .x6 .x6 0x007#12, .XORI .x6 .x6 0x004#12,
   .SLLI .x6 .x6 0x05#6, .ADDI .x7 .x0 0x000#12, .SLLI .x7 .x7 0x0b#6,
   .ADDI .x7 .x7 0x004#12, .SLLI .x7 .x7 0x0b#6, .ADDI .x7 .x7 0x400#12,
   .ADD .x22 .x7 .x6, .LD .x6 .x22 0x000#12, .SD .x25 .x6 0x000#12,
   .LD .x6 .x22 0x008#12, .SD .x25 .x6 0x008#12, .LD .x6 .x22 0x010#12,
   .SD .x25 .x6 0x010#12, .LD .x6 .x22 0x018#12, .SD .x25 .x6 0x018#12,
   .ADDI .x25 .x25 0x020#12, .ADDI .x14 .x0 0x000#12, .SLLI .x14 .x14 0x0b#6,
   .ADDI .x14 .x14 0x004#12, .SLLI .x14 .x14 0x0b#6, .ADDI .x14 .x14 0x500#12,
   .LD .x20 .x3 0x338#12, .ANDI .x20 .x20 0x003#12, .ADDI .x20 .x20 0x004#12,
   .ADDI .x28 .x0 0x002#12, .XORI .x6 .x20 0x001#12, .SLLI .x6 .x6 0x05#6,
   .ADD .x22 .x14 .x6, .LD .x6 .x22 0x000#12, .SD .x25 .x6 0x000#12,
   .LD .x6 .x22 0x008#12, .SD .x25 .x6 0x008#12, .LD .x6 .x22 0x010#12,
   .SD .x25 .x6 0x010#12, .LD .x6 .x22 0x018#12, .SD .x25 .x6 0x018#12,
   .ADDI .x25 .x25 0x020#12, .SRLI .x20 .x20 0x01#6, .ADDI .x28 .x28 0xfff#12,
   .BNE .x28 .x0 0x1fc8#13, .LD .x6 .x3 0x330#12, .ADDI .x6 .x6 0x001#12,
   .SD .x3 .x6 0x330#12, .ADDI .x7 .x0 0x032#12, .BNE .x6 .x7 0x1d10#13,
   .LD .x6 .x3 0x328#12, .ADDI .x6 .x6 0x001#12, .SD .x3 .x6 0x328#12,
   .ADDI .x7 .x0 0x007#12, .BNE .x6 .x7 0x1cf8#13]

def chunkBottom : List Instr :=
  [.LD .x20 .x24 0x000#12, .SLLI .x6 .x20 0x05#6, .ADD .x23 .x18 .x6,
   .LD .x6 .x23 0x000#12, .SD .x25 .x6 0x000#12, .LD .x6 .x23 0x008#12,
   .SD .x25 .x6 0x008#12, .LD .x6 .x23 0x010#12, .SD .x25 .x6 0x010#12,
   .LD .x6 .x23 0x018#12, .SD .x25 .x6 0x018#12, .ADDI .x25 .x25 0x020#12,
   .ADD .x20 .x20 .x19, .ADDI .x28 .x0 0x000#12, .SLLI .x28 .x28 0x0b#6,
   .ADDI .x28 .x28 0x014#12, .BEQ .x28 .x0 0x0040#13, .XORI .x7 .x20 0x001#12,
   .SLLI .x7 .x7 0x05#6, .ADD .x23 .x9 .x7, .LD .x6 .x23 0x000#12,
   .SD .x25 .x6 0x000#12, .LD .x6 .x23 0x008#12, .SD .x25 .x6 0x008#12,
   .LD .x6 .x23 0x010#12, .SD .x25 .x6 0x010#12, .LD .x6 .x23 0x018#12,
   .SD .x25 .x6 0x018#12, .ADDI .x25 .x25 0x020#12, .SRLI .x20 .x20 0x01#6,
   .ADDI .x28 .x28 0xfff#12, .BNE .x28 .x0 0x1fc8#13, .ADDI .x24 .x24 0x008#12,
   .ADDI .x27 .x27 0xfff#12, .BNE .x27 .x0 0x1f78#13, .LD .x6 .x3 0x318#12,
   .SUB .x11 .x25 .x6, .ADDI .x5 .x0 0x001#12, .ADDI .x10 .x0 0x000#12,
   .ECALL, .ADDI .x11 .x0 0x000#12, .ADDI .x5 .x0 0x001#12,
   .ADDI .x10 .x0 0x000#12, .ECALL]

set_option maxRecDepth 8192 in
private theorem openingMainInstrs_eq_chunks :
    openingMainInstrs = chunkDispatch ++ (chunkMask ++ (chunkCaps ++ (chunkEncode ++ (chunkFs ++ (chunkWeight ++ (chunkRound0 ++ (chunkRound1 ++ (chunkRound2 ++ (chunkRound3 ++ (chunkSeeds ++ (chunkQueries ++ chunkBottom))))))))))) := by
  decide

private theorem hasSlice_split {img : Image} {base : Nat} (a b : List Instr)
    (h : HasSlice img base (a ++ b)) :
    HasSlice img base a ∧ HasSlice img (base + a.length) b := by
  refine ⟨?_, ?_⟩
  · have h1 := hasSlice_extract (sub := a) h 0 (by simp) (by simp [List.take_left'])
    simpa only [Nat.add_zero] using h1
  · exact hasSlice_extract (sub := b) h a.length (by simp) (by simp [List.drop_left'])

private theorem chunk_slices_all :
    HasSlice (submission.image .opening) 0 chunkDispatch ∧
    HasSlice (submission.image .opening) 47 chunkMask ∧
    HasSlice (submission.image .opening) 59 chunkCaps ∧
    HasSlice (submission.image .opening) 90 chunkEncode ∧
    HasSlice (submission.image .opening) 116 chunkFs ∧
    HasSlice (submission.image .opening) 205 chunkWeight ∧
    HasSlice (submission.image .opening) 255 chunkRound0 ∧
    HasSlice (submission.image .opening) 355 chunkRound1 ∧
    HasSlice (submission.image .opening) 455 chunkRound2 ∧
    HasSlice (submission.image .opening) 555 chunkRound3 ∧
    HasSlice (submission.image .opening) 655 chunkSeeds ∧
    HasSlice (submission.image .opening) 755 chunkQueries ∧
    HasSlice (submission.image .opening) 817 chunkBottom := by
  have h0 : HasSlice (submission.image .opening) 0 (chunkDispatch ++ (chunkMask ++ (chunkCaps ++ (chunkEncode ++ (chunkFs ++ (chunkWeight ++ (chunkRound0 ++ (chunkRound1 ++ (chunkRound2 ++ (chunkRound3 ++ (chunkSeeds ++ (chunkQueries ++ chunkBottom)))))))))))) := by
    rw [← openingMainInstrs_eq_chunks]; exact opening_hasMainSlice
  have ⟨h_chunkDispatch, h1⟩ := hasSlice_split chunkDispatch _ h0
  rw [show 0 + chunkDispatch.length = 47 from rfl] at h1
  have ⟨h_chunkMask, h2⟩ := hasSlice_split chunkMask _ h1
  rw [show 47 + chunkMask.length = 59 from rfl] at h2
  have ⟨h_chunkCaps, h3⟩ := hasSlice_split chunkCaps _ h2
  rw [show 59 + chunkCaps.length = 90 from rfl] at h3
  have ⟨h_chunkEncode, h4⟩ := hasSlice_split chunkEncode _ h3
  rw [show 90 + chunkEncode.length = 116 from rfl] at h4
  have ⟨h_chunkFs, h5⟩ := hasSlice_split chunkFs _ h4
  rw [show 116 + chunkFs.length = 205 from rfl] at h5
  have ⟨h_chunkWeight, h6⟩ := hasSlice_split chunkWeight _ h5
  rw [show 205 + chunkWeight.length = 255 from rfl] at h6
  have ⟨h_chunkRound0, h7⟩ := hasSlice_split chunkRound0 _ h6
  rw [show 255 + chunkRound0.length = 355 from rfl] at h7
  have ⟨h_chunkRound1, h8⟩ := hasSlice_split chunkRound1 _ h7
  rw [show 355 + chunkRound1.length = 455 from rfl] at h8
  have ⟨h_chunkRound2, h9⟩ := hasSlice_split chunkRound2 _ h8
  rw [show 455 + chunkRound2.length = 555 from rfl] at h9
  have ⟨h_chunkRound3, h10⟩ := hasSlice_split chunkRound3 _ h9
  rw [show 555 + chunkRound3.length = 655 from rfl] at h10
  have ⟨h_chunkSeeds, h11⟩ := hasSlice_split chunkSeeds _ h10
  rw [show 655 + chunkSeeds.length = 755 from rfl] at h11
  have ⟨h_chunkQueries, h_chunkBottom⟩ := hasSlice_split chunkQueries chunkBottom h11
  rw [show 755 + chunkQueries.length = 817 from rfl] at h_chunkBottom
  exact ⟨h_chunkDispatch, h_chunkMask, h_chunkCaps, h_chunkEncode, h_chunkFs, h_chunkWeight, h_chunkRound0, h_chunkRound1, h_chunkRound2, h_chunkRound3, h_chunkSeeds, h_chunkQueries, h_chunkBottom⟩

theorem hasSlice_chunkDispatch : HasSlice (submission.image .opening) 0 chunkDispatch :=
  chunk_slices_all.1
theorem hasSlice_chunkMask : HasSlice (submission.image .opening) 47 chunkMask :=
  chunk_slices_all.2.1
theorem hasSlice_chunkCaps : HasSlice (submission.image .opening) 59 chunkCaps :=
  chunk_slices_all.2.2.1
theorem hasSlice_chunkEncode : HasSlice (submission.image .opening) 90 chunkEncode :=
  chunk_slices_all.2.2.2.1
theorem hasSlice_chunkFs : HasSlice (submission.image .opening) 116 chunkFs :=
  chunk_slices_all.2.2.2.2.1
theorem hasSlice_chunkWeight : HasSlice (submission.image .opening) 205 chunkWeight :=
  chunk_slices_all.2.2.2.2.2.1
theorem hasSlice_chunkRound0 : HasSlice (submission.image .opening) 255 chunkRound0 :=
  chunk_slices_all.2.2.2.2.2.2.1
theorem hasSlice_chunkRound1 : HasSlice (submission.image .opening) 355 chunkRound1 :=
  chunk_slices_all.2.2.2.2.2.2.2.1
theorem hasSlice_chunkRound2 : HasSlice (submission.image .opening) 455 chunkRound2 :=
  chunk_slices_all.2.2.2.2.2.2.2.2.1
theorem hasSlice_chunkRound3 : HasSlice (submission.image .opening) 555 chunkRound3 :=
  chunk_slices_all.2.2.2.2.2.2.2.2.2.1
theorem hasSlice_chunkSeeds : HasSlice (submission.image .opening) 655 chunkSeeds :=
  chunk_slices_all.2.2.2.2.2.2.2.2.2.2.1
theorem hasSlice_chunkQueries : HasSlice (submission.image .opening) 755 chunkQueries :=
  chunk_slices_all.2.2.2.2.2.2.2.2.2.2.2.1
theorem hasSlice_chunkBottom : HasSlice (submission.image .opening) 817 chunkBottom :=
  chunk_slices_all.2.2.2.2.2.2.2.2.2.2.2.2

theorem slice_of_chunk {base : Nat} {chunk sub : List Instr}
    (hchunk : HasSlice (submission.image .opening) base chunk)
    (off : Nat) (hle : off + sub.length ≤ chunk.length)
    (heq : (chunk.drop off).take sub.length = sub) :
    HasSlice (submission.image .opening) (base + off) sub :=
  hasSlice_extract hchunk off hle heq

theorem fetch_of_chunk {base : Nat} {chunk : List Instr}
    (hchunk : HasSlice (submission.image .opening) base chunk)
    (off : Nat) (i : Instr) (s : MachineState)
    (hlt : off < chunk.length)
    (heq : chunk[off]'hlt = i)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + off))) :
    fetch (submission.image .opening) s = some (.base i) := by
  have hf := fetch_of_hasSlice hchunk s off hlt hpc
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, heq] at hf
  exact hf

end CommitGolfCandidate.OpeningChunks
