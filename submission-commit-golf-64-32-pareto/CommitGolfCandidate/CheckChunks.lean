import CommitGolfCandidate.CheckSlices

/-!
# Pre-Decoded Instruction Chunks for `submission.image .check` (`0..911`)

Partitions `checkMainInstrs` (912 instructions) into 12 small literal `List Instr`
chunks, verified once against `check_hasMainSlice`.
-/

namespace CommitGolfCandidate.CheckChunks

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.CheckSlices

set_option maxRecDepth 65536

private theorem hasSlice_split {image : Image} {base : Nat} (a b : List Instr)
    (h : HasSlice image base (a ++ b)) :
    HasSlice image base a ∧ HasSlice image (base + a.length) b :=
  ⟨hasSlice_extract h 0 (by simp) (by simp),
   hasSlice_extract h a.length (by simp) (by simp)⟩

def chunkEntryMode0 : List Instr :=
  [.ADDI .x26 .x11 0x0#12, .ADDI .x24 .x13 0x0#12, .ADDI .x8 .x14 0x0#12,
   .ADDI .x25 .x15 0x0#12, .ADDI .x27 .x16 0x0#12, .ADDI .x3 .x0 0x0#12,
   .SLLI .x3 .x3 0xb#6, .ADDI .x3 .x3 0x5#12, .SLLI .x3 .x3 0xb#6,
   .ADDI .x3 .x3 0x0#12, .ADDI .x21 .x0 0x0#12, .SLLI .x21 .x21 0xb#6,
   .ADDI .x21 .x21 0x100#12, .BEQ .x27 .x0 0xe04#13, .ADDI .x6 .x0 0x80#12,
   .BGEU .x27 .x6 0xd4#13, .ADDI .x6 .x0 0x0#12, .SLLI .x6 .x6 0xb#6,
   .ADDI .x6 .x6 0x2a0#12, .MUL .x7 .x27 .x6, .ADDI .x7 .x7 0x200#12,
   .BNE .x7 .x17 0xdd8#13, .ADDI .x20 .x0 0x0#12, .ADDI .x22 .x0 0x200#12,
   .LD .x6 .x25 0x0#12, .SD .x22 .x6 0x0#12, .LD .x6 .x25 0x8#12,
   .SD .x22 .x6 0x8#12, .LD .x6 .x25 0x10#12, .SD .x22 .x6 0x10#12,
   .LD .x6 .x25 0x18#12, .SD .x22 .x6 0x18#12, .ADDI .x25 .x25 0x20#12,
   .ADDI .x22 .x22 0x20#12, .ADDI .x20 .x20 0x1#12, .ADDI .x6 .x0 0x10#12,
   .BNE .x20 .x6 0x1fd0#13, .JAL .x1 0xf54#21, .ADDI .x14 .x0 0x0#12,
   .SLLI .x14 .x14 0xb#6, .ADDI .x14 .x14 0x1#12, .SLLI .x14 .x14 0xb#6,
   .ADDI .x14 .x14 0x0#12, .ADDI .x15 .x0 0x0#12, .SLLI .x15 .x15 0xb#6,
   .ADDI .x15 .x15 0x2#12, .SLLI .x15 .x15 0xb#6, .ADDI .x15 .x15 0x0#12,
   .ADDI .x16 .x0 0x20#12, .JAL .x1 0xe78#21, .ADDI .x22 .x0 0x0#12,
   .SLLI .x22 .x22 0xb#6, .ADDI .x22 .x22 0x2#12, .SLLI .x22 .x22 0xb#6,
   .ADDI .x22 .x22 0x20#12, .LD .x6 .x22 0x0#12, .LD .x7 .x26 0x0#12,
   .BNE .x6 .x7 0xd48#13, .LD .x6 .x22 0x8#12, .LD .x7 .x26 0x8#12,
   .BNE .x6 .x7 0xd3c#13, .LD .x6 .x22 0x10#12, .LD .x7 .x26 0x10#12,
   .BNE .x6 .x7 0xd30#13, .LD .x6 .x22 0x18#12, .LD .x7 .x26 0x18#12,
   .BNE .x6 .x7 0xd24#13, .JAL .x0 0xc90#21]

def chunkM1MaskLen : List Instr :=
  [.ADDI .x20 .x0 0x0#12, .ADDI .x22 .x0 0x0#12, .SLLI .x6 .x20 0x3#6,
   .ADD .x6 .x24 .x6, .LD .x6 .x6 0x0#12, .SRLI .x6 .x6 0x14#6,
   .ADDI .x7 .x0 0x1#12, .SLL .x7 .x7 .x6, .OR .x22 .x22 .x7,
   .ADDI .x20 .x20 0x1#12, .BNE .x20 .x27 0x1fe0#13, .SD .x3 .x22 0x308#12,
   .ADDI .x20 .x0 0x0#12, .ADDI .x15 .x0 0x0#12, .SRL .x6 .x22 .x20,
   .ANDI .x6 .x6 0x1#12, .ADD .x15 .x15 .x6, .ADDI .x20 .x20 0x1#12,
   .ADDI .x6 .x0 0x10#12, .BNE .x20 .x6 0x1fec#13, .SD .x3 .x15 0x310#12,
   .ADDI .x6 .x0 0x0#12, .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x2a0#12,
   .MUL .x7 .x27 .x6, .ADDI .x6 .x0 0x0#12, .SLLI .x6 .x6 0xb#6,
   .ADDI .x6 .x6 0x68#12, .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0xc0#12,
   .ADD .x7 .x7 .x6, .SLLI .x6 .x15 0x5#6, .ADD .x7 .x7 .x6,
   .BNE .x7 .x17 0xc98#13, .LD .x6 .x26 0x0#12, .SD .x3 .x6 0x0#12,
   .LD .x6 .x26 0x8#12, .SD .x3 .x6 0x8#12, .LD .x6 .x26 0x10#12,
   .SD .x3 .x6 0x10#12, .LD .x6 .x26 0x18#12, .SD .x3 .x6 0x18#12,
   .ADDI .x6 .x0 0x0#12, .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x86#12,
   .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x414#12, .SLLI .x6 .x6 0xb#6,
   .ADDI .x6 .x6 0x727#12, .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x541#12,
   .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x320#12, .SLLI .x6 .x6 0xb#6,
   .ADDI .x6 .x6 0x0#12, .LD .x7 .x3 0x308#12, .ADD .x6 .x6 .x7,
   .SD .x21 .x6 0x0#12, .SD .x21 .x0 0x8#12, .SD .x21 .x0 0x10#12,
   .SD .x21 .x0 0x18#12, .LD .x6 .x3 0x0#12, .SD .x21 .x6 0x20#12,
   .LD .x6 .x3 0x8#12, .SD .x21 .x6 0x28#12, .LD .x6 .x3 0x10#12,
   .SD .x21 .x6 0x30#12, .LD .x6 .x3 0x18#12, .SD .x21 .x6 0x38#12,
   .ADDI .x5 .x0 0x0#12, .ADDI .x10 .x21 0x0#12, .ADDI .x11 .x0 0x40#12,
   .ADDI .x12 .x21 0x0#12, .ADDI .x13 .x0 0x0#12, .ECALL,
   .LD .x6 .x21 0x0#12, .SD .x3 .x6 0xc0#12, .LD .x6 .x21 0x8#12,
   .SD .x3 .x6 0xc8#12, .LD .x6 .x21 0x10#12, .SD .x3 .x6 0xd0#12,
   .LD .x6 .x21 0x18#12, .SD .x3 .x6 0xd8#12, .ADDI .x20 .x0 0x0#12]

def chunkM1Caps : List Instr :=
  [.LD .x6 .x3 0x308#12, .SRL .x6 .x6 .x20, .ANDI .x6 .x6 0x1#12,
   .BEQ .x6 .x0 0xa8#13, .SLLI .x6 .x20 0x5#6, .ADDI .x22 .x6 0x200#12,
   .LD .x6 .x25 0x0#12, .SD .x22 .x6 0x0#12, .LD .x6 .x25 0x8#12,
   .SD .x22 .x6 0x8#12, .LD .x6 .x25 0x10#12, .SD .x22 .x6 0x10#12,
   .LD .x6 .x25 0x18#12, .SD .x22 .x6 0x18#12, .ADDI .x25 .x25 0x20#12,
   .LD .x6 .x3 0xc0#12, .SD .x21 .x6 0x0#12, .LD .x6 .x3 0xc8#12,
   .SD .x21 .x6 0x8#12, .LD .x6 .x3 0xd0#12, .SD .x21 .x6 0x10#12,
   .LD .x6 .x3 0xd8#12, .SD .x21 .x6 0x18#12, .LD .x6 .x22 0x0#12,
   .SD .x21 .x6 0x20#12, .LD .x6 .x22 0x8#12, .SD .x21 .x6 0x28#12,
   .LD .x6 .x22 0x10#12, .SD .x21 .x6 0x30#12, .LD .x6 .x22 0x18#12,
   .SD .x21 .x6 0x38#12, .ADDI .x5 .x0 0x0#12, .ADDI .x10 .x21 0x0#12,
   .ADDI .x11 .x0 0x40#12, .ADDI .x12 .x21 0x0#12, .ADDI .x13 .x0 0x0#12,
   .ECALL, .LD .x6 .x21 0x0#12, .SD .x3 .x6 0xc0#12,
   .LD .x6 .x21 0x8#12, .SD .x3 .x6 0xc8#12, .LD .x6 .x21 0x10#12,
   .SD .x3 .x6 0xd0#12, .LD .x6 .x21 0x18#12, .SD .x3 .x6 0xd8#12,
   .ADDI .x20 .x20 0x1#12, .ADDI .x6 .x0 0x10#12, .BNE .x20 .x6 0x1f44#13,
   .LD .x6 .x3 0xc0#12, .SD .x3 .x6 0x20#12, .LD .x6 .x3 0xc8#12,
   .SD .x3 .x6 0x28#12, .LD .x6 .x3 0xd0#12, .SD .x3 .x6 0x30#12,
   .LD .x6 .x3 0xd8#12, .SD .x3 .x6 0x38#12, .ADDI .x6 .x0 0x1#12,
   .SD .x3 .x6 0x1e0#12, .SD .x3 .x0 0x1e8#12, .SD .x3 .x0 0x1f0#12,
   .SD .x3 .x0 0x1f8#12, .SD .x3 .x0 0xe0#12, .SD .x3 .x0 0xe8#12,
   .SD .x3 .x0 0xf0#12, .SD .x3 .x0 0xf8#12, .ADDI .x20 .x0 0x0#12]

def chunkM1Rdx : List Instr :=
  [.LD .x6 .x3 0x308#12, .SRL .x6 .x6 .x20, .ANDI .x6 .x6 0x1#12,
   .BEQ .x6 .x0 0x90#13, .SLLI .x6 .x20 0x5#6, .ADDI .x22 .x6 0x400#12,
   .LD .x6 .x3 0x1e0#12, .SD .x22 .x6 0x0#12, .LD .x6 .x3 0x1e8#12,
   .SD .x22 .x6 0x8#12, .LD .x6 .x3 0x1f0#12, .SD .x22 .x6 0x10#12,
   .LD .x6 .x3 0x1f8#12, .SD .x22 .x6 0x18#12, .SLLI .x6 .x20 0x5#6,
   .ADDI .x10 .x6 0x200#12, .ADDI .x11 .x3 0x1e0#12, .ADDI .x12 .x3 0x1c0#12,
   .JAL .x1 0xadc#21, .LD .x6 .x3 0xe0#12, .LD .x7 .x3 0x1c0#12,
   .XOR .x6 .x6 .x7, .SD .x3 .x6 0xe0#12, .LD .x6 .x3 0xe8#12,
   .LD .x7 .x3 0x1c8#12, .XOR .x6 .x6 .x7, .SD .x3 .x6 0xe8#12,
   .LD .x6 .x3 0xf0#12, .LD .x7 .x3 0x1d0#12, .XOR .x6 .x6 .x7,
   .SD .x3 .x6 0xf0#12, .LD .x6 .x3 0xf8#12, .LD .x7 .x3 0x1d8#12,
   .XOR .x6 .x6 .x7, .SD .x3 .x6 0xf8#12, .ADDI .x10 .x3 0x1e0#12,
   .ADDI .x11 .x3 0x20#12, .ADDI .x12 .x3 0x1e0#12, .JAL .x1 0xa8c#21,
   .ADDI .x20 .x20 0x1#12, .ADDI .x6 .x0 0x10#12, .BNE .x20 .x6 0x1f5c#13,
   .SD .x3 .x0 0x320#12, .ADDI .x6 .x0 0x8#12, .SD .x3 .x6 0x358#12]

def chunkM1RoundA : List Instr :=
  [.LD .x6 .x25 0x0#12, .SD .x3 .x6 0x1e0#12, .LD .x6 .x25 0x8#12,
   .SD .x3 .x6 0x1e8#12, .LD .x6 .x25 0x10#12, .SD .x3 .x6 0x1f0#12,
   .LD .x6 .x25 0x18#12, .SD .x3 .x6 0x1f8#12, .ADDI .x25 .x25 0x20#12,
   .LD .x6 .x3 0xc0#12, .SD .x21 .x6 0x0#12, .LD .x6 .x3 0xc8#12,
   .SD .x21 .x6 0x8#12, .LD .x6 .x3 0xd0#12, .SD .x21 .x6 0x10#12,
   .LD .x6 .x3 0xd8#12, .SD .x21 .x6 0x18#12, .LD .x6 .x3 0x1e0#12,
   .SD .x21 .x6 0x20#12, .LD .x6 .x3 0x1e8#12, .SD .x21 .x6 0x28#12,
   .LD .x6 .x3 0x1f0#12, .SD .x21 .x6 0x30#12, .LD .x6 .x3 0x1f8#12,
   .SD .x21 .x6 0x38#12, .ADDI .x5 .x0 0x0#12, .ADDI .x10 .x21 0x0#12,
   .ADDI .x11 .x0 0x40#12, .ADDI .x12 .x21 0x0#12, .ADDI .x13 .x0 0x0#12,
   .ECALL, .LD .x6 .x21 0x0#12, .SD .x3 .x6 0xc0#12,
   .LD .x6 .x21 0x8#12, .SD .x3 .x6 0xc8#12, .LD .x6 .x21 0x10#12,
   .SD .x3 .x6 0xd0#12, .LD .x6 .x21 0x18#12, .SD .x3 .x6 0xd8#12,
   .LD .x6 .x25 0x0#12, .SD .x3 .x6 0x460#12, .LD .x6 .x25 0x8#12,
   .SD .x3 .x6 0x468#12, .LD .x6 .x25 0x10#12, .SD .x3 .x6 0x470#12,
   .LD .x6 .x25 0x18#12, .SD .x3 .x6 0x478#12, .ADDI .x25 .x25 0x20#12,
   .LD .x6 .x3 0xc0#12, .SD .x21 .x6 0x0#12, .LD .x6 .x3 0xc8#12,
   .SD .x21 .x6 0x8#12, .LD .x6 .x3 0xd0#12, .SD .x21 .x6 0x10#12,
   .LD .x6 .x3 0xd8#12, .SD .x21 .x6 0x18#12, .LD .x6 .x3 0x460#12,
   .SD .x21 .x6 0x20#12, .LD .x6 .x3 0x468#12, .SD .x21 .x6 0x28#12,
   .LD .x6 .x3 0x470#12, .SD .x21 .x6 0x30#12, .LD .x6 .x3 0x478#12,
   .SD .x21 .x6 0x38#12, .ADDI .x5 .x0 0x0#12, .ADDI .x10 .x21 0x0#12,
   .ADDI .x11 .x0 0x40#12, .ADDI .x12 .x21 0x0#12, .ADDI .x13 .x0 0x0#12,
   .ECALL, .LD .x6 .x21 0x0#12, .SD .x3 .x6 0xc0#12,
   .LD .x6 .x21 0x8#12, .SD .x3 .x6 0xc8#12, .LD .x6 .x21 0x10#12,
   .SD .x3 .x6 0xd0#12, .LD .x6 .x21 0x18#12, .SD .x3 .x6 0xd8#12,
   .LD .x6 .x3 0x320#12, .SLLI .x6 .x6 0x5#6, .ADDI .x6 .x6 0x40#12,
   .ADD .x22 .x3 .x6, .LD .x6 .x3 0xc0#12, .SD .x22 .x6 0x0#12,
   .LD .x6 .x3 0xc8#12, .SD .x22 .x6 0x8#12, .LD .x6 .x3 0xd0#12,
   .SD .x22 .x6 0x10#12, .LD .x6 .x3 0xd8#12, .SD .x22 .x6 0x18#12,
   .ADDI .x10 .x3 0x460#12, .ADDI .x11 .x22 0x0#12, .ADDI .x12 .x3 0x1c0#12,
   .JAL .x1 0x8fc#21, .LD .x6 .x3 0xe0#12, .LD .x7 .x3 0x460#12,
   .XOR .x6 .x6 .x7, .SD .x3 .x6 0x180#12, .LD .x6 .x3 0xe8#12,
   .LD .x7 .x3 0x468#12, .XOR .x6 .x6 .x7, .SD .x3 .x6 0x188#12,
   .LD .x6 .x3 0xf0#12, .LD .x7 .x3 0x470#12, .XOR .x6 .x6 .x7,
   .SD .x3 .x6 0x190#12, .LD .x6 .x3 0xf8#12, .LD .x7 .x3 0x478#12,
   .XOR .x6 .x6 .x7, .SD .x3 .x6 0x198#12, .LD .x6 .x3 0x180#12,
   .LD .x7 .x3 0x1c0#12, .XOR .x6 .x6 .x7]

def chunkM1RoundB : List Instr :=
  [.SD .x3 .x6 0x180#12, .LD .x6 .x3 0x188#12, .LD .x7 .x3 0x1c8#12,
   .XOR .x6 .x6 .x7, .SD .x3 .x6 0x188#12, .LD .x6 .x3 0x190#12,
   .LD .x7 .x3 0x1d0#12, .XOR .x6 .x6 .x7, .SD .x3 .x6 0x190#12,
   .LD .x6 .x3 0x198#12, .LD .x7 .x3 0x1d8#12, .XOR .x6 .x6 .x7,
   .SD .x3 .x6 0x198#12, .LD .x6 .x3 0x320#12, .SLLI .x6 .x6 0x5#6,
   .ADDI .x6 .x6 0x40#12, .ADD .x22 .x3 .x6, .ADDI .x10 .x3 0x180#12,
   .ADDI .x11 .x22 0x0#12, .ADDI .x12 .x3 0x1c0#12, .JAL .x1 0x85c#21,
   .LD .x6 .x3 0x1e0#12, .LD .x7 .x3 0x1c0#12, .XOR .x6 .x6 .x7,
   .SD .x3 .x6 0xe0#12, .LD .x6 .x3 0x1e8#12, .LD .x7 .x3 0x1c8#12,
   .XOR .x6 .x6 .x7, .SD .x3 .x6 0xe8#12, .LD .x6 .x3 0x1f0#12,
   .LD .x7 .x3 0x1d0#12, .XOR .x6 .x6 .x7, .SD .x3 .x6 0xf0#12,
   .LD .x6 .x3 0x1f8#12, .LD .x7 .x3 0x1d8#12, .XOR .x6 .x6 .x7,
   .SD .x3 .x6 0xf8#12, .LD .x6 .x3 0x320#12, .SLLI .x6 .x6 0x5#6,
   .ADDI .x6 .x6 0x40#12, .ADD .x22 .x3 .x6, .ADDI .x14 .x0 0x400#12,
   .LD .x15 .x3 0x358#12, .ADDI .x16 .x22 0x0#12, .JAL .x1 0xc9c#21,
   .LD .x6 .x3 0x320#12, .SLLI .x6 .x6 0x5#6, .ADDI .x6 .x6 0x100#12,
   .ADD .x22 .x3 .x6, .LD .x6 .x25 0x0#12, .SD .x22 .x6 0x0#12,
   .LD .x6 .x25 0x8#12, .SD .x22 .x6 0x8#12, .LD .x6 .x25 0x10#12,
   .SD .x22 .x6 0x10#12, .LD .x6 .x25 0x18#12, .SD .x22 .x6 0x18#12,
   .ADDI .x25 .x25 0x20#12, .LD .x6 .x3 0xc0#12, .SD .x21 .x6 0x0#12,
   .LD .x6 .x3 0xc8#12, .SD .x21 .x6 0x8#12, .LD .x6 .x3 0xd0#12,
   .SD .x21 .x6 0x10#12, .LD .x6 .x3 0xd8#12, .SD .x21 .x6 0x18#12,
   .LD .x6 .x22 0x0#12, .SD .x21 .x6 0x20#12, .LD .x6 .x22 0x8#12,
   .SD .x21 .x6 0x28#12, .LD .x6 .x22 0x10#12, .SD .x21 .x6 0x30#12,
   .LD .x6 .x22 0x18#12, .SD .x21 .x6 0x38#12, .ADDI .x5 .x0 0x0#12,
   .ADDI .x10 .x21 0x0#12, .ADDI .x11 .x0 0x40#12, .ADDI .x12 .x21 0x0#12,
   .ADDI .x13 .x0 0x0#12, .ECALL, .LD .x6 .x21 0x0#12,
   .SD .x3 .x6 0xc0#12, .LD .x6 .x21 0x8#12, .SD .x3 .x6 0xc8#12,
   .LD .x6 .x21 0x10#12, .SD .x3 .x6 0xd0#12, .LD .x6 .x21 0x18#12,
   .SD .x3 .x6 0xd8#12, .LD .x6 .x3 0x358#12, .SRLI .x6 .x6 0x1#6,
   .SD .x3 .x6 0x358#12, .LD .x6 .x3 0x320#12, .ADDI .x6 .x6 0x1#12,
   .SD .x3 .x6 0x320#12, .ADDI .x7 .x0 0x4#12, .BNE .x6 .x7 0x1cc0#13,
   .ADDI .x10 .x3 0x160#12, .ADDI .x11 .x0 0x400#12, .ADDI .x12 .x3 0x1c0#12,
   .JAL .x1 0x720#21, .LD .x6 .x3 0x1c0#12, .LD .x7 .x3 0xe0#12,
   .BNE .x6 .x7 0x6b4#13, .LD .x6 .x3 0x1c8#12, .LD .x7 .x3 0xe8#12,
   .BNE .x6 .x7 0x6a8#13, .LD .x6 .x3 0x1d0#12, .LD .x7 .x3 0xf0#12,
   .BNE .x6 .x7 0x69c#13, .LD .x6 .x3 0x1d8#12, .LD .x7 .x3 0xf8#12,
   .BNE .x6 .x7 0x690#13, .ADDI .x20 .x0 0x0#12]

def chunkM1Seeds : List Instr :=
  [.LD .x6 .x3 0xc0#12, .SD .x21 .x6 0x0#12, .LD .x6 .x3 0xc8#12,
   .SD .x21 .x6 0x8#12, .LD .x6 .x3 0xd0#12, .SD .x21 .x6 0x10#12,
   .LD .x6 .x3 0xd8#12, .SD .x21 .x6 0x18#12, .ADDI .x6 .x0 0x0#12,
   .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0xa2#12, .SLLI .x6 .x6 0xb#6,
   .ADDI .x6 .x6 0x554#12, .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x2a9#12,
   .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x164#12, .SLLI .x6 .x6 0xb#6,
   .ADDI .x6 .x6 0x0#12, .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x0#12,
   .ADD .x6 .x6 .x20, .SD .x21 .x6 0x20#12, .SD .x21 .x0 0x28#12,
   .SD .x21 .x0 0x30#12, .SD .x21 .x0 0x38#12, .SLLI .x7 .x20 0x5#6,
   .ADDI .x7 .x7 0x200#12, .ADD .x12 .x3 .x7, .ADDI .x5 .x0 0x0#12,
   .ADDI .x10 .x21 0x0#12, .ADDI .x11 .x0 0x40#12, .ADDI .x13 .x0 0x0#12,
   .ECALL, .ADDI .x20 .x20 0x1#12, .ADDI .x6 .x0 0x7#12,
   .BNE .x20 .x6 0x1f70#13, .SD .x3 .x0 0x328#12]

def chunkM1Query0 : List Instr :=
  [.SD .x3 .x0 0x330#12, .LD .x6 .x3 0x328#12, .SLLI .x6 .x6 0x5#6,
   .ADDI .x6 .x6 0x200#12, .ADD .x10 .x3 .x6, .LD .x11 .x3 0x330#12,
   .JAL .x1 0xbb4#21, .SD .x3 .x10 0x338#12, .LD .x6 .x25 0x0#12,
   .SD .x3 .x6 0x420#12, .LD .x6 .x25 0x8#12, .SD .x3 .x6 0x428#12,
   .LD .x6 .x25 0x10#12, .SD .x3 .x6 0x430#12, .LD .x6 .x25 0x18#12,
   .SD .x3 .x6 0x438#12, .ADDI .x25 .x25 0x20#12, .LD .x6 .x25 0x0#12,
   .SD .x3 .x6 0x440#12, .LD .x6 .x25 0x8#12, .SD .x3 .x6 0x448#12,
   .LD .x6 .x25 0x10#12, .SD .x3 .x6 0x450#12, .LD .x6 .x25 0x18#12,
   .SD .x3 .x6 0x458#12, .ADDI .x25 .x25 0x20#12, .LD .x6 .x3 0x420#12,
   .SD .x21 .x6 0x0#12, .LD .x6 .x3 0x428#12, .SD .x21 .x6 0x8#12,
   .LD .x6 .x3 0x430#12, .SD .x21 .x6 0x10#12, .LD .x6 .x3 0x438#12,
   .SD .x21 .x6 0x18#12, .LD .x6 .x3 0x440#12, .SD .x21 .x6 0x20#12,
   .LD .x6 .x3 0x448#12, .SD .x21 .x6 0x28#12, .LD .x6 .x3 0x450#12,
   .SD .x21 .x6 0x30#12, .LD .x6 .x3 0x458#12, .SD .x21 .x6 0x38#12,
   .ADDI .x5 .x0 0x0#12, .ADDI .x10 .x21 0x0#12, .ADDI .x11 .x0 0x40#12,
   .ADDI .x12 .x21 0x0#12, .ADDI .x13 .x0 0x0#12, .ECALL,
   .LD .x20 .x3 0x338#12, .ADDI .x29 .x0 0x5#12, .JAL .x1 0xb48#21,
   .LD .x6 .x21 0x0#12, .LD .x7 .x3 0x0#12, .BNE .x6 .x7 0x51c#13,
   .LD .x6 .x21 0x8#12, .LD .x7 .x3 0x8#12, .BNE .x6 .x7 0x510#13,
   .LD .x6 .x21 0x10#12, .LD .x7 .x3 0x10#12, .BNE .x6 .x7 0x504#13,
   .LD .x6 .x21 0x18#12, .LD .x7 .x3 0x18#12, .BNE .x6 .x7 0x4f8#13,
   .ADDI .x10 .x3 0x420#12, .ADDI .x11 .x3 0x440#12, .ADDI .x12 .x3 0x40#12,
   .ADDI .x13 .x3 0x400#12, .LD .x20 .x3 0x338#12, .SLLI .x20 .x20 0x3#6,
   .JAL .x1 0x884#21, .LD .x6 .x3 0x338#12, .ANDI .x6 .x6 0x10#12,
   .BEQ .x6 .x0 0x48#13, .LD .x6 .x25 0x0#12, .SD .x3 .x6 0x420#12,
   .LD .x6 .x25 0x8#12, .SD .x3 .x6 0x428#12, .LD .x6 .x25 0x10#12,
   .SD .x3 .x6 0x430#12, .LD .x6 .x25 0x18#12, .SD .x3 .x6 0x438#12,
   .LD .x6 .x3 0x400#12, .SD .x3 .x6 0x440#12, .LD .x6 .x3 0x408#12,
   .SD .x3 .x6 0x448#12, .LD .x6 .x3 0x410#12, .SD .x3 .x6 0x450#12,
   .LD .x6 .x3 0x418#12, .SD .x3 .x6 0x458#12, .JAL .x0 0x44#21]

def chunkM1Query1 : List Instr :=
  [.LD .x6 .x3 0x400#12, .SD .x3 .x6 0x420#12, .LD .x6 .x3 0x408#12,
   .SD .x3 .x6 0x428#12, .LD .x6 .x3 0x410#12, .SD .x3 .x6 0x430#12,
   .LD .x6 .x3 0x418#12, .SD .x3 .x6 0x438#12, .LD .x6 .x25 0x0#12,
   .SD .x3 .x6 0x440#12, .LD .x6 .x25 0x8#12, .SD .x3 .x6 0x448#12,
   .LD .x6 .x25 0x10#12, .SD .x3 .x6 0x450#12, .LD .x6 .x25 0x18#12,
   .SD .x3 .x6 0x458#12, .ADDI .x25 .x25 0x20#12, .LD .x6 .x3 0x420#12,
   .SD .x21 .x6 0x0#12, .LD .x6 .x3 0x428#12, .SD .x21 .x6 0x8#12,
   .LD .x6 .x3 0x430#12, .SD .x21 .x6 0x10#12, .LD .x6 .x3 0x438#12,
   .SD .x21 .x6 0x18#12, .LD .x6 .x3 0x440#12, .SD .x21 .x6 0x20#12,
   .LD .x6 .x3 0x448#12, .SD .x21 .x6 0x28#12, .LD .x6 .x3 0x450#12,
   .SD .x21 .x6 0x30#12, .LD .x6 .x3 0x458#12, .SD .x21 .x6 0x38#12,
   .ADDI .x5 .x0 0x0#12, .ADDI .x10 .x21 0x0#12, .ADDI .x11 .x0 0x40#12,
   .ADDI .x12 .x21 0x0#12, .ADDI .x13 .x0 0x0#12, .ECALL,
   .LD .x20 .x3 0x338#12, .ANDI .x20 .x20 0xf#12, .ADDI .x29 .x0 0x4#12,
   .JAL .x1 0xa00#21, .LD .x6 .x21 0x0#12, .LD .x7 .x3 0x100#12,
   .BNE .x6 .x7 0x3d4#13, .LD .x6 .x21 0x8#12, .LD .x7 .x3 0x108#12,
   .BNE .x6 .x7 0x3c8#13, .LD .x6 .x21 0x10#12, .LD .x7 .x3 0x110#12,
   .BNE .x6 .x7 0x3bc#13, .LD .x6 .x21 0x18#12, .LD .x7 .x3 0x118#12,
   .BNE .x6 .x7 0x3b0#13, .ADDI .x10 .x3 0x420#12, .ADDI .x11 .x3 0x440#12,
   .ADDI .x12 .x3 0x60#12, .ADDI .x13 .x3 0x400#12, .LD .x20 .x3 0x338#12,
   .ANDI .x20 .x20 0xf#12, .SLLI .x20 .x20 0x3#6, .ADDI .x20 .x20 0x100#12,
   .JAL .x1 0x734#21, .LD .x6 .x3 0x338#12, .ANDI .x6 .x6 0x8#12,
   .BEQ .x6 .x0 0x48#13, .LD .x6 .x25 0x0#12, .SD .x3 .x6 0x420#12,
   .LD .x6 .x25 0x8#12, .SD .x3 .x6 0x428#12, .LD .x6 .x25 0x10#12,
   .SD .x3 .x6 0x430#12, .LD .x6 .x25 0x18#12, .SD .x3 .x6 0x438#12,
   .LD .x6 .x3 0x400#12, .SD .x3 .x6 0x440#12, .LD .x6 .x3 0x408#12,
   .SD .x3 .x6 0x448#12, .LD .x6 .x3 0x410#12, .SD .x3 .x6 0x450#12,
   .LD .x6 .x3 0x418#12, .SD .x3 .x6 0x458#12, .JAL .x0 0x44#21]

def chunkM1Query2 : List Instr :=
  [.LD .x6 .x3 0x400#12, .SD .x3 .x6 0x420#12, .LD .x6 .x3 0x408#12,
   .SD .x3 .x6 0x428#12, .LD .x6 .x3 0x410#12, .SD .x3 .x6 0x430#12,
   .LD .x6 .x3 0x418#12, .SD .x3 .x6 0x438#12, .LD .x6 .x25 0x0#12,
   .SD .x3 .x6 0x440#12, .LD .x6 .x25 0x8#12, .SD .x3 .x6 0x448#12,
   .LD .x6 .x25 0x10#12, .SD .x3 .x6 0x450#12, .LD .x6 .x25 0x18#12,
   .SD .x3 .x6 0x458#12, .ADDI .x25 .x25 0x20#12, .LD .x6 .x3 0x420#12,
   .SD .x21 .x6 0x0#12, .LD .x6 .x3 0x428#12, .SD .x21 .x6 0x8#12,
   .LD .x6 .x3 0x430#12, .SD .x21 .x6 0x10#12, .LD .x6 .x3 0x438#12,
   .SD .x21 .x6 0x18#12, .LD .x6 .x3 0x440#12, .SD .x21 .x6 0x20#12,
   .LD .x6 .x3 0x448#12, .SD .x21 .x6 0x28#12, .LD .x6 .x3 0x450#12,
   .SD .x21 .x6 0x30#12, .LD .x6 .x3 0x458#12, .SD .x21 .x6 0x38#12,
   .ADDI .x5 .x0 0x0#12, .ADDI .x10 .x21 0x0#12, .ADDI .x11 .x0 0x40#12,
   .ADDI .x12 .x21 0x0#12, .ADDI .x13 .x0 0x0#12, .ECALL,
   .LD .x20 .x3 0x338#12, .ANDI .x20 .x20 0x7#12, .ADDI .x29 .x0 0x3#12,
   .JAL .x1 0x8b0#21, .LD .x6 .x21 0x0#12, .LD .x7 .x3 0x120#12,
   .BNE .x6 .x7 0x284#13, .LD .x6 .x21 0x8#12, .LD .x7 .x3 0x128#12,
   .BNE .x6 .x7 0x278#13, .LD .x6 .x21 0x10#12, .LD .x7 .x3 0x130#12,
   .BNE .x6 .x7 0x26c#13, .LD .x6 .x21 0x18#12, .LD .x7 .x3 0x138#12,
   .BNE .x6 .x7 0x260#13, .ADDI .x10 .x3 0x420#12, .ADDI .x11 .x3 0x440#12,
   .ADDI .x12 .x3 0x80#12, .ADDI .x13 .x3 0x400#12, .LD .x20 .x3 0x338#12,
   .ANDI .x20 .x20 0x7#12, .SLLI .x20 .x20 0x3#6, .ADDI .x20 .x20 0x180#12,
   .JAL .x1 0x5e4#21, .LD .x6 .x3 0x338#12, .ANDI .x6 .x6 0x4#12,
   .BEQ .x6 .x0 0x48#13, .LD .x6 .x25 0x0#12, .SD .x3 .x6 0x420#12,
   .LD .x6 .x25 0x8#12, .SD .x3 .x6 0x428#12, .LD .x6 .x25 0x10#12,
   .SD .x3 .x6 0x430#12, .LD .x6 .x25 0x18#12, .SD .x3 .x6 0x438#12,
   .LD .x6 .x3 0x400#12, .SD .x3 .x6 0x440#12, .LD .x6 .x3 0x408#12,
   .SD .x3 .x6 0x448#12, .LD .x6 .x3 0x410#12, .SD .x3 .x6 0x450#12,
   .LD .x6 .x3 0x418#12, .SD .x3 .x6 0x458#12, .JAL .x0 0x44#21]

def chunkM1Query3 : List Instr :=
  [.LD .x6 .x3 0x400#12, .SD .x3 .x6 0x420#12, .LD .x6 .x3 0x408#12,
   .SD .x3 .x6 0x428#12, .LD .x6 .x3 0x410#12, .SD .x3 .x6 0x430#12,
   .LD .x6 .x3 0x418#12, .SD .x3 .x6 0x438#12, .LD .x6 .x25 0x0#12,
   .SD .x3 .x6 0x440#12, .LD .x6 .x25 0x8#12, .SD .x3 .x6 0x448#12,
   .LD .x6 .x25 0x10#12, .SD .x3 .x6 0x450#12, .LD .x6 .x25 0x18#12,
   .SD .x3 .x6 0x458#12, .ADDI .x25 .x25 0x20#12, .LD .x6 .x3 0x420#12,
   .SD .x21 .x6 0x0#12, .LD .x6 .x3 0x428#12, .SD .x21 .x6 0x8#12,
   .LD .x6 .x3 0x430#12, .SD .x21 .x6 0x10#12, .LD .x6 .x3 0x438#12,
   .SD .x21 .x6 0x18#12, .LD .x6 .x3 0x440#12, .SD .x21 .x6 0x20#12,
   .LD .x6 .x3 0x448#12, .SD .x21 .x6 0x28#12, .LD .x6 .x3 0x450#12,
   .SD .x21 .x6 0x30#12, .LD .x6 .x3 0x458#12, .SD .x21 .x6 0x38#12,
   .ADDI .x5 .x0 0x0#12, .ADDI .x10 .x21 0x0#12, .ADDI .x11 .x0 0x40#12,
   .ADDI .x12 .x21 0x0#12, .ADDI .x13 .x0 0x0#12, .ECALL,
   .LD .x20 .x3 0x338#12, .ANDI .x20 .x20 0x3#12, .ADDI .x29 .x0 0x2#12,
   .JAL .x1 0x760#21, .LD .x6 .x21 0x0#12, .LD .x7 .x3 0x140#12,
   .BNE .x6 .x7 0x134#13, .LD .x6 .x21 0x8#12, .LD .x7 .x3 0x148#12,
   .BNE .x6 .x7 0x128#13, .LD .x6 .x21 0x10#12, .LD .x7 .x3 0x150#12,
   .BNE .x6 .x7 0x11c#13, .LD .x6 .x21 0x18#12, .LD .x7 .x3 0x158#12,
   .BNE .x6 .x7 0x110#13, .ADDI .x10 .x3 0x420#12, .ADDI .x11 .x3 0x440#12,
   .ADDI .x12 .x3 0xa0#12, .ADDI .x13 .x3 0x400#12, .LD .x20 .x3 0x338#12,
   .ANDI .x20 .x20 0x3#12, .SLLI .x20 .x20 0x3#6, .ADDI .x20 .x20 0x1c0#12,
   .JAL .x1 0x494#21, .LD .x6 .x3 0x400#12, .LD .x7 .x3 0x160#12,
   .BNE .x6 .x7 0xe0#13, .LD .x6 .x3 0x408#12, .LD .x7 .x3 0x168#12,
   .BNE .x6 .x7 0xd4#13, .LD .x6 .x3 0x410#12, .LD .x7 .x3 0x170#12,
   .BNE .x6 .x7 0xc8#13, .LD .x6 .x3 0x418#12, .LD .x7 .x3 0x178#12,
   .BNE .x6 .x7 0xbc#13, .LD .x6 .x3 0x330#12, .ADDI .x6 .x6 0x1#12,
   .SD .x3 .x6 0x330#12, .ADDI .x7 .x0 0x32#12, .BNE .x6 .x7 0x1abc#13,
   .LD .x6 .x3 0x328#12, .ADDI .x6 .x6 0x1#12, .SD .x3 .x6 0x328#12,
   .ADDI .x7 .x0 0x7#12, .BNE .x6 .x7 0x1aa4#13]

def chunkBottom : List Instr :=
  [.LD .x20 .x24 0x0#12, .LD .x6 .x25 0x0#12, .SD .x21 .x6 0x0#12,
   .LD .x6 .x25 0x8#12, .SD .x21 .x6 0x8#12, .LD .x6 .x25 0x10#12,
   .SD .x21 .x6 0x10#12, .LD .x6 .x25 0x18#12, .SD .x21 .x6 0x18#12,
   .ADDI .x25 .x25 0x20#12, .JAL .x1 0x7c#21, .ADDI .x29 .x0 0x0#12,
   .SLLI .x29 .x29 0xb#6, .ADDI .x29 .x29 0x14#12, .BEQ .x29 .x0 0x8#13,
   .JAL .x1 0x674#21, .SLLI .x6 .x20 0x5#6, .ADDI .x22 .x6 0x200#12,
   .LD .x6 .x21 0x0#12, .LD .x7 .x22 0x0#12, .BNE .x6 .x7 0x40#13,
   .LD .x6 .x21 0x8#12, .LD .x7 .x22 0x8#12, .BNE .x6 .x7 0x34#13,
   .LD .x6 .x21 0x10#12, .LD .x7 .x22 0x10#12, .BNE .x6 .x7 0x28#13,
   .LD .x6 .x21 0x18#12, .LD .x7 .x22 0x18#12, .BNE .x6 .x7 0x1c#13,
   .ADDI .x24 .x24 0x8#12, .ADDI .x27 .x27 0xfff#12, .BNE .x27 .x0 0x1f80#13,
   .ADDI .x5 .x0 0x1#12, .ADDI .x10 .x0 0x0#12, .ECALL,
   .ADDI .x5 .x0 0x1#12, .ADDI .x10 .x0 0x1#12, .ECALL,
   .BEQ .x17 .x0 0x1fe8#13, .JAL .x0 0x1ffff0#21]

private theorem checkMainInstrs_eq_chunks :
    chunkEntryMode0 ++ (chunkM1MaskLen ++ (chunkM1Caps ++ (chunkM1Rdx ++ (chunkM1RoundA ++ (chunkM1RoundB ++ (chunkM1Seeds ++ (chunkM1Query0 ++ (chunkM1Query1 ++ (chunkM1Query2 ++ (chunkM1Query3 ++ chunkBottom)))))))))) = checkMainInstrs := by decide

private theorem chunk_slices_all :
    HasSlice (submission.image .check) 0 chunkEntryMode0 ∧
    HasSlice (submission.image .check) 68 chunkM1MaskLen ∧
    HasSlice (submission.image .check) 152 chunkM1Caps ∧
    HasSlice (submission.image .check) 218 chunkM1Rdx ∧
    HasSlice (submission.image .check) 263 chunkM1RoundA ∧
    HasSlice (submission.image .check) 376 chunkM1RoundB ∧
    HasSlice (submission.image .check) 489 chunkM1Seeds ∧
    HasSlice (submission.image .check) 527 chunkM1Query0 ∧
    HasSlice (submission.image .check) 617 chunkM1Query1 ∧
    HasSlice (submission.image .check) 701 chunkM1Query2 ∧
    HasSlice (submission.image .check) 785 chunkM1Query3 ∧
    HasSlice (submission.image .check) 871 chunkBottom := by
  have h0 : HasSlice (submission.image .check) 0 (chunkEntryMode0 ++ (chunkM1MaskLen ++ (chunkM1Caps ++ (chunkM1Rdx ++ (chunkM1RoundA ++ (chunkM1RoundB ++ (chunkM1Seeds ++ (chunkM1Query0 ++ (chunkM1Query1 ++ (chunkM1Query2 ++ (chunkM1Query3 ++ chunkBottom))))))))))) := by
    rw [checkMainInstrs_eq_chunks]; exact check_hasMainSlice
  have ⟨h_chunkEntryMode0, h1⟩ := hasSlice_split chunkEntryMode0 _ h0
  rw [show 0 + chunkEntryMode0.length = 68 from rfl] at h1
  have ⟨h_chunkM1MaskLen, h2⟩ := hasSlice_split chunkM1MaskLen _ h1
  rw [show 68 + chunkM1MaskLen.length = 152 from rfl] at h2
  have ⟨h_chunkM1Caps, h3⟩ := hasSlice_split chunkM1Caps _ h2
  rw [show 152 + chunkM1Caps.length = 218 from rfl] at h3
  have ⟨h_chunkM1Rdx, h4⟩ := hasSlice_split chunkM1Rdx _ h3
  rw [show 218 + chunkM1Rdx.length = 263 from rfl] at h4
  have ⟨h_chunkM1RoundA, h5⟩ := hasSlice_split chunkM1RoundA _ h4
  rw [show 263 + chunkM1RoundA.length = 376 from rfl] at h5
  have ⟨h_chunkM1RoundB, h6⟩ := hasSlice_split chunkM1RoundB _ h5
  rw [show 376 + chunkM1RoundB.length = 489 from rfl] at h6
  have ⟨h_chunkM1Seeds, h7⟩ := hasSlice_split chunkM1Seeds _ h6
  rw [show 489 + chunkM1Seeds.length = 527 from rfl] at h7
  have ⟨h_chunkM1Query0, h8⟩ := hasSlice_split chunkM1Query0 _ h7
  rw [show 527 + chunkM1Query0.length = 617 from rfl] at h8
  have ⟨h_chunkM1Query1, h9⟩ := hasSlice_split chunkM1Query1 _ h8
  rw [show 617 + chunkM1Query1.length = 701 from rfl] at h9
  have ⟨h_chunkM1Query2, h10⟩ := hasSlice_split chunkM1Query2 _ h9
  rw [show 701 + chunkM1Query2.length = 785 from rfl] at h10
  have ⟨h_chunkM1Query3, h_chunkBottom⟩ := hasSlice_split chunkM1Query3 chunkBottom h10
  rw [show 785 + chunkM1Query3.length = 871 from rfl] at h_chunkBottom
  exact ⟨h_chunkEntryMode0, h_chunkM1MaskLen, h_chunkM1Caps, h_chunkM1Rdx, h_chunkM1RoundA, h_chunkM1RoundB, h_chunkM1Seeds, h_chunkM1Query0, h_chunkM1Query1, h_chunkM1Query2, h_chunkM1Query3, h_chunkBottom⟩

theorem hasSlice_chunkEntryMode0 : HasSlice (submission.image .check) 0 chunkEntryMode0 :=
  chunk_slices_all.1
theorem hasSlice_chunkM1MaskLen : HasSlice (submission.image .check) 68 chunkM1MaskLen :=
  chunk_slices_all.2.1
theorem hasSlice_chunkM1Caps : HasSlice (submission.image .check) 152 chunkM1Caps :=
  chunk_slices_all.2.2.1
theorem hasSlice_chunkM1Rdx : HasSlice (submission.image .check) 218 chunkM1Rdx :=
  chunk_slices_all.2.2.2.1
theorem hasSlice_chunkM1RoundA : HasSlice (submission.image .check) 263 chunkM1RoundA :=
  chunk_slices_all.2.2.2.2.1
theorem hasSlice_chunkM1RoundB : HasSlice (submission.image .check) 376 chunkM1RoundB :=
  chunk_slices_all.2.2.2.2.2.1
theorem hasSlice_chunkM1Seeds : HasSlice (submission.image .check) 489 chunkM1Seeds :=
  chunk_slices_all.2.2.2.2.2.2.1
theorem hasSlice_chunkM1Query0 : HasSlice (submission.image .check) 527 chunkM1Query0 :=
  chunk_slices_all.2.2.2.2.2.2.2.1
theorem hasSlice_chunkM1Query1 : HasSlice (submission.image .check) 617 chunkM1Query1 :=
  chunk_slices_all.2.2.2.2.2.2.2.2.1
theorem hasSlice_chunkM1Query2 : HasSlice (submission.image .check) 701 chunkM1Query2 :=
  chunk_slices_all.2.2.2.2.2.2.2.2.2.1
theorem hasSlice_chunkM1Query3 : HasSlice (submission.image .check) 785 chunkM1Query3 :=
  chunk_slices_all.2.2.2.2.2.2.2.2.2.2.1
theorem hasSlice_chunkBottom : HasSlice (submission.image .check) 871 chunkBottom :=
  chunk_slices_all.2.2.2.2.2.2.2.2.2.2.2

theorem check_slice_of_chunk {base : Nat} {chunk sub : List Instr}
    (hchunk : HasSlice (submission.image .check) base chunk)
    (off : Nat) (hle : off + sub.length ≤ chunk.length)
    (heq : (chunk.drop off).take sub.length = sub) :
    HasSlice (submission.image .check) (base + off) sub :=
  hasSlice_extract hchunk off hle heq

theorem check_fetch_of_chunk {base : Nat} {chunk : List Instr}
    (hchunk : HasSlice (submission.image .check) base chunk)
    (off : Nat) (i : Instr) (s : MachineState)
    (hlt : off < chunk.length)
    (heq : chunk[off]'hlt = i)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + off))) :
    fetch (submission.image .check) s = some (.base i) := by
  have hf := fetch_of_hasSlice hchunk s off hlt hpc
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, heq] at hf
  exact hf

end CommitGolfCandidate.CheckChunks
