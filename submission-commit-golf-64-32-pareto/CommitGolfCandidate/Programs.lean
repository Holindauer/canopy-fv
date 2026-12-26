import CommitGolf.Programs

/-! Canopy sumcheck-based VCR + BaseFold vector commitment scheme, implemented as
RV64IM machine images (`commit`, `opening`, `check`) for `commit-golf-64-32-pareto`.

Architecture (Construction 6.1 + Appendix D `BatchPrx` + 5-level Cantor/LCH BaseFold
compiled via Fiat-Shamir in the random oracle model):
1. Salted bottom Merkle forest of depth 20 (`2^24` leaves partitioned into `k = 16`
   subtrees), producing 16 cap roots `y_0..y_15 = heap[16..31]`.
2. Level-0 Cantor/LCH additive RS encoding `c_0 = bfEncode 0 y : GF(2^256)^64` using
   the 60 17-bit BaseFold twiddles stored read-only in `Image.data` (at `x2 = dataBase`),
   committed via a 32-leaf coset-pair Merkle tree (`MT_top`, 63 compression calls).
3. Dual-regime openings by `|Q|`:
   - `|Q| = 0`: empty proof (`0` bytes, `0` oracle calls).
   - `1 <= |Q| < 128` (Mode 0, Exact-Cap): 16 cap roots (`512` B) + `|Q|` bottom records
     (`672` B each: 32-byte salt + 20 siblings). `0` opening calls, `63 + 28*|Q|` check calls.
   - `|Q| >= 128` (Mode 1, Canopy Sumcheck-VCR + BaseFold, including `BATCH = 128`):
     `t <= 16` touched cap roots (`32*t` B) + 12 transcript digests (`384` B: 4 interleaved
     sumcheck rounds `(c_{j,0}, c_{j,2})`, 3 BaseFold folded roots `rt_1, rt_2, rt_3`, and
     final folded evaluation `zeta'`) + 350 BaseFold query openings (`350 * 608 = 212,800` B)
     + `|Q|` bottom records (`672*|Q|` B). At `BATCH = 128`, proof size is `<= 299,712` B,
     opening calls `<= 152`, and check calls `<= 9,920 <= 12,800`. -/

namespace CommitGolfCandidate
open CommitGolf

inductive Asm where
  | word (value : BitVec 32)
  | label (name : String)
  | branch (condition left right : Nat) (target : String)
  | jump (link : Nat) (target : String)

def insn (value : Nat) : Asm := .word (BitVec.ofNat 32 value)
def imm (value : Int) (bits : Nat) : Nat := (value % (2 ^ bits : Nat)).toNat

def addi (rd rs : Nat) (value : Int) : Asm :=
  insn (imm value 12 * 2^20 + rs * 2^15 + rd * 2^7 + 0x13)
def xori (rd rs : Nat) (value : Int) : Asm :=
  insn (imm value 12 * 2^20 + rs * 2^15 + 4 * 2^12 + rd * 2^7 + 0x13)
def andi (rd rs : Nat) (value : Int) : Asm :=
  insn (imm value 12 * 2^20 + rs * 2^15 + 7 * 2^12 + rd * 2^7 + 0x13)
def shift (rd rs amount : Nat) (right : Bool := false) : Asm :=
  insn (amount * 2^20 + rs * 2^15 + (if right then 5 else 1) * 2^12 + rd * 2^7 + 0x13)
def srai (rd rs amount : Nat) : Asm :=
  insn (0x20 * 2^25 + amount * 2^20 + rs * 2^15 + 5 * 2^12 + rd * 2^7 + 0x13)
def regop (rd left right : Nat) (f3 : Nat := 0) (f7 : Nat := 0) : Asm :=
  insn (f7 * 2^25 + right * 2^20 + left * 2^15 + f3 * 2^12 + rd * 2^7 + 0x33)
def ld (rd base offset : Nat) : Asm :=
  insn (offset * 2^20 + base * 2^15 + 3 * 2^12 + rd * 2^7 + 3)
def sd (rs base offset : Nat) : Asm :=
  insn ((offset / 32) * 2^25 + rs * 2^20 + base * 2^15 + 3 * 2^12 +
    (offset % 32) * 2^7 + 0x23)
def mv (rd rs : Nat) : Asm := addi rd rs 0

def li (rd value : Nat) : List Asm :=
  [addi rd 0 0] ++ ((Nat.digits 2048 value).reverse.flatMap fun digit =>
    [shift rd rd 11, addi rd rd digit])

/-- Copy one 32-byte digest using x6 as scratch. Source and destination may coincide. -/
def copyDigest (source destination : Nat) (sourceOffset : Nat := 0)
    (destinationOffset : Nat := 0) : List Asm :=
  (List.range 4).flatMap fun j =>
    [ld 6 source (sourceOffset + 8*j), sd 6 destination (destinationOffset + 8*j)]

/-- XOR two 32-byte digests `out := a ^ b` using x6, x7 as scratch. Aliases allowed. -/
def xorDigest (a b out : Nat) (aOff : Nat := 0) (bOff : Nat := 0) (outOff : Nat := 0) : List Asm :=
  (List.range 4).flatMap fun j =>
    [ld 6 a (aOff + 8*j), ld 7 b (bOff + 8*j), regop 6 6 7 4 0, sd 6 out (outOff + 8*j)]

def halt (success : Bool) : List Asm :=
  [addi 5 0 1, addi 10 0 (if success then 0 else 1), insn 0x73]

def labelPositions (code : List Asm) : List (String × Nat) :=
  (code.foldl (fun (state : Nat × List (String × Nat)) instruction =>
    match instruction with
    | .label name => (state.1, (name, state.1) :: state.2)
    | _ => (state.1 + 1, state.2)) (0, [])).2

def branchWord (condition left right : Nat) (offset : Int) : BitVec 32 :=
  let n := imm offset 13
  BitVec.ofNat 32 ((n / 4096 % 2) * 2^31 + (n / 32 % 64) * 2^25 +
    right * 2^20 + left * 2^15 + condition * 2^12 + (n / 2 % 16) * 2^8 +
    (n / 2048 % 2) * 2^7 + 0x63)

def jumpWord (link : Nat) (offset : Int) : BitVec 32 :=
  let n := imm offset 21
  BitVec.ofNat 32 ((n / 2^20 % 2) * 2^31 + (n / 2 % 1024) * 2^21 +
    (n / 2048 % 2) * 2^20 + (n / 4096 % 256) * 2^12 + link * 2^7 + 0x6f)

def assemble (code : List Asm) : List (BitVec 32) :=
  let labels := labelPositions code
  let words := code.filter fun instruction => match instruction with
    | .label _ => false | _ => true
  words.zipIdx |>.map fun (instruction, pc) =>
    let target := fun name => labels.find? (fun pair => pair.1 == name)
    match instruction with
    | .word value => value
    | .branch condition left right name =>
      match target name with
      | some (_, address) => branchWord condition left right (4 * ((address : Int) - pc))
      | none => 0x00100073
    | .jump link name =>
      match target name with
      | some (_, address) => jumpWord link (4 * ((address : Int) - pc))
      | none => 0x00100073
    | .label _ => 0x00100073

/-! ## Protocol & Scratch Memory Constants -/

def canopyBottomDepth : Nat := 20
def canopyNumCaps : Nat := 16
def canopyModeThreshold : Nat := 128
def canopyMode0HeaderBytes : Nat := 512
def canopyMode1TranscriptBytes : Nat := 384
def canopyQueryBytes : Nat := 608
def canopyNumQueries : Nat := 350
def canopyMode1FixedBytes : Nat := canopyMode1TranscriptBytes + canopyNumQueries * canopyQueryBytes -- 213184
def canopyMode1MaxHeaderBytes : Nat := canopyMode0HeaderBytes + canopyMode1FixedBytes -- 213696

/-- Heap slots 16..2*n-1 hold the bottom Merkle forest; slots 0..15 are unused. -/
def trapdoorBytes (depth : Nat) : Nat := 96 * 2^depth
def openingBytes (depth : Nat) : Nat := 32 * (depth + 1)

def canopyMode0ProofBytes (positions : Nat) : Nat :=
  canopyMode0HeaderBytes + openingBytes canopyBottomDepth * positions

def canopyMode1ProofBytes (touchedCount positions : Nat) : Nat :=
  32 * touchedCount + canopyMode1FixedBytes + openingBytes canopyBottomDepth * positions

/-- Worst-case scored proof size at `positions = BATCH = 128` (`t <= 16`). -/
def canopyBatchProofBytes : Nat :=
  canopyMode1ProofBytes canopyNumCaps BATCH -- 299712

/-- Scratch memory map in `[0, 65536)` (all 32-byte aligned, below `layout.message = 65536`). -/
def scratchCompress : Nat := 256    -- 0x0100 (64 B)
def scratchY0 : Nat := 512          -- 0x0200 (512 B: y[0..15])
def scratchW0 : Nat := 1024         -- 0x0400 (512 B: W[0..15])
def scratchC0 : Nat := 2048         -- 0x0800 (2048 B: c0[0..63])
def scratchMT0 : Nat := 4096        -- 0x1000 (2048 B: MT_top slots 1..63, root at +32)
def scratchC1 : Nat := 6144         -- 0x1800 (1024 B: c1[0..31])
def scratchMT1 : Nat := 7168        -- 0x1C00 (1024 B: MT_1 slots 1..31, root at +32)
def scratchC2 : Nat := 8192         -- 0x2000 (512 B: c2[0..15])
def scratchMT2 : Nat := 8704        -- 0x2200 (512 B: MT_2 slots 1..15, root at +32)
def scratchC3 : Nat := 9216         -- 0x2400 (256 B: c3[0..7])
def scratchMT3 : Nat := 9472        -- 0x2500 (256 B: MT_3 slots 1..7, root at +32)
def scratchState : Nat := 10240     -- 0x2800 (held in x3; all offsets below <= 1152 < 2048)

/-- Offsets relative to `x3 = scratchState` (`10240`). -/
def offRT : Nat := 0
def offGamma : Nat := 32
def offR1 : Nat := 64
def offR2 : Nat := 96
def offR3 : Nat := 128
def offR4 : Nat := 160
def offTR : Nat := 192
def offClaim : Nat := 224
def offRT1 : Nat := 256
def offRT2 : Nat := 288
def offRT3 : Nat := 320
def offZeta : Nat := 352
def offTmpA : Nat := 384
def offTmpB : Nat := 416
def offTmpC : Nat := 448
def offTmpD : Nat := 480
def offSeeds : Nat := 512           -- 7 * 32 = 224 B
def offSavedRA : Nat := 768         -- non-leaf subroutine saved x1
def offSavedMask : Nat := 776       -- 16-bit touchedMask
def offSavedT : Nat := 784          -- t = popcount(touchedMask)
def offSavedProofBase : Nat := 792
def offSavedRound : Nat := 800
def offSavedSeedM : Nat := 808
def offSavedSlice : Nat := 816
def offSavedQ : Nat := 824
def offSavedCodeCur : Nat := 832
def offSavedCodeNext : Nat := 840
def offSavedMTNext : Nat := 848
def offSavedHalfMsg : Nat := 856
def offSavedHalfCode : Nat := 864
def offSavedRA2 : Nat := 872
def offSavedL : Nat := 880
def offSavedR : Nat := 888
def offQVal : Nat := 1024           -- 32 B: current query folded value v_j
def offQPairL : Nat := 1056         -- 32 B: query pair L_j
def offQPairR : Nat := 1088         -- 32 B: query pair R_j
def offTmpE : Nat := 1120           -- 32 B: extra temp digest for bfFoldPair / scEval

/-! ## Read-Only BaseFold Twiddle Table (`Image.data`, 480 bytes at `x2 = dataBase`) -/

private def twiddleXorSpan : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, idx => (if idx % 2 = 1 then b else 0) ^^^ twiddleXorSpan bs (idx / 2)

private def twiddleBasis : Nat → List Nat
  | 0 => [0x20, 0x10, 0x8, 0x4, 0x2]
  | 1 => [0x1f0, 0x78, 0x1c, 0x6]
  | 2 => [0x17b8, 0x17c, 0x16]
  | _ => [0x1177c, 0x116]

/-- 60 BaseFold twiddles ordered as level 0 (`32`), level 1 (`16`), level 2 (`8`), level 3 (`4`).
For `half ∈ {32, 16, 8, 4}` (level `j = 0, 1, 2, 3`), level `j`'s byte offset from `x2` is
`512 - 16 * half`, so entry `x` sits at `x2 + (512 - 16 * half) + 8 * x`. -/
def twiddleTable : List Nat :=
  (List.range 32).map (twiddleXorSpan (twiddleBasis 0)) ++
  (List.range 16).map (twiddleXorSpan (twiddleBasis 1)) ++
  (List.range 8).map (twiddleXorSpan (twiddleBasis 2)) ++
  (List.range 4).map (twiddleXorSpan (twiddleBasis 3))

/-- Little-endian 64-bit serialization of `twiddleTable` (`60 * 8 = 480` bytes, 16-byte aligned). -/
def twiddleData : List Byte :=
  twiddleTable.flatMap fun w =>
    (List.range 8).map fun j => BitVec.ofNat 8 (w / 2 ^ (8 * j))

/-! ## Shared Self-Contained RV64IM Subroutines -/

/-- `x21` points to a 64-byte scratch input; compression overwrites its first half. -/
def compressScratch : List Asm :=
  [addi 5 0 0, mv 10 21, addi 11 0 64, mv 12 21, addi 13 0 0, insn 0x73]

/-- Leaf hashing subroutine (`x21 = 256` holds salt; consumes 256 bytes from `x8`). -/
def leafSubroutine : List Asm :=
  [.label "leaf", addi 28 0 8, .label "leaf-block"] ++
  copyDigest 8 21 0 32 ++ compressScratch ++
  [addi 8 8 32, addi 28 28 (-1), .branch 1 28 0 "leaf-block", insn 0x00008067]

/-- Full 256-bit `GF(2^256)` multiplication subroutine (`x^256 + x^10 + x^5 + x^2 + 1`).
Inputs: `x10 = &a`, `x11 = &b`, `x12 = &out` (`out` may alias `a` or `b`).
Clobbers: `x5, x6, x7, x13, x14, x15, x16, x17, x22, x28, x29, x30, x31`.
Preserves: `x1, x2, x3, x8, x9, x10, x11, x12, x18, x19, x20, x21, x23, x24, x25, x26, x27`
and all memory outside `[x12, x12 + 32)`. Exact constant cost: 6,174 cycles. -/
def gfMulSub : List Asm :=
  [.label "gf-mul",
   ld 14 10 0, ld 15 10 8, ld 16 10 16, ld 17 10 24,
   addi 29 0 0, addi 30 0 0, addi 31 0 0, addi 5 0 0,
   addi 13 0 24,
   .label "gf-mul-limb",
   regop 6 11 13, ld 22 6 0,
   addi 28 0 64,
   .label "gf-mul-bit",
   srai 6 5 63,
   shift 5 5 1,   shift 7 31 63 true, regop 5 5 7 6 0,
   shift 31 31 1, shift 7 30 63 true, regop 31 31 7 6 0,
   shift 30 30 1, shift 7 29 63 true, regop 30 30 7 6 0,
   shift 29 29 1, andi 6 6 0x425,     regop 29 29 6 4 0,
   srai 6 22 63,  shift 22 22 1,
   regop 7 14 6 7 0, regop 29 29 7 4 0,
   regop 7 15 6 7 0, regop 30 30 7 4 0,
   regop 7 16 6 7 0, regop 31 31 7 4 0,
   regop 7 17 6 7 0, regop 5 5 7 4 0,
   addi 28 28 (-1), .branch 1 28 0 "gf-mul-bit",
   addi 13 13 (-8), .branch 5 13 0 "gf-mul-limb",
   sd 29 12 0, sd 30 12 8, sd 31 12 16, sd 5 12 24,
   insn 0x00008067]

/-- Coset-pair Merkle tree builder (`MT_j` for `m ∈ {32, 16, 8, 4}`).
Inputs: `x14 = codePtr` (`2*m` digests), `x15 = heapPtr` (`2*m` slots), `x16 = m`.
Requires `x21 = scratchCompress`. Writes `heap[m..2m-1]` then `heap[m-1..1]` (`2m - 1`
compression calls; root at `heapPtr + 32`).
Clobbers: `x5, x6, x7, x10, x11, x12, x13, x20, x22, x23, x28, x29`.
Preserves: `x1, x2, x3, x8, x9, x14, x15, x16, x17, x18, x19, x21, x24, x25, x26, x27`. -/
def cosetTreeSub : List Asm :=
  [.label "coset-tree",
   addi 20 0 0,
   shift 29 16 5,                        -- 32 * m (byte offset from c[x] to c[x + m])
   .label "coset-leaf",
   shift 6 20 5, regop 22 14 6,          -- &c[x]
   regop 23 22 29] ++                    -- &c[x + m]
  copyDigest 22 21 0 0 ++
  copyDigest 23 21 0 32 ++
  [regop 7 16 20, shift 7 7 5, regop 12 15 7,   -- &heap[m + x]
   addi 5 0 0, mv 10 21, addi 11 0 64, addi 13 0 0, insn 0x73,
   addi 20 20 1, .branch 1 20 16 "coset-leaf",
   addi 20 16 (-1),
   .label "coset-int",
   shift 6 20 6, regop 10 15 6,          -- &heap[2*u]
   shift 7 20 5, regop 12 15 7,          -- &heap[u]
   addi 5 0 0, addi 11 0 64, addi 13 0 0, insn 0x73,
   addi 20 20 (-1), .branch 1 20 0 "coset-int",
   insn 0x00008067]

/-- Cantor/LCH additive RS encoder `bfEncode 0 : GF256^16 -> GF256^64`.
Reads `y[0..15]` from `scratchY0`, writes `c0[0..63]` to `scratchC0`.
Requires `x2 = dataBase` (twiddle table), `x3 = scratchState`.
Calls `gf-mul` (saves/restores `x1` at `offSavedRA(x3)`).
Preserves: `x1, x2, x3, x8, x9, x18, x19, x21, x24, x25, x26, x27`. -/
def bfEncode0Sub : List Asm :=
  [.label "bf-encode0",
   sd 1 3 offSavedRA,
   -- Phase 1: expand y[0..15] -> c0[0..63] (repeat each y[k] four times)
   addi 20 0 0, addi 23 0 scratchY0] ++ li 22 scratchC0 ++
  [.label "bfe-exp"] ++
  copyDigest 23 22 0 0 ++ copyDigest 23 22 0 32 ++
  copyDigest 23 22 0 64 ++ copyDigest 23 22 0 96 ++
  [addi 23 23 32, addi 22 22 128, addi 20 20 1, addi 6 0 16, .branch 1 20 6 "bfe-exp",
   -- Phase 2: 4 butterfly levels: half = 4, 8, 16, 32 (in x23)
   addi 23 0 4,
   .label "bfe-lvl",
   addi 20 0 0,                          -- base = 0, 2*half, ..., < 64
   .label "bfe-blk",
   addi 10 0 0,                          -- x = 0 .. half - 1 (saved in offSavedL(x3) across gf-mul)
   .label "bfe-x",
   sd 10 3 offSavedL,                    -- save x
   -- Lptr = scratchC0 + 32 * (base + x), Rptr = Lptr + 32 * half
   regop 6 20 10, shift 6 6 5] ++ li 7 scratchC0 ++
  [regop 10 7 6,                         -- x10 = Lptr
   shift 7 23 5, regop 11 10 7,          -- x11 = Rptr
   sd 10 3 offSavedR,                    -- save Lptr (Rptr = Lptr + 32*half)
   -- Load twiddle t_j[x] from x2 + (512 - 16*half) + 8*x into offTmpA(x3)
   shift 6 23 4, addi 7 0 512, regop 6 7 6 0 0x20, -- 512 - 16*half
   ld 7 3 offSavedL, shift 7 7 3, regop 6 6 7,
   regop 6 2 6, ld 6 6 0,
   sd 6 3 offTmpA, sd 0 3 (offTmpA + 8), sd 0 3 (offTmpA + 16), sd 0 3 (offTmpA + 24),
   -- gfMul(&Rptr, &tmpA, &tmpB)
   mv 10 11, addi 11 3 offTmpA, addi 12 3 offTmpB,
   .jump 1 "gf-mul",
   -- Lptr in x10, Rptr in x11: L' = L ^ tmpB, R' = L' ^ R
   ld 10 3 offSavedR, shift 7 23 5, regop 11 10 7] ++
  xorDigest 10 3 10 0 offTmpB 0 ++       -- L' = L ^ (t*R) stored at Lptr
  xorDigest 10 11 11 0 0 0 ++            -- R' = L' ^ R stored at Rptr
  [ld 10 3 offSavedL, addi 10 10 1, .branch 1 10 23 "bfe-x",
   shift 6 23 1, regop 20 20 6, addi 6 0 64, .branch 1 20 6 "bfe-blk",
   shift 23 23 1, addi 6 0 64, .branch 1 23 6 "bfe-lvl",
   ld 1 3 offSavedRA, insn 0x00008067]

/-- BaseFold single-pair folding subroutine: `out := bfFoldPair j x L R r`.
Inputs: `x10 = &L`, `x11 = &R`, `x12 = &r`, `x13 = &out`, `x20 = twByteOff` (offset from `x2`).
Requires `x2 = dataBase`, `x3 = scratchState`. Calls `gf-mul` (saves `x1` at `offSavedRA(x3)`).
Clobbers: `x5..x7, x10..x17, x22, x28..x31` and `offTmpA..offTmpE`.
Preserves: `x1, x2, x3, x8, x9, x18, x19, x20, x21, x23, x24, x25, x26, x27`. -/
def bfFoldPairSub : List Asm :=
  [.label "bf-fold-pair",
   sd 1 3 offSavedRA,
   sd 10 3 offSavedL,                    -- save &L
   sd 12 3 offSavedR,                    -- save &r
   sd 13 3 offSavedRA2] ++               -- save &out
  -- p1 := L ^ R into tmpB
  xorDigest 10 11 3 0 0 offTmpB ++
  -- tw := mem[x2 + x20] into tmpA
  [regop 6 2 20, ld 6 6 0,
   sd 6 3 offTmpA, sd 0 3 (offTmpA + 8), sd 0 3 (offTmpA + 16), sd 0 3 (offTmpA + 24),
   -- tmpC := t * p1
   addi 10 3 offTmpB, addi 11 3 offTmpA, addi 12 3 offTmpC,
   .jump 1 "gf-mul",
   -- p0 := L ^ tmpC into tmpA
   ld 10 3 offSavedL] ++
  xorDigest 10 3 3 0 offTmpC offTmpA ++
  -- diff := p0 ^ p1 into tmpE
  xorDigest 3 3 3 offTmpA offTmpB offTmpE ++
  -- tmpC := diff * r
  [addi 10 3 offTmpE, ld 11 3 offSavedR, addi 12 3 offTmpC,
   .jump 1 "gf-mul",
   -- out := p0 ^ tmpC
   ld 12 3 offSavedRA2] ++
  xorDigest 3 3 12 offTmpA offTmpC 0 ++
  [ld 1 3 offSavedRA, insn 0x00008067]

/-- In-place multilinear vector fold (`bfFoldMsg`):
folds `vec[0..2*halfLen-1]` into `vec[0..halfLen-1]` using challenge at `&r`.
Inputs: `x18`? No, keep `x18` preserved! Use `x14 = vecBase`, `x15 = halfLen`, `x16 = &r`.
Calls `gf-mul` (saves `x1` at `offSavedRA(x3)`).
Preserves: `x1, x2, x3, x8, x9, x18, x19, x21, x24, x25, x26, x27`. -/
def foldVecSub : List Asm :=
  [.label "fold-vec",
   sd 1 3 offSavedRA,
   sd 14 3 offSavedL,
   sd 15 3 offSavedR,
   sd 16 3 offSavedRA2,
   addi 20 0 0,                          -- i = 0 .. halfLen - 1
   .label "fold-vec-i",
   ld 14 3 offSavedL, ld 15 3 offSavedR,
   shift 6 20 5, regop 10 14 6,          -- &vec[i]
   shift 7 15 5, regop 11 10 7] ++       -- &vec[i + halfLen]
  -- tmpA := vec[i] ^ vec[i + halfLen]
  xorDigest 10 11 3 0 0 offTmpA ++
  -- tmpB := tmpA * r
  [addi 10 3 offTmpA, ld 11 3 offSavedRA2, addi 12 3 offTmpB,
   .jump 1 "gf-mul",
   ld 14 3 offSavedL, shift 6 20 5, regop 10 14 6] ++
  -- vec[i] := vec[i] ^ tmpB
  xorDigest 10 3 10 0 offTmpB 0 ++
  [addi 20 20 1, ld 15 3 offSavedR, .branch 1 20 15 "fold-vec-i",
   ld 1 3 offSavedRA, insn 0x00008067]

/-- Extract 5-bit query index `q ∈ [0..31]` from 256-bit seed at `x10` at bit offset `5 * x11`
(`x11 = slice ∈ [0..49]`). Returns `q` in `x10`.
Clobbers: `x6, x7, x10, x12, x13, x14`. Preserves all other registers and all memory. -/
def extractQuerySub : List Asm :=
  [.label "extract-q",
   shift 6 11 2, regop 6 6 11,           -- bitPos = 5 * slice
   shift 7 6 6 true,                     -- wordIdx = bitPos >> 6
   andi 12 6 63,                         -- bitOff = bitPos & 63
   shift 7 7 3, regop 7 10 7,            -- &seed[wordIdx]
   ld 13 7 0,                            -- lo
   regop 10 13 12 5 0,                   -- q = lo >> bitOff (SRL)
   addi 6 0 60, .branch 6 12 6 "extract-q-done",  -- if bitOff < 60, done (BLTU)
   ld 14 7 8,                            -- hi = seed[wordIdx + 1]
   addi 6 0 64, regop 6 6 12 0 0x20,     -- shiftAmt = 64 - bitOff (SUB)
   regop 14 14 6 1 0,                    -- hi << shiftAmt (SLL)
   regop 10 10 14 6 0,                   -- q |= hi << shiftAmt (OR)
   .label "extract-q-done",
   andi 10 10 31,                        -- q &= 31
   insn 0x00008067]

/-! ## Program 1: `commitCode` -/

def commitCode (depth : Nat) : List Asm :=
  let n := 2^depth
  [mv 8 10, mv 26 11, mv 9 12] ++ li 3 scratchState ++
  li 19 n ++ li 6 (64*n) ++
  [regop 18 9 6] ++ li 6 (32*n) ++ [regop 23 9 6] ++
  -- Sample all 2^24 salts once; each is an independent uniform 256-bit block.
  [addi 5 0 2, mv 10 18] ++ li 11 (32*n) ++ [insn 0x73] ++
  li 21 scratchCompress ++ [addi 20 0 0, .label "commit-leaf"] ++
  copyDigest 18 21 ++ [.jump 1 "leaf"] ++ copyDigest 21 23 ++
  [addi 18 18 32, addi 23 23 32, addi 20 20 1, .branch 6 20 19 "commit-leaf",
   -- Bottom Merkle forest: build heap[2^24 - 1] down to heap[16] (stops at x20 = 15).
   addi 20 19 (-1), addi 19 0 15, .label "commit-parent",
   shift 6 20 6, regop 10 9 6, shift 7 20 5, regop 12 9 7,
   addi 5 0 0, addi 11 0 64, addi 13 0 0, insn 0x73,
   addi 20 20 (-1), .branch 1 20 19 "commit-parent",
   -- Copy 16 cap roots heap[16..31] from x9 + 512 to scratchY0 (512).
   addi 20 0 0, addi 23 9 512, addi 22 0 scratchY0, .label "commit-copy-caps"] ++
  copyDigest 23 22 ++
  [addi 23 23 32, addi 22 22 32, addi 20 20 1, addi 6 0 16,
   .branch 1 20 6 "commit-copy-caps",
   -- Encode y -> c0 (bfEncode 0) and build 32-leaf coset-pair Merkle tree MT_top (63 calls).
   .jump 1 "bf-encode0"] ++
  li 14 scratchC0 ++ li 15 scratchMT0 ++ [addi 16 0 32, .jump 1 "coset-tree"] ++
  -- Copy commitment rt = MT_top[1] (scratchMT0 + 32) to commitment output buffer x26.
  li 7 (scratchMT0 + 32) ++ copyDigest 7 26 ++ halt true ++
  leafSubroutine ++ gfMulSub ++ cosetTreeSub ++ bfEncode0Sub

/-! ## Program 2: `openingCode` -/

/-- Helper: absorb 32-byte digest at `(srcReg + srcOff)` into `offTR(x3)` via `x21`. -/
def fsAbsorb (srcReg : Nat) (srcOff : Nat := 0) : List Asm :=
  copyDigest 3 21 offTR 0 ++
  copyDigest srcReg 21 srcOff 32 ++
  compressScratch ++
  copyDigest 21 3 0 offTR

def openingCode (depth : Nat) : List Asm :=
  let n := 2^depth
  [mv 9 12, mv 24 13, mv 25 15, mv 27 16] ++ li 3 scratchState ++
  [sd 15 3 offSavedProofBase] ++
  li 19 n ++ li 6 (64*n) ++ [regop 18 9 6] ++ li 21 scratchCompress ++
  -- Dispatch on |Q| (x27): 0 -> empty, 1..127 -> Mode 0, >= 128 -> Mode 1
  [.branch 0 27 0 "open-empty",
   addi 6 0 canopyModeThreshold, .branch 7 27 6 "open-mode1",
   -- === MODE 0 (1 <= |Q| < 128): emit all 16 cap roots heap[16..31] (512 B) ===
   addi 20 0 0, addi 23 9 512, .label "open-m0-hdr"] ++
  copyDigest 23 25 ++
  [addi 23 23 32, addi 25 25 32, addi 20 20 1, addi 6 0 16,
   .branch 1 20 6 "open-m0-hdr",
   .jump 0 "open-bottom",

   -- === MODE 1 (|Q| >= 128): Canopy Sumcheck-VCR + BaseFold ===
   .label "open-mode1",
   -- 1. Compute 16-bit touchedMask from indices[0..|Q|-1]
   addi 20 0 0, addi 22 0 0,             -- i = 0, mask = 0
   .label "om1-mask",
   shift 6 20 3, regop 6 24 6, ld 6 6 0,
   shift 6 6 20 true,                    -- cap = pos >> 20
   addi 7 0 1, regop 7 7 6 1 0,          -- 1 << cap
   regop 22 22 7 6 0,                    -- mask |= 1 << cap
   addi 20 20 1, .branch 1 20 27 "om1-mask",
   sd 22 3 offSavedMask,

   -- 2. Copy heap[16..31] to scratchY0 AND emit the t touched cap roots to proof (x25)
   addi 20 0 0, addi 23 9 512, addi 14 0 scratchY0, addi 15 0 0, -- cap=0, t=0
   .label "om1-caps"] ++
  copyDigest 23 14 ++
  [regop 6 22 20 5 0, andi 6 6 1, .branch 0 6 0 "om1-caps-skip"] ++
  copyDigest 23 25 ++
  [addi 25 25 32, addi 15 15 1,
   .label "om1-caps-skip",
   addi 23 23 32, addi 14 14 32, addi 20 20 1, addi 6 0 16,
   .branch 1 20 6 "om1-caps",
   sd 15 3 offSavedT,

   -- 3. Encode y -> c0 and build MT_top (63 calls); copy rt to offRT(x3)
   .jump 1 "bf-encode0"] ++
  li 14 scratchC0 ++ li 15 scratchMT0 ++ [addi 16 0 32, .jump 1 "coset-tree"] ++
  li 7 (scratchMT0 + 32) ++ copyDigest 7 3 0 offRT ++

  -- 4. Fiat-Shamir gamma = fsAbsorbCaps(rt, mask, capRoots)
  li 6 0x43414E4F50590000 ++
  [ld 7 3 offSavedMask, regop 6 6 7,
   sd 6 21 0, sd 0 21 8, sd 0 21 16, sd 0 21 24] ++
  copyDigest 3 21 offRT 32 ++ compressScratch ++ copyDigest 21 3 0 offTR ++
  [addi 20 0 0, .label "om1-fs-cap",
   ld 6 3 offSavedMask, regop 6 6 20 5 0, andi 6 6 1, .branch 0 6 0 "om1-fs-skip",
   shift 6 20 5, addi 22 6 scratchY0] ++
  fsAbsorb 22 0 ++
  [.label "om1-fs-skip",
   addi 20 20 1, addi 6 0 16, .branch 1 20 6 "om1-fs-cap"] ++
  copyDigest 3 3 offTR offGamma ++

  -- 5. Compute W_0 = rdxWeight(claims, gamma) into scratchW0 (already zeroed!)
  [addi 6 0 1, sd 6 3 offTmpD, sd 0 3 (offTmpD + 8), sd 0 3 (offTmpD + 16), sd 0 3 (offTmpD + 24),
   addi 20 0 0, .label "om1-w0",
   ld 6 3 offSavedMask, regop 6 6 20 5 0, andi 6 6 1, .branch 0 6 0 "om1-w0-skip",
   shift 6 20 5, addi 22 6 scratchW0] ++
  copyDigest 3 22 offTmpD 0 ++
  [addi 10 3 offTmpD, addi 11 3 offGamma, addi 12 3 offTmpD, .jump 1 "gf-mul",
   .label "om1-w0-skip",
   addi 20 20 1, addi 6 0 16, .branch 1 20 6 "om1-w0",

   -- 6. Four interleaved sumcheck + BaseFold rounds (j = 0, 1, 2, 3)
   -- Track round state in scratch: round=0, halfMsg=8, halfCode=32, codeCur=c0, codeNext=c1, mtNext=MT1
   sd 0 3 offSavedRound,
   addi 6 0 8, sd 6 3 offSavedHalfMsg,
   addi 6 0 32, sd 6 3 offSavedHalfCode] ++
  li 6 scratchC0 ++ [sd 6 3 offSavedCodeCur] ++
  li 6 scratchC1 ++ [sd 6 3 offSavedCodeNext] ++
  li 6 scratchMT1 ++ [sd 6 3 offSavedMTNext,

   .label "om1-round",
   -- 6a. Compute c_{j,0} = sum_{i < halfMsg} y[i]*W[i] into tmpD, c_{j,2} into tmpE
   sd 0 3 offTmpD, sd 0 3 (offTmpD + 8), sd 0 3 (offTmpD + 16), sd 0 3 (offTmpD + 24),
   sd 0 3 offTmpE, sd 0 3 (offTmpE + 8), sd 0 3 (offTmpE + 16), sd 0 3 (offTmpE + 24),
   addi 20 0 0,
   .label "om1-sc-i",
   -- tmpC = y[i] * W[i]; tmpD ^= tmpC
   shift 6 20 5, addi 10 6 scratchY0, addi 11 6 scratchW0, addi 12 3 offTmpC,
   .jump 1 "gf-mul"] ++
  xorDigest 3 3 3 offTmpD offTmpC offTmpD ++
  -- tmpA = y[i] ^ y[i + halfMsg], tmpB = W[i] ^ W[i + halfMsg], tmpC = tmpA * tmpB, tmpE ^= tmpC
  [ld 7 3 offSavedHalfMsg, shift 7 7 5,
   shift 6 20 5, addi 10 6 scratchY0, regop 11 10 7] ++
  xorDigest 10 11 3 0 0 offTmpA ++
  [ld 7 3 offSavedHalfMsg, shift 7 7 5,
   shift 6 20 5, addi 10 6 scratchW0, regop 11 10 7] ++
  xorDigest 10 11 3 0 0 offTmpB ++
  [addi 10 3 offTmpA, addi 11 3 offTmpB, addi 12 3 offTmpC,
   .jump 1 "gf-mul"] ++
  xorDigest 3 3 3 offTmpE offTmpC offTmpE ++
  [addi 20 20 1, ld 6 3 offSavedHalfMsg, .branch 1 20 6 "om1-sc-i"] ++
  -- Emit c0 (tmpD) and c2 (tmpE) to proof and absorb both -> r_{j+1}
  copyDigest 3 25 offTmpD 0 ++ [addi 25 25 32] ++ fsAbsorb 3 offTmpD ++
  copyDigest 3 25 offTmpE 0 ++ [addi 25 25 32] ++ fsAbsorb 3 offTmpE ++
  -- Save r_{j+1} into offR1 + 32*round
  [ld 6 3 offSavedRound, shift 6 6 5, addi 6 6 offR1, regop 22 3 6] ++
  copyDigest 3 22 offTR 0 ++
  -- Fold y and W in-place with r_{j+1} (at x22)
  [addi 14 0 scratchY0, ld 15 3 offSavedHalfMsg, mv 16 22, .jump 1 "fold-vec",
   ld 6 3 offSavedRound, shift 6 6 5, addi 6 6 offR1, regop 22 3 6,
   addi 14 0 scratchW0, ld 15 3 offSavedHalfMsg, mv 16 22, .jump 1 "fold-vec",
   -- Check if round == 3 (final round!)
   ld 6 3 offSavedRound, addi 7 0 3, .branch 0 6 7 "om1-round-last",

   -- 6b. Fold codeword codeCur -> codeNext (x = 0 .. halfCode - 1)
   addi 23 0 0,                          -- x = 0 .. halfCode - 1
   .label "om1-fold-c",
   ld 14 3 offSavedCodeCur, ld 15 3 offSavedHalfCode,
   shift 6 23 5, regop 10 14 6,          -- &codeCur[x]
   shift 7 15 5, regop 11 10 7,          -- &codeCur[x + halfCode]
   ld 6 3 offSavedRound, shift 6 6 5, addi 6 6 offR1, regop 12 3 6, -- &r_{j+1}
   ld 14 3 offSavedCodeNext, shift 6 23 5, regop 13 14 6,           -- &codeNext[x]
   -- twByteOff = (512 - 16 * halfCode) + 8 * x
   shift 6 15 4, addi 7 0 512, regop 20 7 6 0 0x20,
   shift 6 23 3, regop 20 20 6,
   .jump 1 "bf-fold-pair",
   addi 23 23 1, ld 15 3 offSavedHalfCode, .branch 1 23 15 "om1-fold-c",

   -- 6c. Build MT_{j+1} on codeNext (m = halfCode / 2)
   ld 14 3 offSavedCodeNext, ld 15 3 offSavedMTNext,
   ld 16 3 offSavedHalfCode, shift 16 16 1 true,
   .jump 1 "coset-tree",
   -- Emit rt_{j+1} = MT_{j+1}[1] (mtNext + 32) to proof and absorb into TR
   ld 22 3 offSavedMTNext, addi 22 22 32] ++
  copyDigest 22 25 0 0 ++ [addi 25 25 32] ++ fsAbsorb 22 0 ++
  -- Advance round pointers:
  -- Notice the memory layout is CONTIGUOUS:
  --   c1 (1024 B) | MT1 (1024 B) | c2 (512 B) | MT2 (512 B) | c3 (256 B) | MT3 (256 B)!
  -- So: codeCur := codeNext;
  --     codeNext := mtNext + 32 * halfCode (since MT_{j+1} has halfCode slots = 32*halfCode B!);
  --     halfCode := halfCode / 2;
  --     mtNext := codeNext + 32 * halfCode;
  --     halfMsg := halfMsg / 2; round := round + 1!
  [ld 6 3 offSavedCodeNext, sd 6 3 offSavedCodeCur,
   ld 7 3 offSavedHalfCode, shift 6 7 5,
   ld 14 3 offSavedMTNext, regop 6 14 6, sd 6 3 offSavedCodeNext,
   shift 7 7 1 true, sd 7 3 offSavedHalfCode,
   shift 14 7 5, regop 6 6 14, sd 6 3 offSavedMTNext,
   ld 6 3 offSavedHalfMsg, shift 6 6 1 true, sd 6 3 offSavedHalfMsg,
   ld 6 3 offSavedRound, addi 6 6 1, sd 6 3 offSavedRound,
   .jump 0 "om1-round",

   -- 6d. Final round (j = 3): emit zeta' = y_4[0] (scratchY0) and absorb -> trFinal
   .label "om1-round-last",
   addi 22 0 scratchY0] ++
  copyDigest 22 25 0 0 ++ [addi 25 25 32] ++ fsAbsorb 22 0 ++

  -- 7. Derive 7 query seeds: seed_m = combine(trFinal, querySeedTag m)
  [addi 20 0 0, .label "om1-seed"] ++
  copyDigest 3 21 offTR 0 ++
  li 6 0x5155455259000000 ++
  [regop 6 6 20, sd 6 21 32, sd 0 21 40, sd 0 21 48, sd 0 21 56,
   shift 7 20 5, addi 7 7 offSeeds, regop 12 3 7,
   addi 5 0 0, mv 10 21, addi 11 0 64, addi 13 0 0, insn 0x73,
   addi 20 20 1, addi 6 0 7, .branch 1 20 6 "om1-seed",

   -- 8. Emit 350 BaseFold query openings (m = 0..6, slice = 0..49)
   sd 0 3 offSavedSeedM,
   .label "om1-qm",
   sd 0 3 offSavedSlice,
   .label "om1-qs",
   ld 6 3 offSavedSeedM, shift 6 6 5, addi 6 6 offSeeds, regop 10 3 6,
   ld 11 3 offSavedSlice,
   .jump 1 "extract-q",
   sd 10 3 offSavedQ,                    -- q0 ∈ [0..31]

   -- Level 0: L0 = c0[q0], R0 = c0[q0 + 32], sib0[0..4] from MT_top
   shift 6 10 5] ++ li 7 scratchC0 ++ [regop 22 7 6] ++
  copyDigest 22 25 0 0 ++ [addi 25 25 32, addi 22 22 1024] ++
  copyDigest 22 25 0 0 ++ [addi 25 25 32] ++
  li 14 scratchMT0 ++ [ld 20 3 offSavedQ, addi 20 20 32, addi 28 0 5, .label "om1-s0",
   xori 6 20 1, shift 6 6 5, regop 22 14 6] ++
  copyDigest 22 25 0 0 ++
  [addi 25 25 32, shift 20 20 1 true, addi 28 28 (-1), .branch 1 28 0 "om1-s0",

   -- Level 1: coset1 = c1[q0 ^ 16], sib1[0..3] from MT_1 (with q1 = q0 & 15)
   ld 6 3 offSavedQ, xori 6 6 16, shift 6 6 5] ++ li 7 scratchC1 ++ [regop 22 7 6] ++
  copyDigest 22 25 0 0 ++ [addi 25 25 32] ++
  li 14 scratchMT1 ++ [ld 20 3 offSavedQ, andi 20 20 15, addi 20 20 16, addi 28 0 4, .label "om1-s1",
   xori 6 20 1, shift 6 6 5, regop 22 14 6] ++
  copyDigest 22 25 0 0 ++
  [addi 25 25 32, shift 20 20 1 true, addi 28 28 (-1), .branch 1 28 0 "om1-s1",

   -- Level 2: coset2 = c2[(q0 & 15) ^ 8], sib2[0..2] from MT_2 (with q2 = q0 & 7)
   ld 6 3 offSavedQ, andi 6 6 15, xori 6 6 8, shift 6 6 5] ++ li 7 scratchC2 ++ [regop 22 7 6] ++
  copyDigest 22 25 0 0 ++ [addi 25 25 32] ++
  li 14 scratchMT2 ++ [ld 20 3 offSavedQ, andi 20 20 7, addi 20 20 8, addi 28 0 3, .label "om1-s2",
   xori 6 20 1, shift 6 6 5, regop 22 14 6] ++
  copyDigest 22 25 0 0 ++
  [addi 25 25 32, shift 20 20 1 true, addi 28 28 (-1), .branch 1 28 0 "om1-s2",

   -- Level 3: coset3 = c3[(q0 & 7) ^ 4], sib3[0..1] from MT_3 (with q3 = q0 & 3)
   ld 6 3 offSavedQ, andi 6 6 7, xori 6 6 4, shift 6 6 5] ++ li 7 scratchC3 ++ [regop 22 7 6] ++
  copyDigest 22 25 0 0 ++ [addi 25 25 32] ++
  li 14 scratchMT3 ++ [ld 20 3 offSavedQ, andi 20 20 3, addi 20 20 4, addi 28 0 2, .label "om1-s3",
   xori 6 20 1, shift 6 6 5, regop 22 14 6] ++
  copyDigest 22 25 0 0 ++
  [addi 25 25 32, shift 20 20 1 true, addi 28 28 (-1), .branch 1 28 0 "om1-s3",

   -- Next slice / seed
   ld 6 3 offSavedSlice, addi 6 6 1, sd 6 3 offSavedSlice,
   addi 7 0 50, .branch 1 6 7 "om1-qs",
   ld 6 3 offSavedSeedM, addi 6 6 1, sd 6 3 offSavedSeedM,
   addi 7 0 7, .branch 1 6 7 "om1-qm",

   -- === SHARED BOTTOM RECORDS (Mode 0 & Mode 1): |Q| * (salt + 20 siblings) ===
   .label "open-bottom",
   .label "open-position", ld 20 24 0,
   shift 6 20 5, regop 23 18 6] ++ copyDigest 23 25 ++
  [addi 25 25 32, regop 20 20 19] ++ li 28 canopyBottomDepth ++
  [.branch 0 28 0 "open-next", .label "open-path",
   xori 7 20 1,
   shift 7 7 5, regop 23 9 7] ++ copyDigest 23 25 ++
  [addi 25 25 32, shift 20 20 1 true, addi 28 28 (-1), .branch 1 28 0 "open-path",
   .label "open-next", addi 24 24 8, addi 27 27 (-1), .branch 1 27 0 "open-position",
   -- Final byte length: x11 = x25 - proofBase
   ld 6 3 offSavedProofBase, regop 11 25 6 0 0x20] ++ halt true ++
  [.label "open-empty", addi 11 0 0] ++ halt true ++
  gfMulSub ++ cosetTreeSub ++ bfEncode0Sub ++ bfFoldPairSub ++ foldVecSub ++ extractQuerySub

/-! ## Program 3: `checkCode` -/

/-- Helper: compare two 32-byte digests at `(a + aOff)` and `(b + bOff)`; branch to `reject` on mismatch. -/
def cmpDigestOrReject (a b : Nat) (aOff : Nat := 0) (bOff : Nat := 0) : List Asm :=
  (List.range 4).flatMap fun j =>
    [ld 6 a (aOff + 8*j), ld 7 b (bOff + 8*j), .branch 1 6 7 "reject"]

/-- Helper: climb `depth` bottom-up Merkle siblings from proof cursor `x25` starting with leaf in `x21`,
index in `x20`, advancing `x25` by `32*depth`. Leaves climbed root at `x21`. -/
def climbFromProofSub : List Asm :=
  [.label "climb-proof",
   -- Inputs: x20 = index, x29 = depth (> 0), x21 = scratchCompress (holds leaf at +0), x25 = proof cursor
   .label "cp-loop",
   andi 7 20 1,
   .branch 0 7 0 "cp-left"] ++
  copyDigest 21 21 0 32 ++ copyDigest 25 21 0 0 ++
  [.jump 0 "cp-hash", .label "cp-left"] ++
  copyDigest 25 21 0 32 ++
  [.label "cp-hash"] ++ compressScratch ++
  [addi 25 25 32, shift 20 20 1 true, addi 29 29 (-1), .branch 1 29 0 "cp-loop",
   insn 0x00008067]

def checkCode (_depth : Nat) : List Asm :=
  [mv 26 11, mv 24 13, mv 8 14, mv 25 15, mv 27 16] ++ li 3 scratchState ++
  li 21 scratchCompress ++
  -- Dispatch on |Q| (x27): 0 -> empty, 1..127 -> Mode 0, >= 128 -> Mode 1
  [.branch 0 27 0 "check-empty",
   addi 6 0 canopyModeThreshold, .branch 7 27 6 "check-mode1"] ++

  -- === MODE 0 (1 <= |Q| < 128): Exact-Cap ===
  li 6 (openingBytes canopyBottomDepth) ++
  [regop 7 27 6 0 1, addi 7 7 canopyMode0HeaderBytes, .branch 1 7 17 "reject",
   addi 20 0 0, addi 22 0 scratchY0, .label "cm0-hdr"] ++
  copyDigest 25 22 ++
  [addi 25 25 32, addi 22 22 32, addi 20 20 1, addi 6 0 16, .branch 1 20 6 "cm0-hdr",
   .jump 1 "bf-encode0"] ++
  li 14 scratchC0 ++ li 15 scratchMT0 ++ [addi 16 0 32, .jump 1 "coset-tree"] ++
  li 22 (scratchMT0 + 32) ++ cmpDigestOrReject 22 26 0 0 ++
  [.jump 0 "check-bottom",

   -- === MODE 1 (|Q| >= 128): Canopy Sumcheck-VCR + BaseFold ===
   .label "check-mode1",
   -- 1. Compute 16-bit touchedMask and t = popcount(mask)
   addi 20 0 0, addi 22 0 0,
   .label "cm1-mask",
   shift 6 20 3, regop 6 24 6, ld 6 6 0,
   shift 6 6 20 true,
   addi 7 0 1, regop 7 7 6 1 0,
   regop 22 22 7 6 0,
   addi 20 20 1, .branch 1 20 27 "cm1-mask",
   sd 22 3 offSavedMask,
   addi 20 0 0, addi 15 0 0,
   .label "cm1-pop",
   regop 6 22 20 5 0, andi 6 6 1, regop 15 15 6,
   addi 20 20 1, addi 6 0 16, .branch 1 20 6 "cm1-pop",
   sd 15 3 offSavedT] ++
  -- 2. Check exact proof length: 32*t + 213184 + 672*|Q| == x17
  li 6 (openingBytes canopyBottomDepth) ++
  [regop 7 27 6 0 1] ++
  li 6 canopyMode1FixedBytes ++
  [regop 7 7 6, shift 6 15 5, regop 7 7 6, .branch 1 7 17 "reject"] ++

  -- 3. Copy claimed commitment (x26) to offRT(x3), scatter t cap roots into scratchY0, absorb gamma
  copyDigest 26 3 0 offRT ++
  li 6 0x43414E4F50590000 ++
  [ld 7 3 offSavedMask, regop 6 6 7,
   sd 6 21 0, sd 0 21 8, sd 0 21 16, sd 0 21 24] ++
  copyDigest 3 21 offRT 32 ++ compressScratch ++ copyDigest 21 3 0 offTR ++
  [addi 20 0 0, .label "cm1-caps",
   ld 6 3 offSavedMask, regop 6 6 20 5 0, andi 6 6 1, .branch 0 6 0 "cm1-caps-skip",
   shift 6 20 5, addi 22 6 scratchY0] ++
  copyDigest 25 22 0 0 ++
  [addi 25 25 32] ++ fsAbsorb 22 0 ++
  [.label "cm1-caps-skip",
   addi 20 20 1, addi 6 0 16, .branch 1 20 6 "cm1-caps"] ++
  copyDigest 3 3 offTR offGamma ++

  -- 4. Compute W_0 = rdxWeight(claims, gamma) in scratchW0 and claim_0 = rdxTarget in offClaim(x3)
  [addi 6 0 1, sd 6 3 offTmpD, sd 0 3 (offTmpD + 8), sd 0 3 (offTmpD + 16), sd 0 3 (offTmpD + 24),
   sd 0 3 offClaim, sd 0 3 (offClaim + 8), sd 0 3 (offClaim + 16), sd 0 3 (offClaim + 24),
   addi 20 0 0, .label "cm1-rdx",
   ld 6 3 offSavedMask, regop 6 6 20 5 0, andi 6 6 1, .branch 0 6 0 "cm1-rdx-skip",
   shift 6 20 5, addi 22 6 scratchW0] ++
  copyDigest 3 22 offTmpD 0 ++
  [shift 6 20 5, addi 10 6 scratchY0, addi 11 3 offTmpD, addi 12 3 offTmpC, .jump 1 "gf-mul"] ++
  xorDigest 3 3 3 offClaim offTmpC offClaim ++
  [addi 10 3 offTmpD, addi 11 3 offGamma, addi 12 3 offTmpD, .jump 1 "gf-mul",
   .label "cm1-rdx-skip",
   addi 20 20 1, addi 6 0 16, .branch 1 20 6 "cm1-rdx",

   -- 5. Four sumcheck verifier rounds (j = 0, 1, 2, 3)
   sd 0 3 offSavedRound,
   addi 6 0 8, sd 6 3 offSavedHalfMsg,
   .label "cm1-round"] ++
  -- Read c0 into tmpD, absorb; read c2 into tmpE, absorb -> r_{j+1}
  copyDigest 25 3 0 offTmpD ++ [addi 25 25 32] ++ fsAbsorb 3 offTmpD ++
  copyDigest 25 3 0 offTmpE ++ [addi 25 25 32] ++ fsAbsorb 3 offTmpE ++
  -- Save r_{j+1} at offR1 + 32*round
  [ld 6 3 offSavedRound, shift 6 6 5, addi 6 6 offR1, regop 22 3 6] ++
  copyDigest 3 22 offTR 0 ++
  -- Update claim := scEval(claim, c0, c2, r) = c0 + r * (claim + c2 + r * c2)
  [addi 10 3 offTmpE, mv 11 22, addi 12 3 offTmpC, .jump 1 "gf-mul"] ++ -- tmpC = c2 * r
  xorDigest 3 3 3 offClaim offTmpE offTmpA ++                            -- tmpA = claim + c2
  xorDigest 3 3 3 offTmpA offTmpC offTmpA ++                             -- tmpA = claim + c2 + r*c2
  [ld 6 3 offSavedRound, shift 6 6 5, addi 6 6 offR1, regop 22 3 6,
   addi 10 3 offTmpA, mv 11 22, addi 12 3 offTmpC, .jump 1 "gf-mul"] ++  -- tmpC = r * (...)
  xorDigest 3 3 3 offTmpD offTmpC offClaim ++                            -- claim = c0 + tmpC
  -- Fold W in-place with r_{j+1}
  [ld 6 3 offSavedRound, shift 6 6 5, addi 6 6 offR1, regop 22 3 6,
   addi 14 0 scratchW0, ld 15 3 offSavedHalfMsg, mv 16 22, .jump 1 "fold-vec",
   -- Read rt_{j+1} (for j < 3) into offRT1 + 32*j OR zeta' (for j = 3) into offZeta (which IS offRT1 + 96!)
   -- Notice: offRT1=256, offRT2=288, offRT3=320, offZeta=352 are CONTIGUOUS!
   ld 6 3 offSavedRound, shift 6 6 5, addi 6 6 offRT1, regop 22 3 6] ++
  copyDigest 25 22 0 0 ++ [addi 25 25 32] ++ fsAbsorb 22 0 ++
  [ld 6 3 offSavedHalfMsg, shift 6 6 1 true, sd 6 3 offSavedHalfMsg,
   ld 6 3 offSavedRound, addi 6 6 1, sd 6 3 offSavedRound,
   addi 7 0 4, .branch 1 6 7 "cm1-round",

   -- 6. Final sumcheck equation: zeta' * W_4(0) == claim_4
   addi 10 3 offZeta, addi 11 0 scratchW0, addi 12 3 offTmpC, .jump 1 "gf-mul"] ++
  cmpDigestOrReject 3 3 offTmpC offClaim ++

  -- 7. Derive 7 query seeds
  [addi 20 0 0, .label "cm1-seed"] ++
  copyDigest 3 21 offTR 0 ++
  li 6 0x5155455259000000 ++
  [regop 6 6 20, sd 6 21 32, sd 0 21 40, sd 0 21 48, sd 0 21 56,
   shift 7 20 5, addi 7 7 offSeeds, regop 12 3 7,
   addi 5 0 0, mv 10 21, addi 11 0 64, addi 13 0 0, insn 0x73,
   addi 20 20 1, addi 6 0 7, .branch 1 20 6 "cm1-seed",

   -- 8. Verify 350 BaseFold query proofs (m = 0..6, slice = 0..49)
   sd 0 3 offSavedSeedM,
   .label "cm1-qm",
   sd 0 3 offSavedSlice,
   .label "cm1-qs",
   ld 6 3 offSavedSeedM, shift 6 6 5, addi 6 6 offSeeds, regop 10 3 6,
   ld 11 3 offSavedSlice, .jump 1 "extract-q",
   sd 10 3 offSavedQ] ++

  -- Query Level 0: read (L0, R0) to offQPairL/R, hash, climb 5, cmp offRT, fold -> offQVal
  copyDigest 25 3 0 offQPairL ++ [addi 25 25 32] ++
  copyDigest 25 3 0 offQPairR ++ [addi 25 25 32] ++
  copyDigest 3 21 offQPairL 0 ++ copyDigest 3 21 offQPairR 32 ++ compressScratch ++
  [ld 20 3 offSavedQ, addi 29 0 5, .jump 1 "climb-proof"] ++
  cmpDigestOrReject 21 3 0 offRT ++
  [addi 10 3 offQPairL, addi 11 3 offQPairR, addi 12 3 offR1, addi 13 3 offQVal,
   ld 20 3 offSavedQ, shift 20 20 3, .jump 1 "bf-fold-pair"] ++

  -- Query Level 1: read coset1, placePair(v1, coset1, q0 >= 16), hash, climb 4, cmp offRT1, fold -> offQVal
  [ld 6 3 offSavedQ, andi 6 6 16, .branch 0 6 0 "cm1-q1-lo"] ++
  copyDigest 25 3 0 offQPairL ++ copyDigest 3 3 offQVal offQPairR ++
  [.jump 0 "cm1-q1-go", .label "cm1-q1-lo"] ++
  copyDigest 3 3 offQVal offQPairL ++ copyDigest 25 3 0 offQPairR ++
  [.label "cm1-q1-go", addi 25 25 32] ++
  copyDigest 3 21 offQPairL 0 ++ copyDigest 3 21 offQPairR 32 ++ compressScratch ++
  [ld 20 3 offSavedQ, andi 20 20 15, addi 29 0 4, .jump 1 "climb-proof"] ++
  cmpDigestOrReject 21 3 0 offRT1 ++
  [addi 10 3 offQPairL, addi 11 3 offQPairR, addi 12 3 offR2, addi 13 3 offQVal,
   ld 20 3 offSavedQ, andi 20 20 15, shift 20 20 3, addi 20 20 256, .jump 1 "bf-fold-pair"] ++

  -- Query Level 2: read coset2, placePair(v2, coset2, q1 >= 8), hash, climb 3, cmp offRT2, fold -> offQVal
  [ld 6 3 offSavedQ, andi 6 6 8, .branch 0 6 0 "cm1-q2-lo"] ++
  copyDigest 25 3 0 offQPairL ++ copyDigest 3 3 offQVal offQPairR ++
  [.jump 0 "cm1-q2-go", .label "cm1-q2-lo"] ++
  copyDigest 3 3 offQVal offQPairL ++ copyDigest 25 3 0 offQPairR ++
  [.label "cm1-q2-go", addi 25 25 32] ++
  copyDigest 3 21 offQPairL 0 ++ copyDigest 3 21 offQPairR 32 ++ compressScratch ++
  [ld 20 3 offSavedQ, andi 20 20 7, addi 29 0 3, .jump 1 "climb-proof"] ++
  cmpDigestOrReject 21 3 0 offRT2 ++
  [addi 10 3 offQPairL, addi 11 3 offQPairR, addi 12 3 offR3, addi 13 3 offQVal,
   ld 20 3 offSavedQ, andi 20 20 7, shift 20 20 3, addi 20 20 384, .jump 1 "bf-fold-pair"] ++

  -- Query Level 3: read coset3, placePair(v3, coset3, q2 >= 4), hash, climb 2, cmp offRT3, fold -> offQVal
  [ld 6 3 offSavedQ, andi 6 6 4, .branch 0 6 0 "cm1-q3-lo"] ++
  copyDigest 25 3 0 offQPairL ++ copyDigest 3 3 offQVal offQPairR ++
  [.jump 0 "cm1-q3-go", .label "cm1-q3-lo"] ++
  copyDigest 3 3 offQVal offQPairL ++ copyDigest 25 3 0 offQPairR ++
  [.label "cm1-q3-go", addi 25 25 32] ++
  copyDigest 3 21 offQPairL 0 ++ copyDigest 3 21 offQPairR 32 ++ compressScratch ++
  [ld 20 3 offSavedQ, andi 20 20 3, addi 29 0 2, .jump 1 "climb-proof"] ++
  cmpDigestOrReject 21 3 0 offRT3 ++
  [addi 10 3 offQPairL, addi 11 3 offQPairR, addi 12 3 offR4, addi 13 3 offQVal,
   ld 20 3 offSavedQ, andi 20 20 3, shift 20 20 3, addi 20 20 448, .jump 1 "bf-fold-pair"] ++
  -- Check v4 == zeta'
  cmpDigestOrReject 3 3 offQVal offZeta ++
  [ld 6 3 offSavedSlice, addi 6 6 1, sd 6 3 offSavedSlice,
   addi 7 0 50, .branch 1 6 7 "cm1-qs",
   ld 6 3 offSavedSeedM, addi 6 6 1, sd 6 3 offSavedSeedM,
   addi 7 0 7, .branch 1 6 7 "cm1-qm",

   -- === SHARED BOTTOM RECORDS (Mode 0 & Mode 1): verify |Q| paths against scratchY0[pos >> 20] ===
   .label "check-bottom",
   .label "check-position", ld 20 24 0] ++
  copyDigest 25 21 ++ [addi 25 25 32, .jump 1 "leaf"] ++ li 29 canopyBottomDepth ++
  [.branch 0 29 0 "check-root", .jump 1 "climb-proof",
   .label "check-root", shift 6 20 5, addi 22 6 scratchY0] ++
  cmpDigestOrReject 21 22 0 0 ++
  [addi 24 24 8, addi 27 27 (-1), .branch 1 27 0 "check-position",
   .label "accept"] ++ halt true ++ [.label "reject"] ++ halt false ++
  [.label "check-empty", .branch 0 17 0 "accept", .jump 0 "reject"] ++
  leafSubroutine ++ gfMulSub ++ cosetTreeSub ++ bfEncode0Sub ++
  bfFoldPairSub ++ foldVecSub ++ extractQuerySub ++ climbFromProofSub

/-! ## Submission Configuration -/

def sizes (depth : Nat) : Sizes :=
  ⟨trapdoorBytes depth, canopyMode1MaxHeaderBytes + openingBytes canopyBottomDepth * LENGTH⟩

/-- Scratch memory `[0, 65536)` sits cleanly below all input/output buffers starting at `65536`. -/
def layout (depth : Nat) : Layout :=
  let message := 65536
  let commitment := message + LENGTH * (LEAF_SIZE / 8)
  let trapdoor := commitment + DIGEST_BYTES
  let indices := trapdoor + trapdoorBytes depth
  let values := indices + LENGTH * 8
  let proof := values + LENGTH * (LEAF_SIZE / 8)
  ⟨message, commitment, trapdoor, indices, values, proof⟩

def candidate (depth : Nat) : Submission where
  sizes := sizes depth
  layout := layout depth
  image
    | .commit => ⟨assemble (commitCode depth), twiddleData⟩
    | .opening => ⟨assemble (openingCode depth), twiddleData⟩
    | .check => ⟨assemble (checkCode depth), twiddleData⟩
  steps
    | .commit => 512 * 2^depth + 2097152
    | .opening => 32 * (depth + 1) * LENGTH + 4194304
    | .check => 512 * (depth + 1) * LENGTH + 33554432

/-- The actual candidate uses the challenge's complete `2^24`-leaf vector. -/
def submission : Submission := candidate LOG_LENGTH

end CommitGolfCandidate
