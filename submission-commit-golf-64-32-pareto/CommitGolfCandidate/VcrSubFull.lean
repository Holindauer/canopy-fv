import CommitGolfCandidate.VcrSubEncode

/-!
# Full VCR Library Subroutines (`bfFoldPairSub`, `foldVecSub`, `extractQuerySub`, `climbFromProofSub`)

RV64IM execution refinements for the remaining subroutines present in `opening` and `check`:
- `execute_bfFoldPairSub` (`libBase + 210..295`, `12,954` cycles, `0` oracle calls):
  computes `bfFoldPair j x L R r` in `GF(2^256)`.
- `execute_foldVecSub` (`libBase + 296..350`, `7 + 6482 * halfLen` cycles, `0` oracle calls):
  folds a `2 * halfLen`-element `GF(2^256)` vector in place by `r`, matching `bfFoldMsg`.
- `execute_extractQuerySub` (`libBase + 351..367`, `12` or `17` cycles, `0` oracle calls):
  extracts the `qIdx`-th 5-bit slice from a 256-bit seed, matching `extractSeedSlice`.
- `execute_climbFromProofSub` (`climbBase + 0..37`, `depth` oracle calls):
  climbs a binary Merkle authentication path of length `depth`, matching `climbPath`.
-/

namespace CommitGolfCandidate.VcrSubFull

open CommitGolf CommitGolf.Riscv OracleComp OracleSpec RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubGfMul CommitGolfCandidate.VcrSubEncode
open CommitGolfCandidate.CanopyVCRSpec

private theorem bv_ofNat_shl (n k : Nat) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_mul_mod]

private theorem bv_ofNat_sub (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  have : 2 ^ 64 - b + a = 2 ^ 64 + (a - b) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem getMem_setMem_eq' (s : MachineState) (a v : Word) :
    (s.setMem a v).getMem a = v := by simp [getMem_setMem]

private theorem getMem_setMem_ne' (s : MachineState) (a v q : Word) (hne : q ≠ a) :
    (s.setMem a v).getMem q = s.getMem q := by simp [getMem_setMem, hne]

private theorem setReg_x0' (s : MachineState) (v : Word) : s.setReg .x0 v = s := by
  cases s; simp [MachineState.setReg]

private theorem jalr_mask_aligned (a : Nat) (heven : a % 2 = 0) (hlt : a < 2 ^ 64) :
    BitVec.ofNat 64 a &&& ~~~1#64 = BitVec.ofNat 64 a := by
  have h2 : a = 2 * (a / 2) := by omega
  rw [h2]; exact bv_and_not_one_of_even (a / 2) (by omega)

private theorem memValid_ld (s : MachineState) (rd rs1 : Reg) (off base : Nat)
    (hoff : off < 2048) (hrs : s.getReg rs1 = BitVec.ofNat 64 base)
    (hA : (base + off) % 8 = 0) (hB : base + off + 8 ≤ MEMORY_BYTES) :
    memoryArgumentsValid s (.LD rd rs1 (BitVec.ofNat 12 off)) = true := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hlt : base + off < 2 ^ 64 := by omega
  change accessValid (s.getReg rs1 + signExtend12 (BitVec.ofNat 12 off)) 8 = true
  rw [hrs, signExtend12_ofNat_lt off hoff, ← BitVec.ofNat_add]
  exact accessValid_eight _
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hA)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hB)

private theorem memValid_sd (s : MachineState) (rs1 rs2 : Reg) (off base : Nat)
    (hoff : off < 2048) (hrs : s.getReg rs1 = BitVec.ofNat 64 base)
    (hA : (base + off) % 8 = 0) (hB : base + off + 8 ≤ MEMORY_BYTES) :
    memoryArgumentsValid s (.SD rs1 rs2 (BitVec.ofNat 12 off)) = true := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hlt : base + off < 2 ^ 64 := by omega
  change accessValid (s.getReg rs1 + signExtend12 (BitVec.ofNat 12 off)) 8 = true
  rw [hrs, signExtend12_ofNat_lt off hoff, ← BitVec.ofNat_add]
  exact accessValid_eight _
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hA)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hB)

private theorem digestWord_ofNat_lt64 (v : Nat) (hv : v < 2 ^ 64) :
    digestWord (BitVec.ofNat 256 v) 0 = BitVec.ofNat 64 v ∧
    digestWord (BitVec.ofNat 256 v) 1 = 0#64 ∧
    digestWord (BitVec.ofNat 256 v) 2 = 0#64 ∧
    digestWord (BitVec.ofNat 256 v) 3 = 0#64 := by
  have hv256 : v < 2 ^ 256 := lt_trans hv (Nat.pow_lt_pow_right (by omega) (by omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [digestWord, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv256, Nat.mul_zero, Nat.shiftRight_zero]
  · apply BitVec.eq_of_toNat_eq
    simp only [digestWord, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv256, Nat.mul_one, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_eq_of_lt hv]
  · apply BitVec.eq_of_toNat_eq
    simp only [digestWord, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv256, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))]
  · apply BitVec.eq_of_toNat_eq
    simp only [digestWord, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv256, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))]

private theorem wordsToDigest_ofNat_lt64 (v : Nat) (hv : v < 2 ^ 64) :
    wordsToDigest (BitVec.ofNat 64 v) 0#64 0#64 0#64 = BitVec.ofNat 256 v := by
  have h := digestWord_ofNat_lt64 v hv
  have hw := wordsToDigest_digestWord (BitVec.ofNat 256 v)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2] at hw
  exact hw

private theorem exec_xorDigest (image : Image) (baseIdx : Nat)
    (a b out : Reg) (aOff bOff outOff aBase bBase outBase : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx (xorDigestInstrs a b out aOff bOff outOff))
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (haReg : state.getReg a = BitVec.ofNat 64 aBase)
    (hbReg : state.getReg b = BitVec.ofNat 64 bBase)
    (hoReg : state.getReg out = BitVec.ofNat 64 outBase)
    (haA : (aBase + aOff) % 8 = 0) (haB : aBase + aOff + 32 ≤ MEMORY_BYTES)
    (hbA : (bBase + bOff) % 8 = 0) (hbB : bBase + bOff + 32 ≤ MEMORY_BYTES)
    (hoA : (outBase + outOff) % 8 = 0) (hoB : outBase + outOff + 32 ≤ MEMORY_BYTES)
    (haNe6 : a ≠ .x6) (haNe7 : a ≠ .x7)
    (hbNe6 : b ≠ .x6) (hbNe7 : b ≠ .x7)
    (hoNe6 : out ≠ .x6) (hoNe7 : out ≠ .x7)
    (haOffLt : aOff + 24 < 2048) (hbOffLt : bOff + 24 < 2048) (hoOffLt : outOff + 24 < 2048)
    (haOffA : aOff % 8 = 0) (hbOffA : bOff % 8 = 0) (hoOffA : outOff % 8 = 0)
    (hsepA : aBase + aOff + 32 ≤ outBase + outOff ∨ outBase + outOff + 32 ≤ aBase + aOff ∨
             aBase + aOff = outBase + outOff)
    (hsepB : bBase + bOff + 32 ≤ outBase + outOff ∨ outBase + outOff + 32 ≤ bBase + bOff ∨
             bBase + bOff = outBase + outOff) :
    ∃ s' : MachineState,
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 16)) ∧
      (∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → s'.getReg reg = state.getReg reg) ∧
      (∀ w : Word, s'.getMem w =
        (setDigestWords state (outBase + outOff)
          (readDigest state (aBase + aOff) ^^^ readDigest state (bBase + bOff))).getMem w) ∧
      execute image 16 state allowCoins = pure ⟨.unfinished, s', 16, 0⟩ := by
  have hx := execute_xorDigest image baseIdx a b out aOff bOff outOff aBase bBase outBase state allowCoins
    hslice hpc haReg hbReg hoReg haNe6 haNe7 hbNe6 hbNe7 hoNe6 hoNe7 haOffLt hbOffLt hoOffLt
    haA hbA hoA haOffA hbOffA hoOffA haB hbB hoB hsepA hsepB
  refine ⟨_, by simp [setPC_pc'], ?_, ?_, hx⟩
  · intro reg h6 h7
    simp only [getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, h6, h7, not_false_eq_true]
  · intro w
    simp only [getMem_setPC', getMem_setReg']

/-! ## Shared Instruction Slices -/

/-- `bfFoldPairSub` prologue (`libBase + 210..213`). -/
def bfpSaveInstrs : List Instr :=
  [ .SD .x3 .x1 0x300#12
  , .SD .x3 .x10 0x370#12
  , .SD .x3 .x12 0x378#12
  , .SD .x3 .x13 0x368#12
  ]

/-- `bfFoldPairSub` twiddle load + first `gfMulSub` argument setup (`libBase + 230..238`). -/
def bfpTwPrepInstrs : List Instr :=
  [ .ADD .x6 .x2 .x20
  , .LD .x6 .x6 0#12
  , .SD .x3 .x6 0x180#12
  , .SD .x3 .x0 0x188#12
  , .SD .x3 .x0 0x190#12
  , .SD .x3 .x0 0x198#12
  , .ADDI .x10 .x3 0x1a0#12
  , .ADDI .x11 .x3 0x180#12
  , .ADDI .x12 .x3 0x1c0#12
  ]

def bfpJal1Instr : Instr := .JAL .x1 0x1ffc44#21
def bfpLdLInstr : Instr := .LD .x10 .x3 0x370#12

/-- Second `gfMulSub` argument setup (`libBase + 273..275`). -/
def bfpMul2PrepInstrs : List Instr :=
  [ .ADDI .x10 .x3 0x460#12
  , .LD .x11 .x3 0x378#12
  , .ADDI .x12 .x3 0x1c0#12
  ]

def bfpJal2Instr : Instr := .JAL .x1 0x1ffbb0#21
def bfpLdOutInstr : Instr := .LD .x12 .x3 0x368#12
def bfpLdRaInstr : Instr := .LD .x1 .x3 0x300#12
def bfpRetInstr : Instr := .JALR .x0 .x1 0#12

/-- `foldVecSub` prologue (`libBase + 296..300`). -/
def fvSaveInstrs : List Instr :=
  [ .SD .x3 .x1 0x300#12
  , .SD .x3 .x14 0x370#12
  , .SD .x3 .x15 0x378#12
  , .SD .x3 .x16 0x368#12
  , .ADDI .x20 .x0 0#12
  ]

/-- `foldVecSub` per-iteration pointer setup (`libBase + 301..306`). -/
def fvPtrInstrs : List Instr :=
  [ .LD .x14 .x3 0x370#12
  , .LD .x15 .x3 0x378#12
  , .SLLI .x6 .x20 5#6
  , .ADD .x10 .x14 .x6
  , .SLLI .x7 .x15 5#6
  , .ADD .x11 .x10 .x7
  ]

/-- `foldVecSub` `gfMulSub` argument setup (`libBase + 323..325`). -/
def fvMulPrepInstrs : List Instr :=
  [ .ADDI .x10 .x3 0x180#12
  , .LD .x11 .x3 0x368#12
  , .ADDI .x12 .x3 0x1a0#12
  ]

def fvJalInstr : Instr := .JAL .x1 0x1ffae8#21

/-- `foldVecSub` post-mul pointer reload (`libBase + 327..329`). -/
def fvPostMulInstrs : List Instr :=
  [ .LD .x14 .x3 0x370#12
  , .SLLI .x6 .x20 5#6
  , .ADD .x10 .x14 .x6
  ]

/-- `foldVecSub` loop counter increment + bound reload (`libBase + 346..347`). -/
def fvTailPreInstrs : List Instr :=
  [ .ADDI .x20 .x20 1#12
  , .LD .x15 .x3 0x378#12
  ]

def fvBneInstr : Instr := .BNE .x20 .x15 0x1f44#13

/-- `extractQuerySub` prefix (`libBase + 351..359`). -/
def eqPreInstrs : List Instr :=
  [ .SLLI .x6 .x11 2#6
  , .ADD .x6 .x6 .x11
  , .SRLI .x7 .x6 6#6
  , .ANDI .x12 .x6 0x3f#12
  , .SLLI .x7 .x7 3#6
  , .ADD .x7 .x10 .x7
  , .LD .x13 .x7 0#12
  , .SRL .x10 .x13 .x12
  , .ADDI .x6 .x0 0x3c#12
  ]

def eqBltuInstr : Instr := .BLTU .x12 .x6 0x18#13

/-- `extractQuerySub` cross-word merge (`libBase + 361..365`). -/
def eqCrossInstrs : List Instr :=
  [ .LD .x14 .x7 8#12
  , .ADDI .x6 .x0 0x40#12
  , .SUB .x6 .x6 .x12
  , .SLL .x14 .x14 .x6
  , .OR .x10 .x10 .x14
  ]

def eqMaskInstr : Instr := .ANDI .x10 .x10 0x1f#12

/-- Concatenation of all 158 full-library extra instructions (`libBase + 210..367`). -/
def fullExtraInstrs : List Instr :=
  bfpSaveInstrs ++
  xorDigestInstrs .x10 .x11 .x3 0 0 offTmpB ++
  bfpTwPrepInstrs ++
  [bfpJal1Instr, bfpLdLInstr] ++
  xorDigestInstrs .x10 .x3 .x3 0 offTmpC offTmpA ++
  xorDigestInstrs .x3 .x3 .x3 offTmpA offTmpB offTmpE ++
  bfpMul2PrepInstrs ++
  [bfpJal2Instr, bfpLdOutInstr] ++
  xorDigestInstrs .x3 .x3 .x12 offTmpA offTmpC 0 ++
  [bfpLdRaInstr, bfpRetInstr] ++
  fvSaveInstrs ++
  fvPtrInstrs ++
  xorDigestInstrs .x10 .x11 .x3 0 0 offTmpA ++
  fvMulPrepInstrs ++
  [fvJalInstr] ++
  fvPostMulInstrs ++
  xorDigestInstrs .x10 .x3 .x10 0 offTmpB 0 ++
  fvTailPreInstrs ++
  [fvBneInstr, bfpLdRaInstr, bfpRetInstr] ++
  eqPreInstrs ++
  [eqBltuInstr] ++
  eqCrossInstrs ++
  [eqMaskInstr, bfpRetInstr]

set_option maxRecDepth 65536 in
private theorem fullExtra_all_slice :
    vcrLibFullInstrs.drop 210 = fullExtraInstrs := by decide

private theorem vcrLibFullInstrs_len : vcrLibFullInstrs.length = 368 := by
  rw [vcrLibFullInstrs, decodeInstrs_length, vcrLibFullWords_len]

set_option maxRecDepth 65536 in
private theorem fullExtraInstrs_len : fullExtraInstrs.length = 158 := by decide

set_option maxRecDepth 65536 in
private theorem fullExtra_take158 :
    (vcrLibFullInstrs.drop 210).take 158 = fullExtraInstrs := by
  rw [fullExtra_all_slice]; exact List.take_of_length_le (by rw [fullExtraInstrs_len])

private theorem hasSlice_fullExtra {image : Image} {libBase : Nat}
    (hfull : HasVcrLibFull image libBase) (off : Nat) (sub : List Instr)
    (hbound : off + sub.length ≤ 158)
    (hmatch : (fullExtraInstrs.drop off).take sub.length = sub) :
    HasSlice image (libBase + (210 + off)) sub := by
  have h1 : HasSlice image (libBase + 210) fullExtraInstrs := by
    have hsub := hasSlice_subslice hfull 210 158 (by rw [vcrLibFullInstrs_len])
    rwa [fullExtra_take158] at hsub
  have h2 := hasSlice_extract h1 off (by rw [fullExtraInstrs_len]; omega) hmatch
  simpa [Nat.add_assoc] using h2

private theorem fullExtra_hasBasic {image : Image} {libBase : Nat}
    (hfull : HasVcrLibFull image libBase) : HasVcrLibBasic image libBase :=
  hfull.toBasic

/-- `climbFromProofSub` decoded slices (`0..37`). -/
def climbAndiInstr : Instr := .ANDI .x7 .x20 1#12
def climbBeqInstr : Instr := .BEQ .x7 .x0 0x48#13
def climbJalInstr : Instr := .JAL .x0 0x24#21

def climbTailPreInstrs : List Instr :=
  [ .ADDI .x25 .x25 0x20#12
  , .SRLI .x20 .x20 1#6
  , .ADDI .x29 .x29 0xfff#12
  ]

def climbBneInstr : Instr := .BNE .x29 .x0 0x1f70#13

def climbAllInstrs : List Instr :=
  [climbAndiInstr, climbBeqInstr] ++
  copyDigestInstrs .x21 .x21 0 32 ++
  copyDigestInstrs .x25 .x21 0 0 ++
  [climbJalInstr] ++
  copyDigestInstrs .x25 .x21 0 32 ++
  compressScratchInstrs ++
  climbTailPreInstrs ++
  [climbBneInstr, bfpRetInstr]

set_option maxRecDepth 65536 in
private theorem climb_all_slice :
    climbProofInstrs = climbAllInstrs := by decide

private theorem climbAllInstrs_len : climbAllInstrs.length = 38 := by decide

private theorem hasSlice_climb {image : Image} {climbBase : Nat}
    (hcl : HasClimbProof image climbBase) (off : Nat) (sub : List Instr)
    (hbound : off + sub.length ≤ 38)
    (hmatch : (climbAllInstrs.drop off).take sub.length = sub) :
    HasSlice image (climbBase + off) sub := by
  have h1 : HasSlice image climbBase climbAllInstrs := by
    simpa [HasClimbProof, climb_all_slice] using hcl
  exact hasSlice_extract h1 off (by rw [climbAllInstrs_len]; omega) hmatch

-- Sign-extension constants
private theorem se21_bfp1 : signExtend21 0x1ffc44#21 = -BitVec.ofNat 64 (4 * 239) := by decide
private theorem se21_bfp2 : signExtend21 0x1ffbb0#21 = -BitVec.ofNat 64 (4 * 276) := by decide
private theorem se21_fv : signExtend21 0x1ffae8#21 = -BitVec.ofNat 64 (4 * 326) := by decide
private theorem se13_fv : signExtend13 0x1f44#13 = -BitVec.ofNat 64 (4 * 47) := by decide
private theorem se13_eq : signExtend13 0x18#13 = BitVec.ofNat 64 (4 * 6) := by decide
private theorem se13_clBeq : signExtend13 0x48#13 = BitVec.ofNat 64 (4 * 18) := by decide
private theorem se21_clJal : signExtend21 0x24#21 = BitVec.ofNat 64 (4 * 9) := by decide
private theorem se13_clBne : signExtend13 0x1f70#13 = -BitVec.ofNat 64 (4 * 36) := by decide
private theorem se12_neg1 : signExtend12 0xfff#12 = -1#64 := by decide

-- Linear block predicates
private theorem bfpSave_lin : ∀ ins ∈ bfpSaveInstrs, IsLinearOneCycle ins = true := by decide
private theorem bfpTwPrep_lin : ∀ ins ∈ bfpTwPrepInstrs, IsLinearOneCycle ins = true := by decide
private theorem bfpMul2Prep_lin : ∀ ins ∈ bfpMul2PrepInstrs, IsLinearOneCycle ins = true := by decide
private theorem fvSave_lin : ∀ ins ∈ fvSaveInstrs, IsLinearOneCycle ins = true := by decide
private theorem fvPtr_lin : ∀ ins ∈ fvPtrInstrs, IsLinearOneCycle ins = true := by decide
private theorem fvMulPrep_lin : ∀ ins ∈ fvMulPrepInstrs, IsLinearOneCycle ins = true := by decide
private theorem fvPostMul_lin : ∀ ins ∈ fvPostMulInstrs, IsLinearOneCycle ins = true := by decide
private theorem fvTailPre_lin : ∀ ins ∈ fvTailPreInstrs, IsLinearOneCycle ins = true := by decide
private theorem eqPre_lin : ∀ ins ∈ eqPreInstrs, IsLinearOneCycle ins = true := by decide
private theorem eqCross_lin : ∀ ins ∈ eqCrossInstrs, IsLinearOneCycle ins = true := by decide
private theorem climbTailPre_lin : ∀ ins ∈ climbTailPreInstrs, IsLinearOneCycle ins = true := by decide

private theorem bfTwiddleNat_lt_64 (j x : Nat) (hj : j < 4) (hx : x < bfCodeLen (j + 1)) :
    bfTwiddleNat j x < 2 ^ 64 := by
  have h17 : bfTwiddleNat j x < 2 ^ 17 := by
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj4 with rfl | rfl | rfl | rfl <;>
    · revert x hx; decide
  exact lt_trans h17 (by decide)

private theorem twiddle_load_eq (image : Image) (s : MachineState) (j x : Nat)
    (hj : j < 4) (hx : x < bfCodeLen (j + 1)) (htw : HasTwiddles image s) :
    s.getMem (BitVec.ofNat 64 (dataBase image + ((512 - 16 * bfCodeLen (j + 1)) + 8 * x))) =
      BitVec.ofNat 64 (bfTwiddleNat j x) := by
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj4 with rfl | rfl | rfl | rfl
  · have hx' : x < 32 := hx
    have h1 := htw.2 x (by omega)
    have h2 : (512 - 16 * bfCodeLen 1) + 8 * x = 8 * x := by
      change (512 - 16 * 32) + 8 * x = 8 * x; omega
    rw [h2, h1, twiddleTable_eq_bfTwiddleNat.1 x hx']
  · have hx' : x < 16 := hx
    have h1 := htw.2 (32 + x) (by omega)
    have h2 : (512 - 16 * bfCodeLen 2) + 8 * x = 8 * (32 + x) := by
      change (512 - 16 * 16) + 8 * x = 8 * (32 + x); omega
    rw [h2, h1, twiddleTable_eq_bfTwiddleNat.2.1 x hx']
  · have hx' : x < 8 := hx
    have h1 := htw.2 (48 + x) (by omega)
    have h2 : (512 - 16 * bfCodeLen 3) + 8 * x = 8 * (48 + x) := by
      change (512 - 16 * 8) + 8 * x = 8 * (48 + x); omega
    rw [h2, h1, twiddleTable_eq_bfTwiddleNat.2.2.1 x hx']
  · have hx' : x < 4 := hx
    have h1 := htw.2 (56 + x) (by omega)
    have h2 : (512 - 16 * bfCodeLen 4) + 8 * x = 8 * (56 + x) := by
      change (512 - 16 * 4) + 8 * x = 8 * (56 + x); omega
    rw [h2, h1, twiddleTable_eq_bfTwiddleNat.2.2.2 x hx']

/-! ## Section 1: `bfFoldPairSub` (`libBase + 210..295`, `12,954` cycles) -/

/-- Exact cycle count of `bfFoldPairSub`. -/
def bfFoldPairStepCount : Nat := 12954

/-- Memory addresses clobbered by `bfFoldPairSub` inside `scratchState`. -/
def BfFoldPairScratch (w : Word) : Prop :=
  (scratchState + offTmpA ≤ w.toNat ∧ w.toNat < scratchState + offTmpC + 32) ∨
  w = BitVec.ofNat 64 (scratchState + offSavedRA) ∨
  w = BitVec.ofNat 64 (scratchState + offSavedRA2) ∨
  w = BitVec.ofNat 64 (scratchState + offSavedL) ∨
  w = BitVec.ofNat 64 (scratchState + offSavedR) ∨
  (scratchState + offTmpE ≤ w.toNat ∧ w.toNat < scratchState + offTmpE + 32)

/-- Address `addr` (32-byte digest) does not overlap `BfFoldPairScratch`. -/
def DisjFromBfpScratch (addr : Nat) : Prop :=
  ∀ k < 4, ¬ BfFoldPairScratch (BitVec.ofNat 64 (addr + 8 * k))

private theorem disjFromBfpScratch_sep (addr off : Nat)
    (hA : addr % 8 = 0) (hB : addr + 32 ≤ MEMORY_BYTES)
    (hdisj : DisjFromBfpScratch addr)
    (hoff : off = offTmpA ∨ off = offTmpB ∨ off = offTmpC ∨ off = offTmpE) :
    addr + 32 ≤ scratchState + off ∨ scratchState + off + 32 ≤ addr := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  by_contra h
  push_neg at h
  have hmod : (scratchState + off) % 8 = 0 := by
    rcases hoff with rfl | rfl | rfl | rfl
    · unfold scratchState offTmpA; omega
    · unfold scratchState offTmpB; omega
    · unfold scratchState offTmpC; omega
    · unfold scratchState offTmpE; omega
  have h0 : ∃ k < 4, scratchState + off ≤ addr + 8 * k ∧ addr + 8 * k < scratchState + off + 32 := by
    by_cases hle : scratchState + off ≤ addr
    · exact ⟨0, by omega, hle, by omega⟩
    · exact ⟨(scratchState + off - addr) / 8, by omega, by omega, by omega⟩
  rcases h0 with ⟨k, hk, h1, h2⟩
  have hw : (BitVec.ofNat 64 (addr + 8 * k)).toNat = addr + 8 * k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply hdisj k hk
  rcases hoff with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨by rw [hw]; exact h1, by rw [hw]; dsimp only [scratchState, offTmpA, offTmpC] at h2 ⊢; omega⟩
  · exact Or.inl ⟨by rw [hw]; dsimp only [scratchState, offTmpA, offTmpB] at h1 ⊢; omega,
                  by rw [hw]; dsimp only [scratchState, offTmpB, offTmpC] at h2 ⊢; omega⟩
  · exact Or.inl ⟨by rw [hw]; dsimp only [scratchState, offTmpA, offTmpC] at h1 ⊢; omega,
                  by rw [hw]; exact h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hw]; exact h1, by rw [hw]; exact h2⟩))))

private theorem disjFromBfpScratch_of_lt_tmpA (addr : Nat)
    (hhi : addr + 32 ≤ scratchState + offTmpA) : DisjFromBfpScratch addr := by
  intro k hk hsc
  dsimp only [scratchState, offTmpA] at hhi
  have hlt : addr + 8 * k < 2 ^ 64 := by omega
  have hw : (BitVec.ofNat 64 (addr + 8 * k)).toNat = addr + 8 * k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rcases hsc with ⟨h1, _⟩ | heq | heq | heq | heq | ⟨h1, _⟩
  · rw [hw] at h1; dsimp only [scratchState, offTmpA] at h1; omega
  · have := congrArg BitVec.toNat heq
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
    dsimp only [scratchState, offSavedRA] at this; omega
  · have := congrArg BitVec.toNat heq
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
    dsimp only [scratchState, offSavedRA2] at this; omega
  · have := congrArg BitVec.toNat heq
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
    dsimp only [scratchState, offSavedL] at this; omega
  · have := congrArg BitVec.toNat heq
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
    dsimp only [scratchState, offSavedR] at this; omega
  · rw [hw] at h1; dsimp only [scratchState, offTmpE] at h1; omega

theorem disjFromBfpScratch_of_ge_end (addr : Nat)
    (hlo : scratchState + offTmpE + 32 ≤ addr) (hhi : addr + 32 ≤ MEMORY_BYTES) :
    DisjFromBfpScratch addr := by
  intro k hk hsc
  dsimp only [scratchState, offTmpE] at hlo
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hlt : addr + 8 * k < 2 ^ 64 := by omega
  have hw : (BitVec.ofNat 64 (addr + 8 * k)).toNat = addr + 8 * k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rcases hsc with ⟨_, h2⟩ | heq | heq | heq | heq | ⟨_, h2⟩
  · rw [hw] at h2; dsimp only [scratchState, offTmpC] at h2; omega
  · have := congrArg BitVec.toNat heq
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
    dsimp only [scratchState, offSavedRA] at this; omega
  · have := congrArg BitVec.toNat heq
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
    dsimp only [scratchState, offSavedRA2] at this; omega
  · have := congrArg BitVec.toNat heq
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
    dsimp only [scratchState, offSavedL] at this; omega
  · have := congrArg BitVec.toNat heq
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
    dsimp only [scratchState, offSavedR] at this; omega
  · rw [hw] at h2; dsimp only [scratchState, offTmpE] at h2; omega

theorem disjFromBfpScratch_of_between (addr : Nat)
    (hlo : scratchState + offSavedR + 8 ≤ addr) (hhi : addr + 32 ≤ scratchState + offTmpE) :
    DisjFromBfpScratch addr := by
  intro k hk hsc
  dsimp only [scratchState, offSavedR, offTmpE] at hlo hhi
  have hlt : addr + 8 * k < 2 ^ 64 := by omega
  have hw : (BitVec.ofNat 64 (addr + 8 * k)).toNat = addr + 8 * k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rcases hsc with ⟨_, h2⟩ | heq | heq | heq | heq | ⟨h1, _⟩
  · rw [hw] at h2; dsimp only [scratchState, offTmpC] at h2; omega
  · have := congrArg BitVec.toNat heq
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
    dsimp only [scratchState, offSavedRA] at this; omega
  · have := congrArg BitVec.toNat heq
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
    dsimp only [scratchState, offSavedRA2] at this; omega
  · have := congrArg BitVec.toNat heq
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
    dsimp only [scratchState, offSavedL] at this; omega
  · have := congrArg BitVec.toNat heq
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
    dsimp only [scratchState, offSavedR] at this; omega
  · rw [hw] at h1; dsimp only [scratchState, offTmpE] at h1; omega

set_option maxHeartbeats 400000 in
/-- Part 1 of `bfFoldPairSub` (`libBase + 210..239` + first `gfMulSub`, `6464` cycles):
saves callee pointers, computes `tmpB = L + R`, `tmpA = tw`, `tmpC = (L + R) * tw`. -/
private theorem execute_bfFoldPair_part1 (image : Image) (libBase j x Laddr Raddr rAddr outAddr retIdx : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hfull : HasVcrLibFull image libBase)
    (hdbA : dataBase image % 8 = 0) (hdbB : dataBase image + 480 ≤ MEMORY_BYTES)
    (hdbDisj : scratchState + 2048 ≤ dataBase image)
    (hj : j < 4) (hx : x < bfCodeLen (j + 1))
    (htw : HasTwiddles image s)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 210)))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 Laddr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 Raddr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 rAddr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 outAddr)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 ((512 - 16 * bfCodeLen (j + 1)) + 8 * x))
    (hLA : Laddr % 8 = 0) (hLB : Laddr + 32 ≤ MEMORY_BYTES) (hLdisj : DisjFromBfpScratch Laddr)
    (hRA : Raddr % 8 = 0) (hRB : Raddr + 32 ≤ MEMORY_BYTES) (hRdisj : DisjFromBfpScratch Raddr) :
    let L : GF256 := ⟨readDigest s Laddr⟩
    let R : GF256 := ⟨readDigest s Raddr⟩
    ∃ s4 : MachineState,
      s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 240)) ∧
      s4.getReg .x3 = BitVec.ofNat 64 scratchState ∧
      readDigest s4 (scratchState + offTmpB) = (L + R).bits ∧
      readDigest s4 (scratchState + offTmpC) = (bfTwiddle j x * (L + R)).bits ∧
      s4.getMem (BitVec.ofNat 64 (scratchState + offSavedRA)) = BitVec.ofNat 64 (0x1000 + 4 * retIdx) ∧
      s4.getMem (BitVec.ofNat 64 (scratchState + offSavedRA2)) = BitVec.ofNat 64 outAddr ∧
      s4.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) = BitVec.ofNat 64 Laddr ∧
      s4.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) = BitVec.ofNat 64 rAddr ∧
      (∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
        reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        s4.getReg reg = s.getReg reg) ∧
      (∀ w : Word, ¬ BfFoldPairScratch w → s4.getMem w = s.getMem w) ∧
      execute image 6464 s allowCoins = pure ⟨.unfinished, s4, 6464, 0⟩ := by
  dsimp only
  set half := bfCodeLen (j + 1)
  have hhalf_range : 4 ≤ half ∧ half ≤ 32 := by
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj4 with rfl | rfl | rfl | rfl <;> change 4 ≤ bfCodeLen _ ∧ bfCodeLen _ ≤ 32 <;> decide
  set twOff := (512 - 16 * half) + 8 * x
  have htwOff_lt : twOff + 8 ≤ 480 := by omega
  have htwOff_al : twOff % 8 = 0 := by omega
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hsave_sl : HasSlice image (libBase + 210) bfpSaveInstrs :=
    hasSlice_fullExtra hfull 0 _ (by decide) (by decide)
  have hxor1_sl : HasSlice image (libBase + 214) (xorDigestInstrs .x10 .x11 .x3 0 0 offTmpB) :=
    hasSlice_fullExtra hfull 4 _ (by decide) (by decide)
  have htwp_sl : HasSlice image (libBase + 230) bfpTwPrepInstrs :=
    hasSlice_fullExtra hfull 20 _ (by decide) (by decide)
  have hjal1_sl : HasSlice image (libBase + 239) [bfpJal1Instr] :=
    hasSlice_fullExtra hfull 29 _ (by decide) (by decide)
  -- 1. Save 4 words (4 steps)
  have hsave_mem : ∀ k (hk : k < bfpSaveInstrs.length),
      memoryArgumentsValid ((bfpSaveInstrs.take k).foldl execInstrBr s) bfpSaveInstrs[k] = true := by
    intro k hk
    have hk4 : k < 4 := by simpa [bfpSaveInstrs] using hk
    interval_cases k
    · exact memValid_sd s .x3 .x1 0x300 scratchState (by omega) hx3
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
    · apply memValid_sd _ .x3 .x10 0x370 scratchState (by omega) _
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      simp only [bfpSaveInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hx3]
    · apply memValid_sd _ .x3 .x12 0x378 scratchState (by omega) _
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      simp only [bfpSaveInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hx3]
    · apply memValid_sd _ .x3 .x13 0x368 scratchState (by omega) _
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      simp only [bfpSaveInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hx3]
  have h4 := execute_linear_block image (libBase + 210) bfpSaveInstrs s allowCoins hsave_sl hpc
    bfpSave_lin hsave_mem
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = bfpSaveInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [← hs1_def] at h4
  change execute image 4 s allowCoins = pure ⟨.unfinished, s1, 4, 0⟩ at h4
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 214)) := by
    simp only [hs1_def, bfpSaveInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_reg : ∀ reg : Reg, s1.getReg reg = s.getReg reg := by
    intro reg
    simp only [hs1_def, bfpSaveInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setMem']
  have hs1_mem_eq : ∀ w : Word, s1.getMem w =
      ((((s.setMem (BitVec.ofNat 64 (scratchState + offSavedRA)) (BitVec.ofNat 64 (0x1000 + 4 * retIdx))).setMem
          (BitVec.ofNat 64 (scratchState + offSavedL)) (BitVec.ofNat 64 Laddr)).setMem
          (BitVec.ofNat 64 (scratchState + offSavedR)) (BitVec.ofNat 64 rAddr)).setMem
          (BitVec.ofNat 64 (scratchState + offSavedRA2)) (BitVec.ofNat 64 outAddr)).getMem w := by
    intro w
    simp only [hs1_def, bfpSaveInstrs, List.foldl, execInstrBr, getMem_setPC', getReg_setPC',
      getReg_setMem', hx1, hx3, hx10, hx12, hx13,
      signExtend12_ofNat_lt 0x300 (by omega), signExtend12_ofNat_lt 0x370 (by omega),
      signExtend12_ofNat_lt 0x378 (by omega), signExtend12_ofNat_lt 0x368 (by omega)]
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    rfl
  have hs1_mem_out : ∀ w : Word, ¬ BfFoldPairScratch w → s1.getMem w = s.getMem w := by
    intro w hnot
    rw [hs1_mem_eq w,
        getMem_setMem_ne' _ _ _ _ (fun h => hnot (Or.inr (Or.inr (Or.inl h)))),
        getMem_setMem_ne' _ _ _ _ (fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        getMem_setMem_ne' _ _ _ _ (fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        getMem_setMem_ne' _ _ _ _ (fun h => hnot (Or.inr (Or.inl h)))]
  have hs1_ra : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedRA)) = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
    rw [hs1_mem_eq,
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedRA; omega) (by unfold scratchState offSavedRA2; omega) (by unfold offSavedRA offSavedRA2; omega)),
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedRA; omega) (by unfold scratchState offSavedR; omega) (by unfold offSavedRA offSavedR; omega)),
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedRA; omega) (by unfold scratchState offSavedL; omega) (by unfold offSavedRA offSavedL; omega)),
        getMem_setMem_eq']
  have hs1_ra2 : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedRA2)) = BitVec.ofNat 64 outAddr := by
    rw [hs1_mem_eq, getMem_setMem_eq']
  have hs1_sL : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) = BitVec.ofNat 64 Laddr := by
    rw [hs1_mem_eq,
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedL; omega) (by unfold scratchState offSavedRA2; omega) (by unfold offSavedL offSavedRA2; omega)),
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedL; omega) (by unfold scratchState offSavedR; omega) (by unfold offSavedL offSavedR; omega)),
        getMem_setMem_eq']
  have hs1_sR : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) = BitVec.ofNat 64 rAddr := by
    rw [hs1_mem_eq,
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedR; omega) (by unfold scratchState offSavedRA2; omega) (by unfold offSavedR offSavedRA2; omega)),
        getMem_setMem_eq']
  -- 2. xorDigest: tmpB = L ^ R (16 steps)
  have hxor1 := exec_xorDigest image (libBase + 214) .x10 .x11 .x3 0 0 offTmpB
    Laddr Raddr scratchState s1 allowCoins hxor1_sl hs1_pc
    (by rw [hs1_reg, hx10]) (by rw [hs1_reg, hx11]) (by rw [hs1_reg, hx3])
    (by omega) (by omega) (by omega) (by omega)
    (by unfold scratchState offTmpB; omega) (by unfold scratchState offTmpB MEMORY_BYTES; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by unfold offTmpB; omega)
    (by omega) (by omega) (by unfold offTmpB; omega)
    (by have := disjFromBfpScratch_sep Laddr offTmpB hLA hLB hLdisj (Or.inr (Or.inl rfl)); omega)
    (by have := disjFromBfpScratch_sep Raddr offTmpB hRA hRB hRdisj (Or.inr (Or.inl rfl)); omega)
  obtain ⟨s2, hs2_pc, hs2_reg, hs2_mem_eq, h16⟩ := hxor1
  have hs2_tmpB : readDigest s2 (scratchState + offTmpB) = (⟨readDigest s Laddr⟩ + ⟨readDigest s Raddr⟩ : GF256).bits := by
    have hL1 : readDigest s1 Laddr = readDigest s Laddr :=
      readDigest_congr s1 s Laddr (fun k hk => hs1_mem_out _ (hLdisj k hk))
    have hR1 : readDigest s1 Raddr = readDigest s Raddr :=
      readDigest_congr s1 s Raddr (fun k hk => hs1_mem_out _ (hRdisj k hk))
    have hcongr : readDigest s2 (scratchState + offTmpB) =
        readDigest (setDigestWords s1 (scratchState + offTmpB) (readDigest s1 (Laddr + 0) ^^^ readDigest s1 (Raddr + 0))) (scratchState + offTmpB) :=
      readDigest_congr _ _ _ (fun k _ => hs2_mem_eq _)
    rw [hcongr, readDigest_setDigestWords_eq _ _ _ (by unfold scratchState offTmpB; omega),
        Nat.add_zero, Nat.add_zero, hL1, hR1]
    exact (GF256.add_bits _ _).symm
  have hs2_mem_outside_B : ∀ w : Word,
      (∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpB + 8 * k)) → s2.getMem w = s1.getMem w := by
    intro w hnotB
    rw [hs2_mem_eq w, setDigestWords_getMem_outside _ _ _ w hnotB]
  -- 3. Twiddle load + mul1 arg prep (9 steps)
  have hs2_x2 : s2.getReg .x2 = BitVec.ofNat 64 (dataBase image) := by
    rw [hs2_reg .x2 (by decide) (by decide), hs1_reg, htw.1]
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide), hs1_reg, hx3]
  have hs2_x20 : s2.getReg .x20 = BitVec.ofNat 64 twOff := by
    rw [hs2_reg .x20 (by decide) (by decide), hs1_reg, hx20]
  have htw_mem_s2 : s2.getMem (BitVec.ofNat 64 (dataBase image + twOff)) =
      BitVec.ofNat 64 (bfTwiddleNat j x) := by
    rw [hs2_mem_outside_B _ (fun k hk => bv_ofNat_ne_of_ne (by omega) (by unfold scratchState offTmpB; omega)
          (by unfold scratchState offTmpB at *; omega)),
        hs1_mem_out _ (by
          intro hsc
          have hw : (BitVec.ofNat 64 (dataBase image + twOff)).toNat = dataBase image + twOff := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rcases hsc with ⟨_, h2⟩ | heq | heq | heq | heq | ⟨_, h2⟩
          · rw [hw] at h2; unfold scratchState offTmpC at *; omega
          · have := congrArg BitVec.toNat heq; rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this; unfold scratchState offSavedRA at *; omega
          · have := congrArg BitVec.toNat heq; rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this; unfold scratchState offSavedRA2 at *; omega
          · have := congrArg BitVec.toNat heq; rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this; unfold scratchState offSavedL at *; omega
          · have := congrArg BitVec.toNat heq; rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this; unfold scratchState offSavedR at *; omega
          · rw [hw] at h2; unfold scratchState offTmpE at *; omega),
        twiddle_load_eq image s j x hj hx htw]
  have htwp_mem : ∀ k (hk : k < bfpTwPrepInstrs.length),
      memoryArgumentsValid ((bfpTwPrepInstrs.take k).foldl execInstrBr s2) bfpTwPrepInstrs[k] = true := by
    intro k hk
    have hk9 : k < 9 := by simpa [bfpTwPrepInstrs] using hk
    interval_cases k
    · rfl
    · apply memValid_ld _ .x6 .x6 0 (dataBase image + twOff) (by omega) _ (by omega) (by omega)
      simp only [bfpTwPrepInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        ne_eq, reduceCtorEq, not_false_eq_true, hs2_x2, hs2_x20]
      rw [← BitVec.ofNat_add]
    · apply memValid_sd _ .x3 .x6 0x180 scratchState (by omega) _
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      simp only [bfpTwPrepInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3]
    · apply memValid_sd _ .x3 .x0 0x188 scratchState (by omega) _
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      simp only [bfpTwPrepInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3]
    · apply memValid_sd _ .x3 .x0 0x190 scratchState (by omega) _
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      simp only [bfpTwPrepInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3]
    · apply memValid_sd _ .x3 .x0 0x198 scratchState (by omega) _
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      simp only [bfpTwPrepInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3]
    · rfl
    · rfl
    · rfl
  have h9 := execute_linear_block image (libBase + 230) bfpTwPrepInstrs s2 allowCoins htwp_sl hs2_pc
    bfpTwPrep_lin htwp_mem
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = bfpTwPrepInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
  rw [← hs3_def] at h9
  change execute image 9 s2 allowCoins = pure ⟨.unfinished, s3, 9, 0⟩ at h9
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 239)) := by
    simp only [hs3_def, bfpTwPrepInstrs, List.foldl, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 (scratchState + offTmpB) := by
    simp only [hs3_def, bfpTwPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3,
      signExtend12_ofNat_lt 0x1a0 (by omega)]
    rw [← BitVec.ofNat_add]; rfl
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 (scratchState + offTmpA) := by
    simp only [hs3_def, bfpTwPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3,
      signExtend12_ofNat_lt 0x180 (by omega)]
    rw [← BitVec.ofNat_add]; rfl
  have hs3_x12 : s3.getReg .x12 = BitVec.ofNat 64 (scratchState + offTmpC) := by
    simp only [hs3_def, bfpTwPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3,
      signExtend12_ofNat_lt 0x1c0 (by omega)]
    rw [← BitVec.ofNat_add]; rfl
  have hs3_reg : ∀ reg : Reg, reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
      s3.getReg reg = s2.getReg reg := by
    intro reg h6 h10 h11 h12
    simp only [hs3_def, bfpTwPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      getReg_setMem', ne_eq, h6, h10, h11, h12, not_false_eq_true]
  have hs3_mem_eq : ∀ w : Word, s3.getMem w =
      ((((s2.setMem (BitVec.ofNat 64 (scratchState + 0x180)) (BitVec.ofNat 64 (bfTwiddleNat j x))).setMem
          (BitVec.ofNat 64 (scratchState + 0x188)) 0#64).setMem
          (BitVec.ofNat 64 (scratchState + 0x190)) 0#64).setMem
          (BitVec.ofNat 64 (scratchState + 0x198)) 0#64).getMem w := by
    intro w
    simp only [hs3_def, bfpTwPrepInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
      getReg_setPC', getReg_setReg_eq', getReg_setReg_ne', getReg_setMem', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true, hs2_x2, hs2_x3, hs2_x20,
      signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero,
      signExtend12_ofNat_lt 0x180 (by omega), signExtend12_ofNat_lt 0x188 (by omega),
      signExtend12_ofNat_lt 0x190 (by omega), signExtend12_ofNat_lt 0x198 (by omega)]
    rw [← BitVec.ofNat_add, htw_mem_s2,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    rfl
  have hs3_mem_outside_A : ∀ w : Word,
      (∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpA + 8 * k)) → s3.getMem w = s2.getMem w := by
    intro w hA
    rw [hs3_mem_eq w,
        getMem_setMem_ne' _ _ _ _ (by simpa [offTmpA] using hA 3 (by omega)),
        getMem_setMem_ne' _ _ _ _ (by simpa [offTmpA] using hA 2 (by omega)),
        getMem_setMem_ne' _ _ _ _ (by simpa [offTmpA] using hA 1 (by omega)),
        getMem_setMem_ne' _ _ _ _ (by simpa [offTmpA] using hA 0 (by omega))]
  have hs3_tmpA : readDigest s3 (scratchState + offTmpA) = (bfTwiddle j x).bits := by
    have htwLt64 := bfTwiddleNat_lt_64 j x hj hx
    have hm0 : s3.getMem (BitVec.ofNat 64 (scratchState + offTmpA)) = BitVec.ofNat 64 (bfTwiddleNat j x) := by
      rw [hs3_mem_eq,
          getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState; omega) (by unfold offTmpA; omega)),
          getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState; omega) (by unfold offTmpA; omega)),
          getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState; omega) (by unfold offTmpA; omega))]
      rw [show scratchState + offTmpA = scratchState + 0x180 by unfold scratchState offTmpA; rfl, getMem_setMem_eq']
    have hm1 : s3.getMem (BitVec.ofNat 64 (scratchState + offTmpA + 8)) = 0#64 := by
      rw [hs3_mem_eq,
          getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState; omega) (by unfold offTmpA; omega)),
          getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState; omega) (by unfold offTmpA; omega))]
      rw [show scratchState + offTmpA + 8 = scratchState + 0x188 by unfold scratchState offTmpA; rfl, getMem_setMem_eq']
    have hm2 : s3.getMem (BitVec.ofNat 64 (scratchState + offTmpA + 16)) = 0#64 := by
      rw [hs3_mem_eq,
          getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState; omega) (by unfold offTmpA; omega))]
      rw [show scratchState + offTmpA + 16 = scratchState + 0x190 by unfold scratchState offTmpA; rfl, getMem_setMem_eq']
    have hm3 : s3.getMem (BitVec.ofNat 64 (scratchState + offTmpA + 24)) = 0#64 := by
      rw [hs3_mem_eq]
      rw [show scratchState + offTmpA + 24 = scratchState + 0x198 by unfold scratchState offTmpA; rfl, getMem_setMem_eq']
    unfold readDigest bfTwiddle gfOfNat
    rw [hm0, hm1, hm2, hm3]
    exact wordsToDigest_ofNat_lt64 (bfTwiddleNat j x) htwLt64
  -- 4. JAL x1 → gfMulSub (1 step) + gfMulSub (6434 steps)
  have hfetch_j1 : fetch image s3 = some (.base bfpJal1Instr) :=
    fetch_of_hasSlice hjal1_sl s3 0 (by decide) (by simpa [Nat.add_zero] using hs3_pc)
  have hj1 := execute_step_base image s3 allowCoins bfpJal1Instr hfetch_j1 rfl rfl
  obtain ⟨sj1, hsj1_def⟩ : ∃ sj1, sj1 = execInstrBr s3 bfpJal1Instr := ⟨_, rfl⟩
  have hsj1_eq : sj1 = (s3.setReg .x1 (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 240)))).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * libBase)) := by
    rw [hsj1_def]; simp only [bfpJal1Instr, execInstrBr, hs3_pc, pc_add_four, se21_bfp1]
    rw [pc_sub_4k (libBase + 239) 239 (by omega)]
    simp [show libBase + 239 - 239 = libBase by omega]
  have hgf1 := execute_gfMulSub image libBase (scratchState + offTmpB) (scratchState + offTmpA)
    (scratchState + offTmpC) (libBase + 240) sj1 allowCoins (fullExtra_hasBasic hfull)
    (by rw [hsj1_eq, setPC_pc'])
    (by rw [hsj1_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true])
    (by have := hfull.1; have := hfull.2.1; omega)
    (by rw [hsj1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs3_x10])
    (by rw [hsj1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs3_x11])
    (by rw [hsj1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs3_x12])
    (by unfold scratchState offTmpB; omega) (by unfold scratchState offTmpB MEMORY_BYTES; omega)
    (by unfold scratchState offTmpA; omega) (by unfold scratchState offTmpA MEMORY_BYTES; omega)
    (by unfold scratchState offTmpC; omega) (by unfold scratchState offTmpC MEMORY_BYTES; omega)
  rcases hgf1 with ⟨s4, hs4_post, hs4_ex⟩
  have hs3_tmpB : readDigest s3 (scratchState + offTmpB) = (⟨readDigest s Laddr⟩ + ⟨readDigest s Raddr⟩ : GF256).bits := by
    rw [readDigest_congr s3 s2 _ (fun k hk => hs3_mem_outside_A _ (fun l hl =>
      bv_ofNat_ne_of_ne (by unfold scratchState offTmpB; omega) (by unfold scratchState offTmpA; omega)
        (by unfold offTmpA offTmpB; omega))), hs2_tmpB]
  have hs4_tmpB : readDigest s4 (scratchState + offTmpB) = (⟨readDigest s Laddr⟩ + ⟨readDigest s Raddr⟩ : GF256).bits := by
    rw [readDigest_congr s4 sj1 _ (fun k hk => hs4_post.mem_pres _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpB; omega)]
      unfold scratchState offTmpB offTmpC; omega))]
    rw [readDigest_congr sj1 s3 _ (fun k _ => by rw [hsj1_eq, getMem_setPC', getMem_setReg']), hs3_tmpB]
  have hs4_tmpC : readDigest s4 (scratchState + offTmpC) =
      (bfTwiddle j x * (⟨readDigest s Laddr⟩ + ⟨readDigest s Raddr⟩)).bits := by
    have h1 := hs4_post.digest_eq
    rw [readDigest_congr sj1 s3 _ (fun k _ => by rw [hsj1_eq, getMem_setPC', getMem_setReg']),
        readDigest_congr sj1 s3 _ (fun k _ => by rw [hsj1_eq, getMem_setPC', getMem_setReg']),
        hs3_tmpB, hs3_tmpA] at h1
    rw [h1, mul_comm]
  have hs4_mem_s1 : ∀ w : Word,
      (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpC + 32 ≤ w.toNat) →
      s4.getMem w = s1.getMem w := by
    intro w hnot
    have hnotC : w.toNat < scratchState + offTmpC ∨ scratchState + offTmpC + 32 ≤ w.toNat := by
      dsimp only [scratchState, offTmpA, offTmpC] at hnot ⊢; omega
    have hnotA : ∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpA + 8 * k) := by
      intro k hk heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpA; omega)] at this
      dsimp only [scratchState, offTmpA, offTmpC] at hnot this; omega
    have hnotB : ∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpB + 8 * k) := by
      intro k hk heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpB; omega)] at this
      dsimp only [scratchState, offTmpA, offTmpB, offTmpC] at hnot this; omega
    rw [hs4_post.mem_pres w hnotC, hsj1_eq, getMem_setPC', getMem_setReg',
        hs3_mem_outside_A w hnotA, hs2_mem_outside_B w hnotB]
  have hs4_reg : ∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
      reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
      reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
      s4.getReg reg = s.getReg reg := by
    intro reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31
    rw [hs4_post.reg_pres reg h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
        hsj1_eq, getReg_setPC', getReg_setReg_ne' _ _ h1,
        hs3_reg reg h6 h10 h11 h12, hs2_reg reg h6 h7, hs1_reg reg]
  refine ⟨s4, hs4_post.pc_eq,
    by rw [hs4_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hx3],
    hs4_tmpB, hs4_tmpC,
    by rw [hs4_mem_s1 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)]; unfold scratchState offTmpA offTmpC offSavedRA; omega), hs1_ra],
    by rw [hs4_mem_s1 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)]; unfold scratchState offTmpA offTmpC offSavedRA2; omega), hs1_ra2],
    by rw [hs4_mem_s1 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)]; unfold scratchState offTmpA offTmpC offSavedL; omega), hs1_sL],
    by rw [hs4_mem_s1 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)]; unfold scratchState offTmpA offTmpC offSavedR; omega), hs1_sR],
    hs4_reg,
    fun w hnot => by
      rw [hs4_mem_s1 w (by
        by_contra h
        push_neg at h
        exact hnot (Or.inl h)), hs1_mem_out w hnot],
    ?_⟩
  rw [show (6464 : Nat) = 4 + (16 + (9 + (1 + gfMulStepCount))) by unfold gfMulStepCount; omega,
      execute_compose_pure h4, execute_compose_pure h16, execute_compose_pure h9,
      execute_compose_pure hj1, ← hsj1_def]
  simp only [instructionCycles, bfpJal1Instr]
  rw [hs4_ex]
  simp only [pure_bind, Execution.charge]

set_option maxHeartbeats 400000 in
/-- Part 2 of `bfFoldPairSub` (`libBase + 240..276` + second `gfMulSub`, `6471` cycles):
computes `tmpA = p0 = L + tw * (L + R)`, `tmpE = p0 + p1`, `tmpC = r * (p0 + p1)`. -/
private theorem execute_bfFoldPair_part2 (image : Image) (libBase j x Laddr Raddr rAddr outAddr retIdx : Nat)
    (s4 : MachineState) (allowCoins : Bool)
    (hfull : HasVcrLibFull image libBase)
    (L R r : GF256)
    (hpc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 240)))
    (hx3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState)
    (htmpB : readDigest s4 (scratchState + offTmpB) = (L + R).bits)
    (htmpC : readDigest s4 (scratchState + offTmpC) = (bfTwiddle j x * (L + R)).bits)
    (hLval : readDigest s4 Laddr = L.bits)
    (hrval : readDigest s4 rAddr = r.bits)
    (hSavedRA : s4.getMem (BitVec.ofNat 64 (scratchState + offSavedRA)) = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hSavedRA2 : s4.getMem (BitVec.ofNat 64 (scratchState + offSavedRA2)) = BitVec.ofNat 64 outAddr)
    (hSavedL : s4.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) = BitVec.ofNat 64 Laddr)
    (hSavedR : s4.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) = BitVec.ofNat 64 rAddr)
    (hLA : Laddr % 8 = 0) (hLB : Laddr + 32 ≤ MEMORY_BYTES) (hLdisj : DisjFromBfpScratch Laddr)
    (hrA : rAddr % 8 = 0) (hrB : rAddr + 32 ≤ MEMORY_BYTES) (hrDisj : DisjFromBfpScratch rAddr) :
    let p1 := L + R
    let p0 := L + bfTwiddle j x * p1
    ∃ s9 : MachineState,
      s9.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 277)) ∧
      s9.getReg .x3 = BitVec.ofNat 64 scratchState ∧
      readDigest s9 (scratchState + offTmpA) = p0.bits ∧
      readDigest s9 (scratchState + offTmpC) = (r * (p0 + p1)).bits ∧
      s9.getMem (BitVec.ofNat 64 (scratchState + offSavedRA)) = BitVec.ofNat 64 (0x1000 + 4 * retIdx) ∧
      s9.getMem (BitVec.ofNat 64 (scratchState + offSavedRA2)) = BitVec.ofNat 64 outAddr ∧
      (∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
        reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        s9.getReg reg = s4.getReg reg) ∧
      (∀ w : Word, ¬ BfFoldPairScratch w → s9.getMem w = s4.getMem w) ∧
      execute image 6471 s4 allowCoins = pure ⟨.unfinished, s9, 6471, 0⟩ := by
  dsimp only
  set p1 : GF256 := L + R
  set p0 : GF256 := L + bfTwiddle j x * p1
  have hldL_sl : HasSlice image (libBase + 240) [bfpLdLInstr] :=
    hasSlice_fullExtra hfull 30 _ (by decide) (by decide)
  have hxor2_sl : HasSlice image (libBase + 241) (xorDigestInstrs .x10 .x3 .x3 0 offTmpC offTmpA) :=
    hasSlice_fullExtra hfull 31 _ (by decide) (by decide)
  have hxor3_sl : HasSlice image (libBase + 257) (xorDigestInstrs .x3 .x3 .x3 offTmpA offTmpB offTmpE) :=
    hasSlice_fullExtra hfull 47 _ (by decide) (by decide)
  have hm2p_sl : HasSlice image (libBase + 273) bfpMul2PrepInstrs :=
    hasSlice_fullExtra hfull 63 _ (by decide) (by decide)
  have hjal2_sl : HasSlice image (libBase + 276) [bfpJal2Instr] :=
    hasSlice_fullExtra hfull 66 _ (by decide) (by decide)
  -- 1. LD x10 x3 0x370 (1 step)
  have hfetch_ldL : fetch image s4 = some (.base bfpLdLInstr) :=
    fetch_of_hasSlice hldL_sl s4 0 (by decide) (by simpa [Nat.add_zero] using hpc)
  have hldL := execute_step_base image s4 allowCoins bfpLdLInstr hfetch_ldL rfl
    (memValid_ld s4 .x10 .x3 0x370 scratchState (by omega) hx3
      (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega))
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = execInstrBr s4 bfpLdLInstr := ⟨_, rfl⟩
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 241)) := by
    rw [hs5_def]; simp only [bfpLdLInstr, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs5_x10 : s5.getReg .x10 = BitVec.ofNat 64 Laddr := by
    rw [hs5_def]; simp only [bfpLdLInstr, execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x370 (by omega)]
    rw [← BitVec.ofNat_add]; exact hSavedL
  have hs5_reg : ∀ reg : Reg, reg ≠ .x10 → s5.getReg reg = s4.getReg reg := by
    intro reg h10
    rw [hs5_def]; simp only [bfpLdLInstr, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h10, not_false_eq_true]
  have hs5_mem : s5.mem = s4.mem := by
    rw [hs5_def]; simp only [bfpLdLInstr, execInstrBr, setPC_mem, setReg_mem]
  -- 2. xorDigest: tmpA = L ^ tmpC = p0 (16 steps)
  have hxor2 := exec_xorDigest image (libBase + 241) .x10 .x3 .x3 0 offTmpC offTmpA
    Laddr scratchState scratchState s5 allowCoins hxor2_sl hs5_pc hs5_x10
    (by rw [hs5_reg .x3 (by decide), hx3]) (by rw [hs5_reg .x3 (by decide), hx3])
    (by omega) (by omega)
    (by unfold scratchState offTmpC; omega) (by unfold scratchState offTmpC MEMORY_BYTES; omega)
    (by unfold scratchState offTmpA; omega) (by unfold scratchState offTmpA MEMORY_BYTES; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by unfold offTmpC; omega) (by unfold offTmpA; omega)
    (by omega) (by unfold offTmpC; omega) (by unfold offTmpA; omega)
    (by have := disjFromBfpScratch_sep Laddr offTmpA hLA hLB hLdisj (Or.inl rfl); omega)
    (by unfold scratchState offTmpA offTmpC; omega)
  obtain ⟨s6, hs6_pc, hs6_reg, hs6_mem_eq, h16a⟩ := hxor2
  have hs6_tmpA : readDigest s6 (scratchState + offTmpA) = p0.bits := by
    have hcongr : readDigest s6 (scratchState + offTmpA) =
        readDigest (setDigestWords s5 (scratchState + offTmpA) (readDigest s5 (Laddr + 0) ^^^ readDigest s5 (scratchState + offTmpC))) (scratchState + offTmpA) :=
      readDigest_congr _ _ _ (fun k _ => hs6_mem_eq _)
    rw [hcongr, readDigest_setDigestWords_eq _ _ _ (by unfold scratchState offTmpA; omega), Nat.add_zero]
    have h5L : readDigest s5 Laddr = L.bits := by
      rw [readDigest_congr s5 s4 _ (fun k _ => by simp only [MachineState.getMem, hs5_mem]), hLval]
    have h5C : readDigest s5 (scratchState + offTmpC) = (bfTwiddle j x * p1).bits := by
      rw [readDigest_congr s5 s4 _ (fun k _ => by simp only [MachineState.getMem, hs5_mem]), htmpC]
    rw [h5L, h5C]; exact (GF256.add_bits _ _).symm
  have hs6_mem_outA : ∀ w : Word,
      (∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpA + 8 * k)) → s6.getMem w = s4.getMem w := by
    intro w hnotA
    rw [hs6_mem_eq w, setDigestWords_getMem_outside _ _ _ w hnotA]
    simp only [MachineState.getMem, hs5_mem]
  -- 3. xorDigest: tmpE = tmpA ^ tmpB = p0 + p1 (16 steps)
  have hs6_x3 : s6.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs6_reg .x3 (by decide) (by decide), hs5_reg .x3 (by decide), hx3]
  have hxor3 := exec_xorDigest image (libBase + 257) .x3 .x3 .x3 offTmpA offTmpB offTmpE
    scratchState scratchState scratchState s6 allowCoins hxor3_sl hs6_pc hs6_x3 hs6_x3 hs6_x3
    (by unfold scratchState offTmpA; omega) (by unfold scratchState offTmpA MEMORY_BYTES; omega)
    (by unfold scratchState offTmpB; omega) (by unfold scratchState offTmpB MEMORY_BYTES; omega)
    (by unfold scratchState offTmpE; omega) (by unfold scratchState offTmpE MEMORY_BYTES; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold offTmpA; omega) (by unfold offTmpB; omega) (by unfold offTmpE; omega)
    (by unfold offTmpA; omega) (by unfold offTmpB; omega) (by unfold offTmpE; omega)
    (by unfold scratchState offTmpA offTmpE; omega)
    (by unfold scratchState offTmpB offTmpE; omega)
  obtain ⟨s7, hs7_pc, hs7_reg, hs7_mem_eq, h16b⟩ := hxor3
  have hs7_tmpE : readDigest s7 (scratchState + offTmpE) = (p0 + p1).bits := by
    have hcongr : readDigest s7 (scratchState + offTmpE) =
        readDigest (setDigestWords s6 (scratchState + offTmpE) (readDigest s6 (scratchState + offTmpA) ^^^ readDigest s6 (scratchState + offTmpB))) (scratchState + offTmpE) :=
      readDigest_congr _ _ _ (fun k _ => hs7_mem_eq _)
    rw [hcongr, readDigest_setDigestWords_eq _ _ _ (by unfold scratchState offTmpE; omega), hs6_tmpA]
    have h6B : readDigest s6 (scratchState + offTmpB) = p1.bits := by
      rw [readDigest_congr s6 s4 _ (fun k hk => hs6_mem_outA _ (fun l hl =>
        bv_ofNat_ne_of_ne (by unfold scratchState offTmpB; omega) (by unfold scratchState offTmpA; omega)
          (by unfold offTmpA offTmpB; omega))), htmpB]
    rw [h6B]; exact (GF256.add_bits _ _).symm
  have hs7_mem_outE : ∀ w : Word,
      (∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpE + 8 * k)) → s7.getMem w = s6.getMem w := by
    intro w hnotE
    rw [hs7_mem_eq w, setDigestWords_getMem_outside _ _ _ w hnotE]
  -- 4. Mul2 arg prep (3 steps)
  have hs7_x3 : s7.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs7_reg .x3 (by decide) (by decide), hs6_x3]
  have hm2p := execute_linear_block image (libBase + 273) bfpMul2PrepInstrs s7 allowCoins hm2p_sl hs7_pc
    bfpMul2Prep_lin (by
      intro k hk; have hk3 : k < 3 := by simpa [bfpMul2PrepInstrs] using hk
      interval_cases k
      · rfl
      · apply memValid_ld _ .x11 .x3 0x378 scratchState (by omega) _
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
        simp only [bfpMul2PrepInstrs, List.take, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs7_x3]
      · rfl)
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = bfpMul2PrepInstrs.foldl execInstrBr s7 := ⟨_, rfl⟩
  rw [← hs8_def] at hm2p
  change execute image 3 s7 allowCoins = pure ⟨.unfinished, s8, 3, 0⟩ at hm2p
  have hs8_pc : s8.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 276)) := by
    simp only [hs8_def, bfpMul2PrepInstrs, List.foldl, execInstrBr, setPC_pc', hs7_pc, pc_add_four]
  have hs8_mem : s8.mem = s7.mem := by
    simp only [hs8_def, bfpMul2PrepInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hs8_x10 : s8.getReg .x10 = BitVec.ofNat 64 (scratchState + offTmpE) := by
    simp only [hs8_def, bfpMul2PrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs7_x3,
      signExtend12_ofNat_lt 0x460 (by omega)]
    rw [← BitVec.ofNat_add]; rfl
  have hs8_x11 : s8.getReg .x11 = BitVec.ofNat 64 rAddr := by
    simp only [hs8_def, bfpMul2PrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true,
      hs7_x3, signExtend12_ofNat_lt 0x378 (by omega)]
    rw [← BitVec.ofNat_add]
    change s7.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) = _
    rw [hs7_mem_outE _ (fun k hk => bv_ofNat_ne_of_ne (by unfold scratchState offSavedR; omega)
          (by unfold scratchState offTmpE; omega) (by unfold offSavedR offTmpE; omega)),
        hs6_mem_outA _ (fun k hk => bv_ofNat_ne_of_ne (by unfold scratchState offSavedR; omega)
          (by unfold scratchState offTmpA; omega) (by unfold offSavedR offTmpA; omega)),
        hSavedR]
  have hs8_x12 : s8.getReg .x12 = BitVec.ofNat 64 (scratchState + offTmpC) := by
    simp only [hs8_def, bfpMul2PrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs7_x3,
      signExtend12_ofNat_lt 0x1c0 (by omega)]
    rw [← BitVec.ofNat_add]; rfl
  have hs8_reg : ∀ reg : Reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → s8.getReg reg = s7.getReg reg := by
    intro reg h10 h11 h12
    simp only [hs8_def, bfpMul2PrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h10, h11, h12, not_false_eq_true]
  -- 5. JAL x1 → gfMulSub (1 step) + gfMulSub (6434 steps)
  have hfetch_j2 : fetch image s8 = some (.base bfpJal2Instr) :=
    fetch_of_hasSlice hjal2_sl s8 0 (by decide) (by simpa [Nat.add_zero] using hs8_pc)
  have hj2 := execute_step_base image s8 allowCoins bfpJal2Instr hfetch_j2 rfl rfl
  obtain ⟨sj2, hsj2_def⟩ : ∃ sj2, sj2 = execInstrBr s8 bfpJal2Instr := ⟨_, rfl⟩
  have hsj2_eq : sj2 = (s8.setReg .x1 (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 277)))).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * libBase)) := by
    rw [hsj2_def]; simp only [bfpJal2Instr, execInstrBr, hs8_pc, pc_add_four, se21_bfp2]
    rw [pc_sub_4k (libBase + 276) 276 (by omega)]
    simp [show libBase + 276 - 276 = libBase by omega]
  have hgf2 := execute_gfMulSub image libBase (scratchState + offTmpE) rAddr (scratchState + offTmpC)
    (libBase + 277) sj2 allowCoins (fullExtra_hasBasic hfull)
    (by rw [hsj2_eq, setPC_pc'])
    (by rw [hsj2_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true])
    (by have := hfull.1; have := hfull.2.1; omega)
    (by rw [hsj2_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs8_x10])
    (by rw [hsj2_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs8_x11])
    (by rw [hsj2_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs8_x12])
    (by unfold scratchState offTmpE; omega) (by unfold scratchState offTmpE MEMORY_BYTES; omega)
    hrA hrB
    (by unfold scratchState offTmpC; omega) (by unfold scratchState offTmpC MEMORY_BYTES; omega)
  rcases hgf2 with ⟨s9, hs9_post, hs9_ex⟩
  have hs9_mem_out : ∀ w : Word, ¬ BfFoldPairScratch w → s9.getMem w = s4.getMem w := by
    intro w hnot
    have hnotC : w.toNat < scratchState + offTmpC ∨ scratchState + offTmpC + 32 ≤ w.toNat := by
      by_contra h; push_neg at h
      exact hnot (Or.inl ⟨by unfold offTmpA offTmpC at *; omega, h.2⟩)
    have hnotE : ∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpE + 8 * k) := by
      intro k hk heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpE; omega)] at this
      exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
    have hnotA : ∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpA + 8 * k) := by
      intro k hk heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpA; omega)] at this
      exact hnot (Or.inl ⟨by omega, by unfold scratchState offTmpA offTmpC at *; omega⟩)
    rw [hs9_post.mem_pres w hnotC, hsj2_eq, getMem_setPC', getMem_setReg']
    simp only [MachineState.getMem, hs8_mem]
    exact (hs7_mem_outE w hnotE).trans (hs6_mem_outA w hnotA)
  have hs9_tmpA : readDigest s9 (scratchState + offTmpA) = p0.bits := by
    rw [readDigest_congr s9 sj2 _ (fun k hk => hs9_post.mem_pres _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpA; omega)]
      unfold scratchState offTmpA offTmpC; omega))]
    rw [readDigest_congr sj2 s7 _ (fun k _ => by
      rw [hsj2_eq, getMem_setPC', getMem_setReg']; simp only [MachineState.getMem, hs8_mem])]
    rw [readDigest_congr s7 s6 _ (fun k hk => hs7_mem_outE _ (fun l hl =>
      bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState offTmpE; omega)
        (by unfold offTmpA offTmpE; omega))), hs6_tmpA]
  have hs9_tmpC : readDigest s9 (scratchState + offTmpC) = (r * (p0 + p1)).bits := by
    have h1 := hs9_post.digest_eq
    have hj2E : readDigest sj2 (scratchState + offTmpE) = (p0 + p1).bits := by
      rw [readDigest_congr sj2 s7 _ (fun k _ => by
        rw [hsj2_eq, getMem_setPC', getMem_setReg']; simp only [MachineState.getMem, hs8_mem]), hs7_tmpE]
    have hj2r : readDigest sj2 rAddr = r.bits := by
      have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
      rw [readDigest_congr sj2 s4 _ (fun k hk => by
        have hnot := hrDisj k hk
        have hkr : (BitVec.ofNat 64 (rAddr + 8 * k)).toNat = rAddr + 8 * k := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hsj2_eq, getMem_setPC', getMem_setReg']
        simp only [MachineState.getMem, hs8_mem]
        have hnotE : ∀ l < 4, BitVec.ofNat 64 (rAddr + 8 * k) ≠ BitVec.ofNat 64 (scratchState + offTmpE + 8 * l) := by
          intro l hl heq
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by unfold scratchState offTmpE; omega)] at this
          exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hkr]; omega, by rw [hkr]; omega⟩)))))
        have hnotA : ∀ l < 4, BitVec.ofNat 64 (rAddr + 8 * k) ≠ BitVec.ofNat 64 (scratchState + offTmpA + 8 * l) := by
          intro l hl heq
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by unfold scratchState offTmpA; omega)] at this
          exact hnot (Or.inl ⟨by rw [hkr]; omega, by rw [hkr]; dsimp only [scratchState, offTmpA, offTmpC] at this ⊢; omega⟩)
        exact (hs7_mem_outE _ hnotE).trans (hs6_mem_outA _ hnotA)), hrval]
    rw [hj2E, hj2r] at h1
    rw [h1, mul_comm]
  have hs9_reg : ∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
      reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
      reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
      s9.getReg reg = s4.getReg reg := by
    intro reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31
    rw [hs9_post.reg_pres reg h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
        hsj2_eq, getReg_setPC', getReg_setReg_ne' _ _ h1,
        hs8_reg reg h10 h11 h12, hs7_reg reg h6 h7, hs6_reg reg h6 h7, hs5_reg reg h10]
  have hs9_saved : ∀ addr, addr = scratchState + offSavedRA ∨ addr = scratchState + offSavedRA2 →
      s9.getMem (BitVec.ofNat 64 addr) = s4.getMem (BitVec.ofNat 64 addr) := by
    intro addr haddr
    have hlo : scratchState + offTmpC + 32 ≤ addr ∧ addr < scratchState + offTmpE := by
      rcases haddr with rfl | rfl
      · unfold scratchState offTmpC offSavedRA offTmpE; omega
      · unfold scratchState offTmpC offSavedRA2 offTmpE; omega
    have halt : addr < 2 ^ 64 := by dsimp only [scratchState, offTmpE] at hlo; omega
    rw [hs9_post.mem_pres _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt halt]; omega),
        hsj2_eq, getMem_setPC', getMem_setReg',
        show s8.getMem (BitVec.ofNat 64 addr) = s7.getMem (BitVec.ofNat 64 addr) by
          simp [MachineState.getMem, hs8_mem],
        hs7_mem_outE _ (fun k hk => bv_ofNat_ne_of_ne halt (by unfold scratchState offTmpE; omega) (by omega)),
        hs6_mem_outA _ (fun k hk => bv_ofNat_ne_of_ne halt (by unfold scratchState offTmpA; omega)
          (by dsimp only [scratchState, offTmpA, offTmpC] at hlo ⊢; omega))]
  refine ⟨s9, hs9_post.pc_eq,
    by rw [hs9_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hx3],
    hs9_tmpA, hs9_tmpC,
    by rw [hs9_saved _ (Or.inl rfl), hSavedRA],
    by rw [hs9_saved _ (Or.inr rfl), hSavedRA2],
    hs9_reg, hs9_mem_out, ?_⟩
  rw [show (6471 : Nat) = 1 + (16 + (16 + (3 + (1 + gfMulStepCount)))) by unfold gfMulStepCount; omega,
      execute_compose_pure hldL, ← hs5_def]
  simp only [instructionCycles, bfpLdLInstr]
  rw [execute_compose_pure h16a, execute_compose_pure h16b, execute_compose_pure hm2p,
      execute_compose_pure hj2, ← hsj2_def]
  simp only [instructionCycles, bfpJal2Instr]
  rw [hs9_ex]
  simp only [pure_bind, Execution.charge]

/-- Full RV64IM refinement of `bfFoldPairSub` (`libBase + 210..295`, `12,954` cycles, `0` oracle calls). -/
theorem execute_bfFoldPairSub (image : Image) (libBase j x Laddr Raddr rAddr outAddr retIdx : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hfull : HasVcrLibFull image libBase)
    (hdbA : dataBase image % 8 = 0) (hdbB : dataBase image + 480 ≤ MEMORY_BYTES)
    (hdbDisj : scratchState + 2048 ≤ dataBase image)
    (hj : j < 4) (hx : x < bfCodeLen (j + 1))
    (htw : HasTwiddles image s)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 210)))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 Laddr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 Raddr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 rAddr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 outAddr)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 ((512 - 16 * bfCodeLen (j + 1)) + 8 * x))
    (hLA : Laddr % 8 = 0) (hLB : Laddr + 32 ≤ MEMORY_BYTES) (hLdisj : DisjFromBfpScratch Laddr)
    (hRA : Raddr % 8 = 0) (hRB : Raddr + 32 ≤ MEMORY_BYTES) (hRdisj : DisjFromBfpScratch Raddr)
    (hrA : rAddr % 8 = 0) (hrB : rAddr + 32 ≤ MEMORY_BYTES) (hrDisj : DisjFromBfpScratch rAddr)
    (hoA : outAddr % 8 = 0) (hoB : outAddr + 32 ≤ MEMORY_BYTES)
    (hoDisj : DisjFromBfpScratch outAddr) (hoTw : outAddr + 32 ≤ dataBase image) :
    let L : GF256 := ⟨readDigest s Laddr⟩
    let R : GF256 := ⟨readDigest s Raddr⟩
    let r : GF256 := ⟨readDigest s rAddr⟩
    ∃ fin : MachineState,
      fin.pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx) ∧
      readDigest fin outAddr = (bfFoldPair j x L R r).bits ∧
      HasTwiddles image fin ∧
      (∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
        reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        fin.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (∀ k < 4, w ≠ BitVec.ofNat 64 (outAddr + 8 * k)) →
        ¬ BfFoldPairScratch w →
        fin.getMem w = s.getMem w) ∧
      execute image bfFoldPairStepCount s allowCoins =
        pure ⟨.unfinished, fin, bfFoldPairStepCount, 0⟩ := by
  dsimp only
  set L : GF256 := ⟨readDigest s Laddr⟩
  set R : GF256 := ⟨readDigest s Raddr⟩
  set r : GF256 := ⟨readDigest s rAddr⟩
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  rcases execute_bfFoldPair_part1 image libBase j x Laddr Raddr rAddr outAddr retIdx s allowCoins
    hfull hdbA hdbB hdbDisj hj hx htw hpc hx1 hx3 hx10 hx11 hx12 hx13 hx20
    hLA hLB hLdisj hRA hRB hRdisj with
    ⟨s4, hs4_pc, hs4_x3, hs4_tmpB, hs4_tmpC, hs4_ra, hs4_ra2, hs4_sL, hs4_sR, hs4_reg, hs4_mem, h6464⟩
  have hs4_L : readDigest s4 Laddr = L.bits :=
    readDigest_congr s4 s Laddr (fun k hk => hs4_mem _ (hLdisj k hk))
  have hs4_r : readDigest s4 rAddr = r.bits :=
    readDigest_congr s4 s rAddr (fun k hk => hs4_mem _ (hrDisj k hk))
  rcases execute_bfFoldPair_part2 image libBase j x Laddr Raddr rAddr outAddr retIdx s4 allowCoins
    hfull L R r hs4_pc hs4_x3 hs4_tmpB hs4_tmpC hs4_L hs4_r hs4_ra hs4_ra2 hs4_sL hs4_sR
    hLA hLB hLdisj hrA hrB hrDisj with
    ⟨s9, hs9_pc, hs9_x3, hs9_tmpA, hs9_tmpC, hs9_ra, hs9_ra2, hs9_reg, hs9_mem, h6471⟩
  have hldO_sl : HasSlice image (libBase + 277) [bfpLdOutInstr] :=
    hasSlice_fullExtra hfull 67 _ (by decide) (by decide)
  have hxor4_sl : HasSlice image (libBase + 278) (xorDigestInstrs .x3 .x3 .x12 offTmpA offTmpC 0) :=
    hasSlice_fullExtra hfull 68 _ (by decide) (by decide)
  have hldRa_sl : HasSlice image (libBase + 294) [bfpLdRaInstr] :=
    hasSlice_fullExtra hfull 84 _ (by decide) (by decide)
  have hret_sl : HasSlice image (libBase + 295) [bfpRetInstr] :=
    hasSlice_fullExtra hfull 85 _ (by decide) (by decide)
  -- LD x12 x3 0x368 (1 step)
  have hfetch_ldO : fetch image s9 = some (.base bfpLdOutInstr) :=
    fetch_of_hasSlice hldO_sl s9 0 (by decide) (by simpa [Nat.add_zero] using hs9_pc)
  have hldO := execute_step_base image s9 allowCoins bfpLdOutInstr hfetch_ldO rfl
    (memValid_ld s9 .x12 .x3 0x368 scratchState (by omega) hs9_x3
      (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega))
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = execInstrBr s9 bfpLdOutInstr := ⟨_, rfl⟩
  have hs10_pc : s10.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 278)) := by
    rw [hs10_def]; simp only [bfpLdOutInstr, execInstrBr, setPC_pc', hs9_pc, pc_add_four]
  have hs10_x12 : s10.getReg .x12 = BitVec.ofNat 64 outAddr := by
    rw [hs10_def]; simp only [bfpLdOutInstr, execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hs9_x3, signExtend12_ofNat_lt 0x368 (by omega)]
    rw [← BitVec.ofNat_add]; exact hs9_ra2
  have hs10_reg : ∀ reg : Reg, reg ≠ .x12 → s10.getReg reg = s9.getReg reg := by
    intro reg h12; rw [hs10_def]
    simp only [bfpLdOutInstr, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h12, not_false_eq_true]
  have hs10_mem : s10.mem = s9.mem := by
    rw [hs10_def]; simp only [bfpLdOutInstr, execInstrBr, setPC_mem, setReg_mem]
  -- xorDigest: outAddr = tmpA ^ tmpC = bfFoldPair j x L R r (16 steps)
  have hs10_x3 : s10.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs10_reg .x3 (by decide), hs9_x3]
  have hxor4 := exec_xorDigest image (libBase + 278) .x3 .x3 .x12 offTmpA offTmpC 0
    scratchState scratchState outAddr s10 allowCoins hxor4_sl hs10_pc hs10_x3 hs10_x3 hs10_x12
    (by unfold scratchState offTmpA; omega) (by unfold scratchState offTmpA MEMORY_BYTES; omega)
    (by unfold scratchState offTmpC; omega) (by unfold scratchState offTmpC MEMORY_BYTES; omega)
    (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold offTmpA; omega) (by unfold offTmpC; omega) (by omega)
    (by unfold offTmpA; omega) (by unfold offTmpC; omega) (by omega)
    (by have := disjFromBfpScratch_sep outAddr offTmpA hoA hoB hoDisj (Or.inl rfl); omega)
    (by have := disjFromBfpScratch_sep outAddr offTmpC hoA hoB hoDisj (Or.inr (Or.inr (Or.inl rfl))); omega)
  obtain ⟨s11, hs11_pc, hs11_reg, hs11_mem_eq, h16⟩ := hxor4
  -- LD x1 x3 0x300 (1 step)
  have hs11_x3 : s11.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs11_reg .x3 (by decide) (by decide), hs10_x3]
  have hfetch_ra : fetch image s11 = some (.base bfpLdRaInstr) :=
    fetch_of_hasSlice hldRa_sl s11 0 (by decide) (by simpa [Nat.add_zero] using hs11_pc)
  have hldRa := execute_step_base image s11 allowCoins bfpLdRaInstr hfetch_ra rfl
    (memValid_ld s11 .x1 .x3 0x300 scratchState (by omega) hs11_x3
      (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega))
  obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = execInstrBr s11 bfpLdRaInstr := ⟨_, rfl⟩
  have hs12_pc : s12.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 295)) := by
    rw [hs12_def]; simp only [bfpLdRaInstr, execInstrBr, setPC_pc', hs11_pc, pc_add_four]
  have hs12_x1 : s12.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
    rw [hs12_def]; simp only [bfpLdRaInstr, execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hs11_x3, signExtend12_ofNat_lt 0x300 (by omega)]
    rw [← BitVec.ofNat_add]
    change s11.getMem (BitVec.ofNat 64 (scratchState + offSavedRA)) = _
    rw [hs11_mem_eq, setDigestWords_getMem_outside _ _ _ _ (fun k hk heq => by
      rw [Nat.add_zero] at heq
      exact hoDisj k hk (Or.inr (Or.inl heq.symm)))]
    simp only [MachineState.getMem, hs10_mem]; exact hs9_ra
  -- JALR x0 x1 0 (1 step)
  have hfetch_ret : fetch image s12 = some (.base bfpRetInstr) :=
    fetch_of_hasSlice hret_sl s12 0 (by decide) (by simpa [Nat.add_zero] using hs12_pc)
  have hretStep := execute_step_base image s12 allowCoins bfpRetInstr hfetch_ret rfl rfl
  obtain ⟨fin, hfin_def⟩ : ∃ fin, fin = execInstrBr s12 bfpRetInstr := ⟨_, rfl⟩
  have hfin_eq : fin = s12.setPC (BitVec.ofNat 64 (0x1000 + 4 * retIdx)) := by
    rw [hfin_def]; simp only [bfpRetInstr, execInstrBr, hs12_x1, signExtend12_ofNat_lt 0 (by omega),
      BitVec.add_zero, setReg_x0']
    rw [jalr_mask_aligned (0x1000 + 4 * retIdx) (by omega) hret]
  have hfin_mem_s11 : ∀ w, fin.getMem w = s11.getMem w := by
    intro w; rw [hfin_eq, getMem_setPC', hs12_def]
    simp only [bfpLdRaInstr, execInstrBr, getMem_setPC', getMem_setReg']
  have hfin_out : readDigest fin outAddr = (bfFoldPair j x L R r).bits := by
    have hcongr : readDigest fin outAddr =
        readDigest (setDigestWords s10 (outAddr + 0)
          (readDigest s10 (scratchState + offTmpA) ^^^ readDigest s10 (scratchState + offTmpC))) outAddr :=
      readDigest_congr _ _ _ (fun k _ => (hfin_mem_s11 _).trans (hs11_mem_eq _))
    rw [hcongr, Nat.add_zero, readDigest_setDigestWords_eq _ _ _ (by omega)]
    rw [readDigest_congr s10 s9 _ (fun k _ => by simp only [MachineState.getMem, hs10_mem]),
        readDigest_congr s10 s9 _ (fun k _ => by simp only [MachineState.getMem, hs10_mem]),
        hs9_tmpA, hs9_tmpC]
    unfold bfFoldPair; exact (GF256.add_bits _ _).symm
  have hfin_reg : ∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
      reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
      reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
      fin.getReg reg = s.getReg reg := by
    intro reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31
    rw [hfin_eq, getReg_setPC', hs12_def]
    simp only [bfpLdRaInstr, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h1, not_false_eq_true]
    rw [hs11_reg reg h6 h7, hs10_reg reg h12,
        hs9_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
        hs4_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31]
  have hfin_mem_out : ∀ w : Word,
      (∀ k < 4, w ≠ BitVec.ofNat 64 (outAddr + 8 * k)) →
      ¬ BfFoldPairScratch w → fin.getMem w = s.getMem w := by
    intro w hnotO hnotSc
    rw [hfin_mem_s11 w, hs11_mem_eq w, Nat.add_zero,
        setDigestWords_getMem_outside _ _ _ w hnotO]
    simp only [MachineState.getMem, hs10_mem]
    exact (hs9_mem w hnotSc).trans (hs4_mem w hnotSc)
  have hfin_tw : HasTwiddles image fin := by
    refine ⟨by rw [hfin_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), htw.1], fun k hk => ?_⟩
    rw [hfin_mem_out _
      (fun l hl => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega))
      (by
        intro hsc
        have hw : (BitVec.ofNat 64 (dataBase image + 8 * k)).toNat = dataBase image + 8 * k := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases hsc with ⟨_, h2⟩ | heq | heq | heq | heq | ⟨_, h2⟩
        · rw [hw] at h2; unfold scratchState offTmpC at *; omega
        · have := congrArg BitVec.toNat heq; rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this; unfold scratchState offSavedRA at *; omega
        · have := congrArg BitVec.toNat heq; rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this; unfold scratchState offSavedRA2 at *; omega
        · have := congrArg BitVec.toNat heq; rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this; unfold scratchState offSavedL at *; omega
        · have := congrArg BitVec.toNat heq; rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this; unfold scratchState offSavedR at *; omega
        · rw [hw] at h2; unfold scratchState offTmpE at *; omega)]
    exact htw.2 k hk
  refine ⟨fin, by rw [hfin_eq, setPC_pc'], hfin_out, hfin_tw, hfin_reg, hfin_mem_out, ?_⟩
  rw [show bfFoldPairStepCount = 6464 + (6471 + (1 + (16 + (1 + 1)))) by unfold bfFoldPairStepCount; omega,
      execute_compose_pure h6464, execute_compose_pure h6471, execute_compose_pure hldO, ← hs10_def]
  simp only [instructionCycles, bfpLdOutInstr]
  rw [execute_compose_pure h16, execute_compose_pure hldRa, ← hs12_def]
  simp only [instructionCycles, bfpLdRaInstr]
  rw [hretStep, ← hfin_def]
  simp only [pure_bind, Execution.charge, instructionCycles, bfpRetInstr]

/-! ## Section 2: `foldVecSub` (`libBase + 296..350`, `7 + 6482 * halfLen` cycles) -/

/-- Exact cycle count of `foldVecSub` for a `2 * halfLen`-element vector (`halfLen > 0`). -/
def foldVecStepCount (halfLen : Nat) : Nat := 7 + 6482 * halfLen

/-- Memory addresses clobbered by `foldVecSub` inside `scratchState`. -/
def FoldVecScratch (w : Word) : Prop :=
  (scratchState + offTmpA ≤ w.toNat ∧ w.toNat < scratchState + offTmpB + 32) ∨
  w = BitVec.ofNat 64 (scratchState + offSavedRA) ∨
  w = BitVec.ofNat 64 (scratchState + offSavedRA2) ∨
  w = BitVec.ofNat 64 (scratchState + offSavedL) ∨
  w = BitVec.ofNat 64 (scratchState + offSavedR)

private theorem foldVec_sep_tmp (addr off : Nat)
    (hA : addr % 8 = 0) (hB : addr + 32 ≤ MEMORY_BYTES)
    (hdisj : ∀ k < 4, ¬ FoldVecScratch (BitVec.ofNat 64 (addr + 8 * k)))
    (hoff : off = offTmpA ∨ off = offTmpB) :
    addr + 32 ≤ scratchState + off ∨ scratchState + off + 32 ≤ addr := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  by_contra h
  push_neg at h
  have hmod : (scratchState + off) % 8 = 0 := by
    rcases hoff with rfl | rfl
    · unfold scratchState offTmpA; omega
    · unfold scratchState offTmpB; omega
  have h0 : ∃ k < 4, scratchState + off ≤ addr + 8 * k ∧ addr + 8 * k < scratchState + off + 32 := by
    by_cases hle : scratchState + off ≤ addr
    · exact ⟨0, by omega, hle, by omega⟩
    · exact ⟨(scratchState + off - addr) / 8, by omega, by omega, by omega⟩
  rcases h0 with ⟨k, hk, h1, h2⟩
  have hw : (BitVec.ofNat 64 (addr + 8 * k)).toNat = addr + 8 * k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply hdisj k hk
  rcases hoff with rfl | rfl
  · exact Or.inl ⟨by rw [hw]; exact h1, by rw [hw]; dsimp only [scratchState, offTmpA, offTmpB] at h2 ⊢; omega⟩
  · exact Or.inl ⟨by rw [hw]; dsimp only [scratchState, offTmpA, offTmpB] at h1 ⊢; omega, by rw [hw]; exact h2⟩

theorem foldVecScratch_imp_bfpScratch {w : Word} (h : FoldVecScratch w) : BfFoldPairScratch w := by
  rcases h with ⟨h1, h2⟩ | h | h | h | h
  · exact Or.inl ⟨h1, by unfold offTmpB offTmpC at *; omega⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

set_option maxHeartbeats 400000 in
/-- Single iteration (`libBase + 301..348`, `6482` cycles) of `foldVecSub`. -/
private theorem execute_foldVec_step (image : Image) (libBase vecBase halfLen rAddr idx : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hfull : HasVcrLibFull image libBase)
    (hidx : idx < halfLen)
    (hvecA : vecBase % 8 = 0) (hvecB : vecBase + 64 * halfLen ≤ MEMORY_BYTES)
    (hvecDisj : ∀ k < 8 * halfLen, ¬ FoldVecScratch (BitVec.ofNat 64 (vecBase + 8 * k)))
    (hrA : rAddr % 8 = 0) (hrB : rAddr + 32 ≤ MEMORY_BYTES)
    (hrDisj : ∀ k < 4, ¬ FoldVecScratch (BitVec.ofNat 64 (rAddr + 8 * k)))
    (hrDisjVec : rAddr + 32 ≤ vecBase ∨ vecBase + 32 * halfLen ≤ rAddr)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 301)))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 idx)
    (hsL : s.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) = BitVec.ofNat 64 vecBase)
    (hsR : s.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) = BitVec.ofNat 64 halfLen)
    (hsRA2 : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRA2)) = BitVec.ofNat 64 rAddr) :
    let L : GF256 := ⟨readDigest s (vecBase + 32 * idx)⟩
    let R : GF256 := ⟨readDigest s (vecBase + 32 * (idx + halfLen))⟩
    let r : GF256 := ⟨readDigest s rAddr⟩
    ∃ fin : MachineState,
      fin.pc = BitVec.ofNat 64 (0x1000 + 4 * (if idx + 1 = halfLen then libBase + 349 else libBase + 301)) ∧
      fin.getReg .x20 = BitVec.ofNat 64 (idx + 1) ∧
      readDigest fin (vecBase + 32 * idx) = (L + r * (L + R)).bits ∧
      (∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
        reg ≠ .x20 → reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        fin.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (∀ k < 4, w ≠ BitVec.ofNat 64 (vecBase + 32 * idx + 8 * k)) →
        (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpB + 32 ≤ w.toNat) →
        fin.getMem w = s.getMem w) ∧
      execute image 6482 s allowCoins = pure ⟨.unfinished, fin, 6482, 0⟩ := by
  dsimp only
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  set Lptr := vecBase + 32 * idx
  set Rptr := vecBase + 32 * (idx + halfLen)
  have hLR : Lptr + 32 * halfLen = Rptr := by unfold Lptr Rptr; ring
  have hptr_sl : HasSlice image (libBase + 301) fvPtrInstrs :=
    hasSlice_fullExtra hfull 91 _ (by decide) (by decide)
  have hxor1_sl : HasSlice image (libBase + 307) (xorDigestInstrs .x10 .x11 .x3 0 0 offTmpA) :=
    hasSlice_fullExtra hfull 97 _ (by decide) (by decide)
  have hmp_sl : HasSlice image (libBase + 323) fvMulPrepInstrs :=
    hasSlice_fullExtra hfull 113 _ (by decide) (by decide)
  have hjal_sl : HasSlice image (libBase + 326) [fvJalInstr] :=
    hasSlice_fullExtra hfull 116 _ (by decide) (by decide)
  have hpm_sl : HasSlice image (libBase + 327) fvPostMulInstrs :=
    hasSlice_fullExtra hfull 117 _ (by decide) (by decide)
  have hxor2_sl : HasSlice image (libBase + 330) (xorDigestInstrs .x10 .x3 .x10 0 offTmpB 0) :=
    hasSlice_fullExtra hfull 120 _ (by decide) (by decide)
  have htp_sl : HasSlice image (libBase + 346) fvTailPreInstrs :=
    hasSlice_fullExtra hfull 136 _ (by decide) (by decide)
  have hbne_sl : HasSlice image (libBase + 348) [fvBneInstr] :=
    hasSlice_fullExtra hfull 138 _ (by decide) (by decide)
  -- 1. Ptr setup (6 steps)
  have h6 := execute_linear_block image (libBase + 301) fvPtrInstrs s allowCoins hptr_sl hpc
    fvPtr_lin (by
      intro k hk; have hk6 : k < 6 := by simpa [fvPtrInstrs] using hk
      interval_cases k
      · exact memValid_ld s .x14 .x3 0x370 scratchState (by omega) hx3
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      · apply memValid_ld _ .x15 .x3 0x378 scratchState (by omega) _
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
        simp only [fvPtrInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
          ne_eq, reduceCtorEq, not_false_eq_true, hx3]
      · rfl
      · rfl
      · rfl
      · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = fvPtrInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [← hs1_def] at h6
  change execute image 6 s allowCoins = pure ⟨.unfinished, s1, 6, 0⟩ at h6
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 307)) := by
    simp only [hs1_def, fvPtrInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, fvPtrInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 Lptr := by
    simp only [hs1_def, fvPtrInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, hx20, signExtend12_ofNat_lt 0x370 (by omega)]
    rw [← BitVec.ofNat_add]
    change s.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) + (BitVec.ofNat 64 idx <<< 5) = _
    rw [hsL, bv_ofNat_shl, ← BitVec.ofNat_add]; congr 1; unfold Lptr; ring
  have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 Rptr := by
    simp only [hs1_def, fvPtrInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, hx20, signExtend12_ofNat_lt 0x370 (by omega), signExtend12_ofNat_lt 0x378 (by omega)]
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    change s.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) + (BitVec.ofNat 64 idx <<< 5) +
      (s.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) <<< 5) = _
    rw [hsL, hsR, bv_ofNat_shl, bv_ofNat_shl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1; unfold Rptr; ring
  have hs1_reg : ∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
      reg ≠ .x14 → reg ≠ .x15 → s1.getReg reg = s.getReg reg := by
    intro reg h6 h7 h10 h11 h14 h15
    simp only [hs1_def, fvPtrInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h6, h7, h10, h11, h14, h15, not_false_eq_true]
  -- 2. xor1: tmpA = L + R (16 steps)
  have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
  have hLdisj_fv : ∀ k < 4, ¬ FoldVecScratch (BitVec.ofNat 64 (Lptr + 8 * k)) := by
    intro k hk; rw [show Lptr + 8 * k = vecBase + 8 * (4 * idx + k) by unfold Lptr; ring]
    exact hvecDisj (4 * idx + k) (by omega)
  have hRdisj_fv : ∀ k < 4, ¬ FoldVecScratch (BitVec.ofNat 64 (Rptr + 8 * k)) := by
    intro k hk; rw [show Rptr + 8 * k = vecBase + 8 * (4 * (idx + halfLen) + k) by unfold Rptr; ring]
    exact hvecDisj (4 * (idx + halfLen) + k) (by omega)
  have hxor1 := exec_xorDigest image (libBase + 307) .x10 .x11 .x3 0 0 offTmpA
    Lptr Rptr scratchState s1 allowCoins hxor1_sl hs1_pc hs1_x10 hs1_x11 hs1_x3
    (by unfold Lptr; omega) (by unfold Lptr; omega)
    (by unfold Rptr; omega) (by unfold Rptr; omega)
    (by unfold scratchState offTmpA; omega) (by unfold scratchState offTmpA MEMORY_BYTES; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by unfold offTmpA; omega)
    (by omega) (by omega) (by unfold offTmpA; omega)
    (by have := foldVec_sep_tmp Lptr offTmpA (by unfold Lptr; omega) (by unfold Lptr; omega) hLdisj_fv (Or.inl rfl); omega)
    (by have := foldVec_sep_tmp Rptr offTmpA (by unfold Rptr; omega) (by unfold Rptr; omega) hRdisj_fv (Or.inl rfl); omega)
  obtain ⟨s2, hs2_pc, hs2_reg, hs2_mem_eq, h16a⟩ := hxor1
  have hs2_tmpA : readDigest s2 (scratchState + offTmpA) =
      (⟨readDigest s Lptr⟩ + ⟨readDigest s Rptr⟩ : GF256).bits := by
    have hcongr : readDigest s2 (scratchState + offTmpA) =
        readDigest (setDigestWords s1 (scratchState + offTmpA) (readDigest s1 (Lptr + 0) ^^^ readDigest s1 (Rptr + 0))) (scratchState + offTmpA) :=
      readDigest_congr _ _ _ (fun k _ => hs2_mem_eq _)
    rw [hcongr, readDigest_setDigestWords_eq _ _ _ (by unfold scratchState offTmpA; omega), Nat.add_zero, Nat.add_zero]
    rw [readDigest_congr s1 s _ (fun k _ => by simp only [MachineState.getMem, hs1_mem]),
        readDigest_congr s1 s _ (fun k _ => by simp only [MachineState.getMem, hs1_mem])]
    exact (GF256.add_bits _ _).symm
  have hs2_mem_outA : ∀ w : Word,
      (∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpA + 8 * k)) → s2.getMem w = s.getMem w := by
    intro w hnotA
    rw [hs2_mem_eq w, setDigestWords_getMem_outside _ _ _ w hnotA]
    simp only [MachineState.getMem, hs1_mem]
  -- 3. Mul prep (3 steps)
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide), hs1_x3]
  have hmp := execute_linear_block image (libBase + 323) fvMulPrepInstrs s2 allowCoins hmp_sl hs2_pc
    fvMulPrep_lin (by
      intro k hk; have hk3 : k < 3 := by simpa [fvMulPrepInstrs] using hk
      interval_cases k
      · rfl
      · apply memValid_ld _ .x11 .x3 0x368 scratchState (by omega) _
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
        simp only [fvMulPrepInstrs, List.take, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3]
      · rfl)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = fvMulPrepInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
  rw [← hs3_def] at hmp
  change execute image 3 s2 allowCoins = pure ⟨.unfinished, s3, 3, 0⟩ at hmp
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 326)) := by
    simp only [hs3_def, fvMulPrepInstrs, List.foldl, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  have hs3_mem : s3.mem = s2.mem := by
    simp only [hs3_def, fvMulPrepInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 (scratchState + offTmpA) := by
    simp only [hs3_def, fvMulPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3,
      signExtend12_ofNat_lt 0x180 (by omega)]
    rw [← BitVec.ofNat_add]; rfl
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 rAddr := by
    simp only [hs3_def, fvMulPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true,
      hs2_x3, signExtend12_ofNat_lt 0x368 (by omega)]
    rw [← BitVec.ofNat_add]
    change s2.getMem (BitVec.ofNat 64 (scratchState + offSavedRA2)) = _
    rw [hs2_mem_outA _ (fun k hk => bv_ofNat_ne_of_ne (by unfold scratchState offSavedRA2; omega)
          (by unfold scratchState offTmpA; omega) (by unfold offSavedRA2 offTmpA; omega)), hsRA2]
  have hs3_x12 : s3.getReg .x12 = BitVec.ofNat 64 (scratchState + offTmpB) := by
    simp only [hs3_def, fvMulPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3,
      signExtend12_ofNat_lt 0x1a0 (by omega)]
    rw [← BitVec.ofNat_add]; rfl
  have hs3_reg : ∀ reg : Reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → s3.getReg reg = s2.getReg reg := by
    intro reg h10 h11 h12
    simp only [hs3_def, fvMulPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h10, h11, h12, not_false_eq_true]
  -- 4. JAL + gfMulSub (1 + 6434 steps)
  have hfetch_j : fetch image s3 = some (.base fvJalInstr) :=
    fetch_of_hasSlice hjal_sl s3 0 (by decide) (by simpa [Nat.add_zero] using hs3_pc)
  have hj := execute_step_base image s3 allowCoins fvJalInstr hfetch_j rfl rfl
  obtain ⟨sj, hsj_def⟩ : ∃ sj, sj = execInstrBr s3 fvJalInstr := ⟨_, rfl⟩
  have hsj_eq : sj = (s3.setReg .x1 (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 327)))).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * libBase)) := by
    rw [hsj_def]; simp only [fvJalInstr, execInstrBr, hs3_pc, pc_add_four, se21_fv]
    rw [pc_sub_4k (libBase + 326) 326 (by omega)]
    simp [show libBase + 326 - 326 = libBase by omega]
  have hgf := execute_gfMulSub image libBase (scratchState + offTmpA) rAddr (scratchState + offTmpB)
    (libBase + 327) sj allowCoins (fullExtra_hasBasic hfull)
    (by rw [hsj_eq, setPC_pc'])
    (by rw [hsj_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true])
    (by have := hfull.1; have := hfull.2.1; omega)
    (by rw [hsj_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs3_x10])
    (by rw [hsj_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs3_x11])
    (by rw [hsj_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs3_x12])
    (by unfold scratchState offTmpA; omega) (by unfold scratchState offTmpA MEMORY_BYTES; omega)
    hrA hrB
    (by unfold scratchState offTmpB; omega) (by unfold scratchState offTmpB MEMORY_BYTES; omega)
  rcases hgf with ⟨s4, hs4_post, hs4_ex⟩
  have hs4_mem_s : ∀ w : Word,
      (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpB + 32 ≤ w.toNat) →
      s4.getMem w = s.getMem w := by
    intro w hnot
    have hnotB : w.toNat < scratchState + offTmpB ∨ scratchState + offTmpB + 32 ≤ w.toNat := by
      dsimp only [scratchState, offTmpA, offTmpB] at hnot ⊢; omega
    have hnotA : ∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpA + 8 * k) := by
      intro k hk heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpA; omega)] at this
      dsimp only [scratchState, offTmpA, offTmpB] at hnot this; omega
    rw [hs4_post.mem_pres w hnotB, hsj_eq, getMem_setPC', getMem_setReg']
    simp only [MachineState.getMem, hs3_mem]
    exact hs2_mem_outA w hnotA
  have hs4_tmpB : readDigest s4 (scratchState + offTmpB) =
      (⟨readDigest s rAddr⟩ * (⟨readDigest s Lptr⟩ + ⟨readDigest s Rptr⟩) : GF256).bits := by
    have h1 := hs4_post.digest_eq
    have hjA : readDigest sj (scratchState + offTmpA) = (⟨readDigest s Lptr⟩ + ⟨readDigest s Rptr⟩ : GF256).bits := by
      rw [readDigest_congr sj s2 _ (fun k _ => by
        rw [hsj_eq, getMem_setPC', getMem_setReg']; simp only [MachineState.getMem, hs3_mem]), hs2_tmpA]
    have hjr : readDigest sj rAddr = readDigest s rAddr := by
      apply readDigest_congr; intro k hk
      rw [hsj_eq, getMem_setPC', getMem_setReg']; simp only [MachineState.getMem, hs3_mem]
      exact hs2_mem_outA _ (fun l hl heq => by
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by unfold scratchState offTmpA; omega)] at this
        have hkr : (BitVec.ofNat 64 (rAddr + 8 * k)).toNat = rAddr + 8 * k := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hrDisj k hk (Or.inl ⟨by rw [hkr]; omega, by rw [hkr]; dsimp only [scratchState, offTmpA, offTmpB] at this ⊢; omega⟩))
    rw [hjA, hjr] at h1
    rw [h1, mul_comm]
  have hs4_reg : ∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
      reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
      reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
      s4.getReg reg = s.getReg reg := by
    intro reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31
    rw [hs4_post.reg_pres reg h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
        hsj_eq, getReg_setPC', getReg_setReg_ne' _ _ h1,
        hs3_reg reg h10 h11 h12, hs2_reg reg h6 h7, hs1_reg reg h6 h7 h10 h11 h14 h15]
  -- 5. Post-mul (3 steps)
  have hs4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs4_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hx3]
  have hs4_x20 : s4.getReg .x20 = BitVec.ofNat 64 idx := by
    rw [hs4_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hx20]
  have hpm := execute_linear_block image (libBase + 327) fvPostMulInstrs s4 allowCoins hpm_sl
    hs4_post.pc_eq fvPostMul_lin (by
      intro k hk; have hk3 : k < 3 := by simpa [fvPostMulInstrs] using hk
      interval_cases k
      · exact memValid_ld s4 .x14 .x3 0x370 scratchState (by omega) hs4_x3
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      · rfl
      · rfl)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = fvPostMulInstrs.foldl execInstrBr s4 := ⟨_, rfl⟩
  rw [← hs5_def] at hpm
  change execute image 3 s4 allowCoins = pure ⟨.unfinished, s5, 3, 0⟩ at hpm
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 330)) := by
    simp only [hs5_def, fvPostMulInstrs, List.foldl, execInstrBr, setPC_pc', hs4_post.pc_eq, pc_add_four]
  have hs5_mem : s5.mem = s4.mem := by
    simp only [hs5_def, fvPostMulInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hs5_x10 : s5.getReg .x10 = BitVec.ofNat 64 Lptr := by
    simp only [hs5_def, fvPostMulInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs4_x3, hs4_x20,
      signExtend12_ofNat_lt 0x370 (by omega)]
    rw [← BitVec.ofNat_add]
    change s4.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) + (BitVec.ofNat 64 idx <<< 5) = _
    rw [hs4_mem_s _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)]
                        unfold scratchState offTmpA offTmpB offSavedL; omega),
        hsL, bv_ofNat_shl, ← BitVec.ofNat_add]
    congr 1; unfold Lptr; ring
  have hs5_reg : ∀ reg : Reg, reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x14 → s5.getReg reg = s4.getReg reg := by
    intro reg h6 h10 h14
    simp only [hs5_def, fvPostMulInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h6, h10, h14, not_false_eq_true]
  -- 6. xor2: Lptr = L ^ tmpB (16 steps)
  have hs5_x3 : s5.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs5_reg .x3 (by decide) (by decide) (by decide), hs4_x3]
  have hxor2 := exec_xorDigest image (libBase + 330) .x10 .x3 .x10 0 offTmpB 0
    Lptr scratchState Lptr s5 allowCoins hxor2_sl hs5_pc hs5_x10 hs5_x3 hs5_x10
    (by unfold Lptr; omega) (by unfold Lptr; omega)
    (by unfold scratchState offTmpB; omega) (by unfold scratchState offTmpB MEMORY_BYTES; omega)
    (by unfold Lptr; omega) (by unfold Lptr; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by unfold offTmpB; omega) (by omega)
    (by omega) (by unfold offTmpB; omega) (by omega)
    (Or.inr (Or.inr rfl))
    (by have := foldVec_sep_tmp Lptr offTmpB (by unfold Lptr; omega) (by unfold Lptr; omega) hLdisj_fv (Or.inr rfl); omega)
  obtain ⟨s6, hs6_pc, hs6_reg, hs6_mem_eq, h16b⟩ := hxor2
  have hs6_L : readDigest s6 Lptr =
      (⟨readDigest s Lptr⟩ + ⟨readDigest s rAddr⟩ * (⟨readDigest s Lptr⟩ + ⟨readDigest s Rptr⟩) : GF256).bits := by
    have hcongr : readDigest s6 Lptr =
        readDigest (setDigestWords s5 (Lptr + 0) (readDigest s5 (Lptr + 0) ^^^ readDigest s5 (scratchState + offTmpB))) Lptr :=
      readDigest_congr _ _ _ (fun k _ => hs6_mem_eq _)
    rw [hcongr, Nat.add_zero, readDigest_setDigestWords_eq _ _ _ (by unfold Lptr; omega)]
    have h5L : readDigest s5 Lptr = readDigest s Lptr := by
      apply readDigest_congr; intro k hk
      simp only [MachineState.getMem, hs5_mem]
      exact hs4_mem_s _ (by
        by_contra h; push_neg at h
        have hlt : 4 * idx + k < 8 * halfLen := by omega
        have heq : vecBase + 8 * (4 * idx + k) = Lptr + 8 * k := by unfold Lptr; ring
        rw [← heq] at h
        exact hvecDisj (4 * idx + k) hlt (Or.inl h))
    have h5B : readDigest s5 (scratchState + offTmpB) =
        (⟨readDigest s rAddr⟩ * (⟨readDigest s Lptr⟩ + ⟨readDigest s Rptr⟩) : GF256).bits := by
      rw [readDigest_congr s5 s4 _ (fun k _ => by simp only [MachineState.getMem, hs5_mem]), hs4_tmpB]
    rw [h5L, h5B]; exact (GF256.add_bits _ _).symm
  -- 7. Tail pre (2 steps) + BNE (1 step)
  have hs6_x3 : s6.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs6_reg .x3 (by decide) (by decide), hs5_x3]
  have hs6_x20 : s6.getReg .x20 = BitVec.ofNat 64 idx := by
    rw [hs6_reg .x20 (by decide) (by decide), hs5_reg .x20 (by decide) (by decide) (by decide), hs4_x20]
  have htp := execute_linear_block image (libBase + 346) fvTailPreInstrs s6 allowCoins htp_sl hs6_pc
    fvTailPre_lin (by
      intro k hk; have hk2 : k = 0 ∨ k = 1 := by simp [fvTailPreInstrs] at hk; omega
      rcases hk2 with rfl | rfl
      · rfl
      · apply memValid_ld _ .x15 .x3 0x378 scratchState (by omega) _
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
        simp only [fvTailPreInstrs, List.take, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs6_x3])
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = fvTailPreInstrs.foldl execInstrBr s6 := ⟨_, rfl⟩
  rw [← hs7_def] at htp
  change execute image 2 s6 allowCoins = pure ⟨.unfinished, s7, 2, 0⟩ at htp
  have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 348)) := by
    simp only [hs7_def, fvTailPreInstrs, List.foldl, execInstrBr, setPC_pc', hs6_pc, pc_add_four]
  have hs7_mem : s7.mem = s6.mem := by
    simp only [hs7_def, fvTailPreInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hs7_x20 : s7.getReg .x20 = BitVec.ofNat 64 (idx + 1) := by
    simp only [hs7_def, fvTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs6_x20,
      signExtend12_ofNat_lt 1 (by omega)]
    rw [← BitVec.ofNat_add]
  have hs7_x15 : s7.getReg .x15 = BitVec.ofNat 64 halfLen := by
    simp only [hs7_def, fvTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs6_x3,
      signExtend12_ofNat_lt 0x378 (by omega)]
    rw [← BitVec.ofNat_add]
    change s6.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) = _
    rw [hs6_mem_eq, Nat.add_zero, setDigestWords_getMem_outside _ _ _ _ (fun k hk heq => by
      have heq2 : vecBase + 8 * (4 * idx + k) = Lptr + 8 * k := by unfold Lptr; ring
      rw [← heq2] at heq
      exact hvecDisj (4 * idx + k) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr heq.symm))))),
      show s5.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) =
        s4.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) by simp [MachineState.getMem, hs5_mem],
      hs4_mem_s _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)]
                      unfold scratchState offTmpA offTmpB offSavedR; omega), hsR]
  have hfetch_bne : fetch image s7 = some (.base fvBneInstr) :=
    fetch_of_hasSlice hbne_sl s7 0 (by decide) (by simpa [Nat.add_zero] using hs7_pc)
  have hbne := execute_step_base image s7 allowCoins fvBneInstr hfetch_bne rfl rfl
  obtain ⟨fin, hfin_def⟩ : ∃ fin, fin = execInstrBr s7 fvBneInstr := ⟨_, rfl⟩
  have hfin_eq : fin = s7.setPC
      (BitVec.ofNat 64 (0x1000 + 4 * (if idx + 1 = halfLen then libBase + 349 else libBase + 301))) := by
    rw [hfin_def]; simp only [fvBneInstr, execInstrBr, hs7_x20, hs7_x15, hs7_pc, se13_fv]
    by_cases hdone : idx + 1 = halfLen
    · subst hdone; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pc_add_four]
    · have hne : BitVec.ofNat 64 (idx + 1) ≠ BitVec.ofNat 64 halfLen :=
        bv_ofNat_ne_of_ne (by omega) (by omega) hdone
      simp only [hdone, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]
      rw [pc_sub_4k (libBase + 348) 47 (by omega)]
      simp [show libBase + 348 - 47 = libBase + 301 by omega]
  refine ⟨fin, by rw [hfin_eq, setPC_pc'], by rw [hfin_eq, getReg_setPC', hs7_x20],
    by rw [readDigest_congr fin s6 _ (fun k _ => by rw [hfin_eq, getMem_setPC']; simp only [MachineState.getMem, hs7_mem]), hs6_L],
    ?_, ?_, ?_⟩
  · intro reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31
    rw [hfin_eq, getReg_setPC']
    have h7reg : s7.getReg reg = s6.getReg reg := by
      simp only [hs7_def, fvTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h15, h20, not_false_eq_true]
    rw [h7reg, hs6_reg reg h6 h7, hs5_reg reg h6 h10 h14,
        hs4_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31]
  · intro w hnotL hnotAB
    rw [hfin_eq, getMem_setPC',
        show s7.getMem w = s6.getMem w by simp [MachineState.getMem, hs7_mem],
        hs6_mem_eq w, Nat.add_zero, setDigestWords_getMem_outside _ _ _ w hnotL,
        show s5.getMem w = s4.getMem w by simp [MachineState.getMem, hs5_mem]]
    exact hs4_mem_s w hnotAB
  · rw [show (6482 : Nat) = 6 + (16 + (3 + (1 + (gfMulStepCount + (3 + (16 + (2 + 1))))))) by
          unfold gfMulStepCount; omega,
        execute_compose_pure h6, execute_compose_pure h16a, execute_compose_pure hmp,
        execute_compose_pure hj, ← hsj_def]
    simp only [instructionCycles, fvJalInstr]
    rw [execute_compose_pure hs4_ex, execute_compose_pure hpm, execute_compose_pure h16b,
        execute_compose_pure htp, hbne, ← hfin_def]
    simp only [pure_bind, Execution.charge, instructionCycles, fvBneInstr]

/-- Loop induction for `foldVecSub` (`rem` remaining iterations starting at `idx`, `idx + rem = halfLen`). -/
private theorem execute_foldVec_loop (image : Image) (libBase vecBase halfLen rAddr : Nat)
    (allowCoins : Bool) (hfull : HasVcrLibFull image libBase)
    (hvecA : vecBase % 8 = 0) (hvecB : vecBase + 64 * halfLen ≤ MEMORY_BYTES)
    (hvecDisj : ∀ k < 8 * halfLen, ¬ FoldVecScratch (BitVec.ofNat 64 (vecBase + 8 * k)))
    (hrA : rAddr % 8 = 0) (hrB : rAddr + 32 ≤ MEMORY_BYTES)
    (hrDisj : ∀ k < 4, ¬ FoldVecScratch (BitVec.ofNat 64 (rAddr + 8 * k)))
    (hrDisjVec : rAddr + 32 ≤ vecBase ∨ vecBase + 32 * halfLen ≤ rAddr)
    (orig : Nat → GF256) (r : GF256) :
    ∀ (rem idx : Nat) (_hpos : 0 < rem) (hsum : idx + rem = halfLen) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 301)) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x20 = BitVec.ofNat 64 idx →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) = BitVec.ofNat 64 vecBase →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) = BitVec.ofNat 64 halfLen →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedRA2)) = BitVec.ofNat 64 rAddr →
      readDigest s rAddr = r.bits →
      (∀ t < idx, readDigest s (vecBase + 32 * t) = (orig t + r * (orig t + orig (t + halfLen))).bits) →
      (∀ t, idx ≤ t → t < halfLen →
        readDigest s (vecBase + 32 * t) = (orig t).bits ∧
        readDigest s (vecBase + 32 * (t + halfLen)) = (orig (t + halfLen)).bits) →
      ∃ fin : MachineState,
        fin.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 349)) ∧
        (∀ t < halfLen, readDigest fin (vecBase + 32 * t) = (orig t + r * (orig t + orig (t + halfLen))).bits) ∧
        (∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
          reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
          reg ≠ .x20 → reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
          fin.getReg reg = s.getReg reg) ∧
        (∀ w : Word,
          (w.toNat < vecBase ∨ vecBase + 32 * halfLen ≤ w.toNat) →
          (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpB + 32 ≤ w.toNat) →
          fin.getMem w = s.getMem w) ∧
        execute image (6482 * rem) s allowCoins = pure ⟨.unfinished, fin, 6482 * rem, 0⟩ := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ rem' ih =>
    intro idx _ hsum s hpc hx3 hx20 hsL hsR hsRA2 hrval hdone htodo
    rcases execute_foldVec_step image libBase vecBase halfLen rAddr idx s allowCoins
      hfull (by omega) hvecA hvecB hvecDisj hrA hrB hrDisj hrDisjVec hpc hx3 hx20 hsL hsR hsRA2 with
      ⟨s1, hs1_pc, hs1_x20, hs1_L, hs1_reg, hs1_mem, hs1_ex⟩
    have hidx_eq := htodo idx (by omega) (by omega)
    have hs1_L' : readDigest s1 (vecBase + 32 * idx) =
        (orig idx + r * (orig idx + orig (idx + halfLen))).bits := by
      rw [hs1_L, hidx_eq.1, hidx_eq.2, hrval]
    have hdone1 : ∀ t < idx + 1,
        readDigest s1 (vecBase + 32 * t) = (orig t + r * (orig t + orig (t + halfLen))).bits := by
      intro t ht
      by_cases hti : t = idx
      · subst hti; exact hs1_L'
      · rw [readDigest_congr s1 s _ (fun k hk => hs1_mem _
          (fun l hl => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega))
          (by by_contra h; push_neg at h
              have heq : vecBase + 8 * (4 * t + k) = vecBase + 32 * t + 8 * k := by ring
              rw [← heq] at h
              exact hvecDisj (4 * t + k) (by omega) (Or.inl h)))]
        exact hdone t (by omega)
    cases rem' with
    | zero =>
      have hlast : idx + 1 = halfLen := by omega
      simp only [hlast, ↓reduceIte] at hs1_pc
      refine ⟨s1, hs1_pc, fun t ht => hdone1 t (by omega), hs1_reg, ?_, ?_⟩
      · intro w hnotV hnotAB
        exact hs1_mem w (fun k hk heq => by
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega) hnotAB
      · simpa [Nat.mul_one] using hs1_ex
    | succ rem'' =>
      have hnotLast : idx + 1 ≠ halfLen := by omega
      simp only [hnotLast, ↓reduceIte] at hs1_pc
      have hs1_saved : ∀ off, off = offSavedL ∨ off = offSavedR ∨ off = offSavedRA2 →
          s1.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getMem (BitVec.ofNat 64 (scratchState + off)) := by
        intro off hoff
        apply hs1_mem
        · intro k hk heq
          have heq2 : vecBase + 8 * (4 * idx + k) = vecBase + 32 * idx + 8 * k := by ring
          rw [← heq2] at heq
          rcases hoff with rfl | rfl | rfl
          · exact hvecDisj (4 * idx + k) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl heq.symm))))
          · exact hvecDisj (4 * idx + k) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr heq.symm))))
          · exact hvecDisj (4 * idx + k) (by omega) (Or.inr (Or.inr (Or.inl heq.symm)))
        · rcases hoff with rfl | rfl | rfl
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)]
            unfold scratchState offTmpA offTmpB offSavedL; omega
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)]
            unfold scratchState offTmpA offTmpB offSavedR; omega
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)]
            unfold scratchState offTmpA offTmpB offSavedRA2; omega
      have hs1_r : readDigest s1 rAddr = r.bits := by
        rw [readDigest_congr s1 s _ (fun k hk => hs1_mem _
          (fun l hl => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega))
          (by by_contra h; push_neg at h; exact hrDisj k hk (Or.inl h))), hrval]
      have htodo1 : ∀ t, idx + 1 ≤ t → t < halfLen →
          readDigest s1 (vecBase + 32 * t) = (orig t).bits ∧
          readDigest s1 (vecBase + 32 * (t + halfLen)) = (orig (t + halfLen)).bits := by
        intro t ht1 ht2
        constructor
        · rw [readDigest_congr s1 s _ (fun k hk => hs1_mem _
            (fun l hl => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega))
            (by by_contra h; push_neg at h
                have heq : vecBase + 8 * (4 * t + k) = vecBase + 32 * t + 8 * k := by ring
                rw [← heq] at h; exact hvecDisj (4 * t + k) (by omega) (Or.inl h)))]
          exact (htodo t (by omega) ht2).1
        · rw [readDigest_congr s1 s _ (fun k hk => hs1_mem _
            (fun l hl => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega))
            (by by_contra h; push_neg at h
                have heq : vecBase + 8 * (4 * (t + halfLen) + k) = vecBase + 32 * (t + halfLen) + 8 * k := by ring
                rw [← heq] at h; exact hvecDisj (4 * (t + halfLen) + k) (by omega) (Or.inl h)))]
          exact (htodo t (by omega) ht2).2
      rcases ih (idx + 1) (by omega) (by omega) s1 hs1_pc
        (by rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
        hs1_x20
        (by rw [hs1_saved _ (Or.inl rfl), hsL])
        (by rw [hs1_saved _ (Or.inr (Or.inl rfl)), hsR])
        (by rw [hs1_saved _ (Or.inr (Or.inr rfl)), hsRA2])
        hs1_r hdone1 htodo1 with
        ⟨fin, hfin_pc, hfin_vec, hfin_reg, hfin_mem, hfin_ex⟩
      refine ⟨fin, hfin_pc, hfin_vec,
        fun reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31 =>
          (hfin_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31).trans
            (hs1_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31),
        fun w hnotV hnotAB =>
          (hfin_mem w hnotV hnotAB).trans (hs1_mem w (fun k hk heq => by
            have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega) hnotAB),
        ?_⟩
      rw [show 6482 * (rem'' + 1 + 1) = 6482 + 6482 * (rem'' + 1) by ring,
          execute_compose_pure hs1_ex, hfin_ex]
      simp only [pure_bind, Execution.charge]

/-- Full RV64IM refinement of `foldVecSub` (`libBase + 296..350`, `7 + 6482 * halfLen` cycles, `0` oracle calls). -/
theorem execute_foldVecSub (image : Image) (libBase vecBase halfLen rAddr retIdx : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hfull : HasVcrLibFull image libBase)
    (hpos : 0 < halfLen)
    (hvecA : vecBase % 8 = 0) (hvecB : vecBase + 64 * halfLen ≤ MEMORY_BYTES)
    (hvecDisj : ∀ k < 8 * halfLen, ¬ FoldVecScratch (BitVec.ofNat 64 (vecBase + 8 * k)))
    (hrA : rAddr % 8 = 0) (hrB : rAddr + 32 ≤ MEMORY_BYTES)
    (hrDisj : ∀ k < 4, ¬ FoldVecScratch (BitVec.ofNat 64 (rAddr + 8 * k)))
    (hrDisjVec : rAddr + 32 ≤ vecBase ∨ vecBase + 32 * halfLen ≤ rAddr)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 296)))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 vecBase)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 halfLen)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 rAddr) :
    let orig : Nat → GF256 := fun i => ⟨readDigest s (vecBase + 32 * i)⟩
    let r : GF256 := ⟨readDigest s rAddr⟩
    ∃ fin : MachineState,
      fin.pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx) ∧
      (∀ t < halfLen, readDigest fin (vecBase + 32 * t) = (orig t + r * (orig t + orig (t + halfLen))).bits) ∧
      (∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
        reg ≠ .x20 → reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        fin.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (w.toNat < vecBase ∨ vecBase + 32 * halfLen ≤ w.toNat) →
        ¬ FoldVecScratch w →
        fin.getMem w = s.getMem w) ∧
      execute image (foldVecStepCount halfLen) s allowCoins =
        pure ⟨.unfinished, fin, foldVecStepCount halfLen, 0⟩ := by
  dsimp only
  set orig : Nat → GF256 := fun i => ⟨readDigest s (vecBase + 32 * i)⟩
  set r : GF256 := ⟨readDigest s rAddr⟩
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hsave_sl : HasSlice image (libBase + 296) fvSaveInstrs :=
    hasSlice_fullExtra hfull 86 _ (by decide) (by decide)
  have hldRa_sl : HasSlice image (libBase + 349) [bfpLdRaInstr] :=
    hasSlice_fullExtra hfull 139 _ (by decide) (by decide)
  have hret_sl : HasSlice image (libBase + 350) [bfpRetInstr] :=
    hasSlice_fullExtra hfull 140 _ (by decide) (by decide)
  -- 1. Save prologue (5 steps)
  have h5 := execute_linear_block image (libBase + 296) fvSaveInstrs s allowCoins hsave_sl hpc
    fvSave_lin (by
      intro k hk; have hk5 : k < 5 := by simpa [fvSaveInstrs] using hk
      interval_cases k
      · exact memValid_sd s .x3 .x1 0x300 scratchState (by omega) hx3
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      · apply memValid_sd _ .x3 .x14 0x370 scratchState (by omega) _
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
        simp only [fvSaveInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hx3]
      · apply memValid_sd _ .x3 .x15 0x378 scratchState (by omega) _
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
        simp only [fvSaveInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hx3]
      · apply memValid_sd _ .x3 .x16 0x368 scratchState (by omega) _
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
        simp only [fvSaveInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hx3]
      · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = fvSaveInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [← hs1_def] at h5
  change execute image 5 s allowCoins = pure ⟨.unfinished, s1, 5, 0⟩ at h5
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 301)) := by
    simp only [hs1_def, fvSaveInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [hs1_def, fvSaveInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_x0', signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]; rfl
  have hs1_reg : ∀ reg : Reg, reg ≠ .x20 → s1.getReg reg = s.getReg reg := by
    intro reg h20
    simp only [hs1_def, fvSaveInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      getReg_setMem', ne_eq, h20, not_false_eq_true]
  have hs1_mem_eq : ∀ w : Word, s1.getMem w =
      ((((s.setMem (BitVec.ofNat 64 (scratchState + offSavedRA)) (BitVec.ofNat 64 (0x1000 + 4 * retIdx))).setMem
          (BitVec.ofNat 64 (scratchState + offSavedL)) (BitVec.ofNat 64 vecBase)).setMem
          (BitVec.ofNat 64 (scratchState + offSavedR)) (BitVec.ofNat 64 halfLen)).setMem
          (BitVec.ofNat 64 (scratchState + offSavedRA2)) (BitVec.ofNat 64 rAddr)).getMem w := by
    intro w
    simp only [hs1_def, fvSaveInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
      getReg_setPC', getReg_setMem', hx1, hx3, hx14, hx15, hx16,
      signExtend12_ofNat_lt 0x300 (by omega), signExtend12_ofNat_lt 0x370 (by omega),
      signExtend12_ofNat_lt 0x378 (by omega), signExtend12_ofNat_lt 0x368 (by omega)]
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    rfl
  have hs1_mem_out : ∀ w : Word, ¬ FoldVecScratch w → s1.getMem w = s.getMem w := by
    intro w hnot
    rw [hs1_mem_eq w,
        getMem_setMem_ne' _ _ _ _ (fun h => hnot (Or.inr (Or.inr (Or.inl h)))),
        getMem_setMem_ne' _ _ _ _ (fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))),
        getMem_setMem_ne' _ _ _ _ (fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        getMem_setMem_ne' _ _ _ _ (fun h => hnot (Or.inr (Or.inl h)))]
  have hs1_ra : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedRA)) = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
    rw [hs1_mem_eq,
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedRA; omega) (by unfold scratchState offSavedRA2; omega) (by unfold offSavedRA offSavedRA2; omega)),
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedRA; omega) (by unfold scratchState offSavedR; omega) (by unfold offSavedRA offSavedR; omega)),
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedRA; omega) (by unfold scratchState offSavedL; omega) (by unfold offSavedRA offSavedL; omega)),
        getMem_setMem_eq']
  have hs1_sL : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) = BitVec.ofNat 64 vecBase := by
    rw [hs1_mem_eq,
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedL; omega) (by unfold scratchState offSavedRA2; omega) (by unfold offSavedL offSavedRA2; omega)),
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedL; omega) (by unfold scratchState offSavedR; omega) (by unfold offSavedL offSavedR; omega)),
        getMem_setMem_eq']
  have hs1_sR : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) = BitVec.ofNat 64 halfLen := by
    rw [hs1_mem_eq,
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedR; omega) (by unfold scratchState offSavedRA2; omega) (by unfold offSavedR offSavedRA2; omega)),
        getMem_setMem_eq']
  have hs1_sRA2 : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedRA2)) = BitVec.ofNat 64 rAddr := by
    rw [hs1_mem_eq, getMem_setMem_eq']
  -- 2. Main loop (6482 * halfLen steps)
  rcases execute_foldVec_loop image libBase vecBase halfLen rAddr allowCoins hfull
    hvecA hvecB hvecDisj hrA hrB hrDisj hrDisjVec orig r halfLen 0 hpos (Nat.zero_add _) s1
    hs1_pc (by rw [hs1_reg .x3 (by decide), hx3]) hs1_x20 hs1_sL hs1_sR hs1_sRA2
    (readDigest_congr s1 s _ (fun k hk => hs1_mem_out _ (hrDisj k hk)))
    (fun t ht => by omega)
    (fun t _ ht => ⟨
      readDigest_congr s1 s _ (fun k hk => hs1_mem_out _ (by
        have heq : vecBase + 8 * (4 * t + k) = vecBase + 32 * t + 8 * k := by ring
        rw [← heq]; exact hvecDisj (4 * t + k) (by omega))),
      readDigest_congr s1 s _ (fun k hk => hs1_mem_out _ (by
        have heq : vecBase + 8 * (4 * (t + halfLen) + k) = vecBase + 32 * (t + halfLen) + 8 * k := by ring
        rw [← heq]; exact hvecDisj (4 * (t + halfLen) + k) (by omega)))⟩) with
    ⟨s2, hs2_pc, hs2_vec, hs2_reg, hs2_mem, hloop⟩
  -- 3. Epilogue (2 steps)
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hs1_reg .x3 (by decide), hx3]
  have hfetch_ra : fetch image s2 = some (.base bfpLdRaInstr) :=
    fetch_of_hasSlice hldRa_sl s2 0 (by decide) (by simpa [Nat.add_zero] using hs2_pc)
  have hldRa := execute_step_base image s2 allowCoins bfpLdRaInstr hfetch_ra rfl
    (memValid_ld s2 .x1 .x3 0x300 scratchState (by omega) hs2_x3
      (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega))
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = execInstrBr s2 bfpLdRaInstr := ⟨_, rfl⟩
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 350)) := by
    rw [hs3_def]; simp only [bfpLdRaInstr, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  have hs3_x1 : s3.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
    rw [hs3_def]; simp only [bfpLdRaInstr, execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3, signExtend12_ofNat_lt 0x300 (by omega)]
    rw [← BitVec.ofNat_add]
    change s2.getMem (BitVec.ofNat 64 (scratchState + offSavedRA)) = _
    rw [hs2_mem _ (by
          by_contra h; push_neg at h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at h
          have hdiff : (scratchState + offSavedRA - vecBase) % 8 = 0 := by unfold scratchState offSavedRA; omega
          have hk : (scratchState + offSavedRA - vecBase) / 8 < 8 * halfLen := by omega
          have heq : vecBase + 8 * ((scratchState + offSavedRA - vecBase) / 8) = scratchState + offSavedRA := by omega
          have hsc := hvecDisj _ hk
          rw [heq] at hsc; exact hsc (Or.inr (Or.inl rfl)))
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)]
            unfold scratchState offTmpA offTmpB offSavedRA; omega), hs1_ra]
  have hfetch_ret : fetch image s3 = some (.base bfpRetInstr) :=
    fetch_of_hasSlice hret_sl s3 0 (by decide) (by simpa [Nat.add_zero] using hs3_pc)
  have hretStep := execute_step_base image s3 allowCoins bfpRetInstr hfetch_ret rfl rfl
  obtain ⟨fin, hfin_def⟩ : ∃ fin, fin = execInstrBr s3 bfpRetInstr := ⟨_, rfl⟩
  have hfin_eq : fin = s3.setPC (BitVec.ofNat 64 (0x1000 + 4 * retIdx)) := by
    rw [hfin_def]; simp only [bfpRetInstr, execInstrBr, hs3_x1, signExtend12_ofNat_lt 0 (by omega),
      BitVec.add_zero, setReg_x0']
    rw [jalr_mask_aligned (0x1000 + 4 * retIdx) (by omega) hret]
  have hfin_mem_s2 : ∀ w, fin.getMem w = s2.getMem w := by
    intro w; rw [hfin_eq, getMem_setPC', hs3_def]
    simp only [bfpLdRaInstr, execInstrBr, getMem_setPC', getMem_setReg']
  refine ⟨fin, by rw [hfin_eq, setPC_pc'],
    fun t ht => by rw [readDigest_congr fin s2 _ (fun k _ => hfin_mem_s2 _), hs2_vec t ht],
    fun reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31 => by
      rw [hfin_eq, getReg_setPC', hs3_def]
      simp only [bfpLdRaInstr, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h1, not_false_eq_true]
      rw [hs2_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31, hs1_reg reg h20],
    fun w hnotV hnotSc => by
      rw [hfin_mem_s2 w, hs2_mem w hnotV (by by_contra h; push_neg at h; exact hnotSc (Or.inl h)),
          hs1_mem_out w hnotSc],
    ?_⟩
  rw [show foldVecStepCount halfLen = 5 + (6482 * halfLen + (1 + 1)) by unfold foldVecStepCount; ring,
      execute_compose_pure h5, execute_compose_pure hloop, execute_compose_pure hldRa, ← hs3_def]
  simp only [instructionCycles, bfpLdRaInstr]
  rw [hretStep, ← hfin_def]
  simp only [pure_bind, Execution.charge, instructionCycles, bfpRetInstr]

/-! ## Section 3: `extractQuerySub` (`libBase + 351..367`, `12` or `17` cycles) -/

/-- Exact cycle count of `extractQuerySub` on slice index `qIdx`. -/
def extractQuerySteps (qIdx : Nat) : Nat :=
  if (5 * qIdx) % 64 < 60 then 12 else 17

/-- Pure bit-level equivalence between the 64-bit word shift/mask in `extractQuerySub`
and `CanopyVCRSpec.extractSeedSlice`. -/
private theorem extractSeedSlice_word_eq (d : Digest) (qIdx : Nat) (hq : qIdx < vcrSlicesPerSeed) :
    let bitOff := 5 * qIdx
    let wIdx := bitOff / 64
    let sh := bitOff % 64
    let v0 : Word := digestWord d wIdx >>> sh
    let v : Word := if sh < 60 then v0 else v0 ||| (digestWord d (wIdx + 1) <<< (64 - sh))
    (v &&& 31#64) = BitVec.ofNat 64 (extractSeedSlice d ⟨qIdx, hq⟩).val := by
  dsimp only
  have hq50 : qIdx < 50 := by unfold vcrSlicesPerSeed at hq; omega
  have hwIdx : 5 * qIdx / 64 < 4 := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h31 : ∀ (k : Fin 64), (31#64 : Word).getLsbD k.val = decide (k.val < 5) := by decide
  rw [BitVec.getLsbD_and, h31 ⟨i, hi⟩, BitVec.getLsbD_ofNat]
  by_cases hi5 : i < 5
  · simp only [hi5, decide_true, Bool.and_true, hi, Bool.true_and]
    unfold extractSeedSlice
    rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
    simp only [hi5, decide_true, Bool.true_and]
    by_cases hsh : 5 * qIdx % 64 < 60
    · simp only [hsh, ↓reduceIte, BitVec.getLsbD_ushiftRight, digestWord, BitVec.getLsbD_extractLsb']
      have hlt64 : 5 * qIdx % 64 + i < 64 := by omega
      simp only [hlt64, decide_true, Bool.true_and]
      congr 1; omega
    · simp only [hsh, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, digestWord, BitVec.getLsbD_extractLsb']
      by_cases hlo : 5 * qIdx % 64 + i < 64
      · have hlt : i < 64 - 5 * qIdx % 64 := by omega
        simp only [hlo, decide_true, Bool.true_and, hlt, Bool.not_true, Bool.false_and,
          Bool.and_false, Bool.or_false]
        congr 1; omega
      · have hnotlt : ¬ (i < 64 - 5 * qIdx % 64) := by omega
        have hlt64 : i - (64 - 5 * qIdx % 64) < 64 := by omega
        simp only [hlo, decide_false, Bool.false_and, Bool.false_or, hnotlt,
          Bool.not_false, hi, hlt64, decide_true, Bool.true_and]
        congr 1; omega
  · simp only [hi5, decide_false, Bool.and_false]
    have hlt32 : (extractSeedSlice d ⟨qIdx, hq⟩).val < 2 ^ 5 := (extractSeedSlice d ⟨qIdx, hq⟩).isLt
    have hlti : (extractSeedSlice d ⟨qIdx, hq⟩).val < 2 ^ i :=
      lt_of_lt_of_le hlt32 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlti, Bool.and_false]

/-- Full RV64IM refinement of `extractQuerySub` (`libBase + 351..367`, `0` oracle calls). -/
theorem execute_extractQuerySub (image : Image) (libBase seedAddr qIdx retIdx : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hfull : HasVcrLibFull image libBase)
    (hq : qIdx < vcrSlicesPerSeed)
    (hsA : seedAddr % 8 = 0) (hsB : seedAddr + 32 ≤ MEMORY_BYTES)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 351)))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 seedAddr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 qIdx) :
    let seed : Digest := readDigest s seedAddr
    ∃ fin : MachineState,
      fin.pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx) ∧
      fin.getReg .x10 = BitVec.ofNat 64 (extractSeedSlice seed ⟨qIdx, hq⟩).val ∧
      fin.mem = s.mem ∧
      (∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
        fin.getReg reg = s.getReg reg) ∧
      execute image (extractQuerySteps qIdx) s allowCoins =
        pure ⟨.unfinished, fin, extractQuerySteps qIdx, 0⟩ := by
  dsimp only
  have hq50 : qIdx < 50 := by unfold vcrSlicesPerSeed at hq; omega
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  set bitOff := 5 * qIdx
  set wIdx := bitOff / 64
  set sh := bitOff % 64
  have hwIdx_lt : wIdx < 4 := by omega
  have hbitOff_eq : (BitVec.ofNat 64 qIdx <<< 2) + BitVec.ofNat 64 qIdx = BitVec.ofNat 64 bitOff := by
    rw [bv_ofNat_shl, ← BitVec.ofNat_add]; congr 1; unfold bitOff; ring
  have hwIdx_eq : BitVec.ofNat 64 bitOff >>> 6 = BitVec.ofNat 64 wIdx := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp only [bitOff]; omega : bitOff < 2 ^ 64),
        Nat.mod_eq_of_lt (by dsimp only [wIdx, bitOff]; omega : wIdx < 2 ^ 64),
        Nat.shiftRight_eq_div_pow]
  have hsh_eq : BitVec.ofNat 64 bitOff &&& BitVec.ofNat 64 0x3f = BitVec.ofNat 64 sh := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp only [bitOff]; omega : bitOff < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 0x3f < 2 ^ 64),
        Nat.mod_eq_of_lt (by dsimp only [sh, bitOff]; omega : sh < 2 ^ 64),
        show (0x3f : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have haddr_eq : BitVec.ofNat 64 seedAddr + (BitVec.ofNat 64 wIdx <<< 3) =
      BitVec.ofNat 64 (seedAddr + 8 * wIdx) := by
    rw [bv_ofNat_shl, ← BitVec.ofNat_add]; congr 1; ring
  have hpre_sl : HasSlice image (libBase + 351) eqPreInstrs :=
    hasSlice_fullExtra hfull 141 _ (by decide) (by decide)
  have hbltu_sl : HasSlice image (libBase + 360) [eqBltuInstr] :=
    hasSlice_fullExtra hfull 150 _ (by decide) (by decide)
  have hcross_sl : HasSlice image (libBase + 361) eqCrossInstrs :=
    hasSlice_fullExtra hfull 151 _ (by decide) (by decide)
  have hmask_sl : HasSlice image (libBase + 366) [eqMaskInstr] :=
    hasSlice_fullExtra hfull 156 _ (by decide) (by decide)
  have hret_sl : HasSlice image (libBase + 367) [bfpRetInstr] :=
    hasSlice_fullExtra hfull 157 _ (by decide) (by decide)
  -- 1. Prefix (9 steps)
  have h9 := execute_linear_block image (libBase + 351) eqPreInstrs s allowCoins hpre_sl hpc
    eqPre_lin (by
      intro k hk; have hk9 : k < 9 := by simpa [eqPreInstrs] using hk
      interval_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · apply memValid_ld _ .x13 .x7 0 (seedAddr + 8 * wIdx) (by omega) _ (by omega) (by omega)
        simp only [eqPreInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
          getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx10, hx11,
          show (2#6 : BitVec 6).toNat = 2 from rfl, show (6#6 : BitVec 6).toNat = 6 from rfl,
          show (3#6 : BitVec 6).toNat = 3 from rfl, hbitOff_eq, hwIdx_eq, haddr_eq]
      · rfl
      · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = eqPreInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [← hs1_def] at h9
  change execute image 9 s allowCoins = pure ⟨.unfinished, s1, 9, 0⟩ at h9
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 360)) := by
    simp only [hs1_def, eqPreInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, eqPreInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hs1_reg : ∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x13 →
      s1.getReg reg = s.getReg reg := by
    intro reg h6 h7 h10 h12 h13
    simp only [hs1_def, eqPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h6, h7, h10, h12, h13, not_false_eq_true]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 60 := by
    simp only [hs1_def, eqPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_x0', signExtend12_ofNat_lt 0x3c (by omega), BitVec.zero_add]; rfl
  have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 (seedAddr + 8 * wIdx) := by
    simp only [hs1_def, eqPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx10, hx11,
      show (2#6 : BitVec 6).toNat = 2 from rfl, show (6#6 : BitVec 6).toNat = 6 from rfl,
      show (3#6 : BitVec 6).toNat = 3 from rfl, hbitOff_eq, hwIdx_eq, haddr_eq]
  have hs1_x12 : s1.getReg .x12 = BitVec.ofNat 64 sh := by
    simp only [hs1_def, eqPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx11,
      signExtend12_ofNat_lt 0x3f (by omega), show (2#6 : BitVec 6).toNat = 2 from rfl,
      hbitOff_eq, hsh_eq]
  have hs1_x10 : s1.getReg .x10 = digestWord (readDigest s seedAddr) wIdx >>> sh := by
    have hdw := digestWord_readDigest s seedAddr wIdx hwIdx_lt
    have hsh_lt64 : sh < 64 := Nat.mod_lt _ (by omega)
    have hsh6 : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt hsh_lt64]
    simp only [hs1_def, eqPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true,
      hx10, hx11, signExtend12_ofNat_lt 0x3f (by omega), signExtend12_ofNat_lt 0 (by omega),
      BitVec.add_zero, show (2#6 : BitVec 6).toNat = 2 from rfl,
      show (6#6 : BitVec 6).toNat = 6 from rfl, show (3#6 : BitVec 6).toNat = 3 from rfl,
      hbitOff_eq, hwIdx_eq, hsh_eq, haddr_eq]
    change s.getMem (BitVec.ofNat 64 (seedAddr + 8 * wIdx)) >>> ((BitVec.ofNat 64 sh).toNat % 64) = _
    rw [← hdw, hsh6]
  -- 2. BLTU (1 step)
  have hfetch_bltu : fetch image s1 = some (.base eqBltuInstr) :=
    fetch_of_hasSlice hbltu_sl s1 0 (by decide) (by simpa [Nat.add_zero] using hs1_pc)
  have hbltu := execute_step_base image s1 allowCoins eqBltuInstr hfetch_bltu rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 eqBltuInstr := ⟨_, rfl⟩
  -- Helper for tail (mask + ret, 2 steps) from any state sm at libBase + 366
  have htail : ∀ (sm : MachineState) (v : Word),
      sm.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 366)) →
      sm.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx) →
      sm.getReg .x10 = v →
      sm.mem = s.mem →
      (∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
        sm.getReg reg = s.getReg reg) →
      ∃ fin : MachineState,
        fin.pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx) ∧
        fin.getReg .x10 = (v &&& 31#64) ∧
        fin.mem = s.mem ∧
        (∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
          fin.getReg reg = s.getReg reg) ∧
        execute image 2 sm allowCoins = pure ⟨.unfinished, fin, 2, 0⟩ := by
    intro sm v hmpc hmx1 hmx10 hmmem hmreg
    have hf1 : fetch image sm = some (.base eqMaskInstr) :=
      fetch_of_hasSlice hmask_sl sm 0 (by decide) (by simpa [Nat.add_zero] using hmpc)
    have hm1 := execute_step_base image sm allowCoins eqMaskInstr hf1 rfl rfl
    obtain ⟨sm1, hsm1_def⟩ : ∃ sm1, sm1 = execInstrBr sm eqMaskInstr := ⟨_, rfl⟩
    have hsm1_pc : sm1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 367)) := by
      rw [hsm1_def]; simp only [eqMaskInstr, execInstrBr, setPC_pc', hmpc, pc_add_four]
    have hsm1_x1 : sm1.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
      rw [hsm1_def]; simp only [eqMaskInstr, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hmx1]
    have hf2 : fetch image sm1 = some (.base bfpRetInstr) :=
      fetch_of_hasSlice hret_sl sm1 0 (by decide) (by simpa [Nat.add_zero] using hsm1_pc)
    have hm2 := execute_step_base image sm1 allowCoins bfpRetInstr hf2 rfl rfl
    obtain ⟨fin, hfin_def⟩ : ∃ fin, fin = execInstrBr sm1 bfpRetInstr := ⟨_, rfl⟩
    have hfin_eq : fin = sm1.setPC (BitVec.ofNat 64 (0x1000 + 4 * retIdx)) := by
      rw [hfin_def]; simp only [bfpRetInstr, execInstrBr, hsm1_x1, signExtend12_ofNat_lt 0 (by omega),
        BitVec.add_zero, setReg_x0']
      rw [jalr_mask_aligned (0x1000 + 4 * retIdx) (by omega) hret]
    refine ⟨fin, by rw [hfin_eq, setPC_pc'], ?_, ?_, ?_, ?_⟩
    · rw [hfin_eq, getReg_setPC', hsm1_def]
      simp only [eqMaskInstr, execInstrBr, getReg_setPC', getReg_setReg_eq', hmx10,
        signExtend12_ofNat_lt 0x1f (by omega)]; rfl
    · rw [hfin_eq, setPC_mem, hsm1_def]; simp only [eqMaskInstr, execInstrBr, setPC_mem, setReg_mem, hmmem]
    · intro reg h6 h7 h10 h12 h13 h14
      rw [hfin_eq, getReg_setPC', hsm1_def]
      simp only [eqMaskInstr, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h10, not_false_eq_true]
      exact hmreg reg h6 h7 h10 h12 h13 h14
    · rw [show (2 : Nat) = 1 + 1 from rfl, execute_compose_pure hm1, ← hsm1_def]
      simp only [instructionCycles, eqMaskInstr]
      rw [hm2, ← hfin_def]
      simp only [pure_bind, Execution.charge, instructionCycles, bfpRetInstr]
  have hspec := extractSeedSlice_word_eq (readDigest s seedAddr) qIdx hq
  by_cases hsh : sh < 60
  · -- Branch taken: jump directly to libBase + 366 (12 steps total)
    have hlt_bv : BitVec.ult (BitVec.ofNat 64 sh) (BitVec.ofNat 64 60) = true := by
      rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 60 < 2 ^ 64)]
      exact decide_eq_true hsh
    have hs2_eq : s2 = s1.setPC (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 366))) := by
      rw [hs2_def]; simp only [eqBltuInstr, execInstrBr, hs1_x12, hs1_x6, hlt_bv, ↓reduceIte, hs1_pc, se13_eq]
      rw [← BitVec.ofNat_add, show 0x1000 + 4 * (libBase + 360) + 4 * 6 = 0x1000 + 4 * (libBase + 366) by omega]
    rcases htail s2 (digestWord (readDigest s seedAddr) wIdx >>> sh)
      (by rw [hs2_eq, setPC_pc'])
      (by rw [hs2_eq, getReg_setPC', hs1_reg .x1 (by decide) (by decide) (by decide) (by decide) (by decide), hx1])
      (by rw [hs2_eq, getReg_setPC', hs1_x10])
      (by rw [hs2_eq, setPC_mem, hs1_mem])
      (fun reg h6 h7 h10 h12 h13 _ => by rw [hs2_eq, getReg_setPC', hs1_reg reg h6 h7 h10 h12 h13]) with
      ⟨fin, hfin_pc, hfin_x10, hfin_mem, hfin_reg, h2⟩
    refine ⟨fin, hfin_pc, ?_, hfin_mem, hfin_reg, ?_⟩
    · rw [hfin_x10]; simpa [bitOff, wIdx, sh, hsh] using hspec
    · unfold extractQuerySteps; simp only [show (5 * qIdx) % 64 < 60 from hsh, ↓reduceIte]
      rw [show (12 : Nat) = 9 + (1 + 2) by omega,
          execute_compose_pure h9, execute_compose_pure hbltu, ← hs2_def]
      simp only [instructionCycles, eqBltuInstr]
      rw [h2]; simp only [pure_bind, Execution.charge]
  · -- Branch not taken: execute 5-insn cross-word merge (17 steps total)
    have hlt_bv : BitVec.ult (BitVec.ofNat 64 sh) (BitVec.ofNat 64 60) = false := by
      rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 60 < 2 ^ 64)]
      exact decide_eq_false hsh
    have hs2_eq : s2 = s1.setPC (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 361))) := by
      rw [hs2_def]; simp only [eqBltuInstr, execInstrBr, hs1_x12, hs1_x6, hlt_bv, Bool.false_eq_true,
        ↓reduceIte, hs1_pc, pc_add_four]
    have hwIdx1 : wIdx + 1 < 4 := by omega
    have h5 := execute_linear_block image (libBase + 361) eqCrossInstrs s2 allowCoins hcross_sl
      (by rw [hs2_eq, setPC_pc']) eqCross_lin (by
        intro k hk; have hk5 : k < 5 := by simpa [eqCrossInstrs] using hk
        interval_cases k
        · exact memValid_ld s2 .x14 .x7 8 (seedAddr + 8 * wIdx) (by omega)
            (by rw [hs2_eq, getReg_setPC', hs1_x7]) (by omega) (by omega)
        · rfl
        · rfl
        · rfl
        · rfl)
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = eqCrossInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
    rw [← hs3_def] at h5
    change execute image 5 s2 allowCoins = pure ⟨.unfinished, s3, 5, 0⟩ at h5
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 366)) := by
      simp only [hs3_def, eqCrossInstrs, List.foldl, execInstrBr, setPC_pc', hs2_eq, pc_add_four]
    have hs3_mem : s3.mem = s.mem := by
      simp only [hs3_def, eqCrossInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem, hs2_eq, hs1_mem]
    have hs3_reg : ∀ reg : Reg, reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x14 → s3.getReg reg = s1.getReg reg := by
      intro reg h6 h10 h14
      simp only [hs3_def, eqCrossInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h6, h10, h14, not_false_eq_true, hs2_eq]
    have hs3_x10 : s3.getReg .x10 =
        (digestWord (readDigest s seedAddr) wIdx >>> sh) |||
        (digestWord (readDigest s seedAddr) (wIdx + 1) <<< (64 - sh)) := by
      have hdw1 := digestWord_readDigest s seedAddr (wIdx + 1) hwIdx1
      have hsh_lt64 : sh < 64 := Nat.mod_lt _ (by omega)
      have hsub : BitVec.ofNat 64 64 - BitVec.ofNat 64 sh = BitVec.ofNat 64 (64 - sh) :=
        bv_ofNat_sub 64 sh (by omega) (by decide)
      have hsh6 : (BitVec.ofNat 64 (64 - sh)).toNat % 64 = 64 - sh := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 - sh < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by dsimp only [sh, bitOff] at hsh ⊢; omega)
      simp only [hs3_def, eqCrossInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', getMem_setPC', getMem_setReg', getReg_x0', ne_eq, reduceCtorEq,
        not_false_eq_true, hs2_eq, hs1_x7, hs1_x10, hs1_x12,
        signExtend12_ofNat_lt 8 (by omega), signExtend12_ofNat_lt 0x40 (by omega), BitVec.zero_add]
      rw [← BitVec.ofNat_add, show seedAddr + 8 * wIdx + 8 = seedAddr + 8 * (wIdx + 1) by ring]
      change (digestWord (readDigest s seedAddr) wIdx >>> sh) |||
        (s1.getMem (BitVec.ofNat 64 (seedAddr + 8 * (wIdx + 1))) <<< ((BitVec.ofNat 64 64 - BitVec.ofNat 64 sh).toNat % 64)) = _
      simp only [MachineState.getMem, hs1_mem]
      change (digestWord (readDigest s seedAddr) wIdx >>> sh) |||
        (s.getMem (BitVec.ofNat 64 (seedAddr + 8 * (wIdx + 1))) <<< ((BitVec.ofNat 64 64 - BitVec.ofNat 64 sh).toNat % 64)) = _
      rw [← hdw1, hsub, hsh6]
    rcases htail s3
      ((digestWord (readDigest s seedAddr) wIdx >>> sh) |||
        (digestWord (readDigest s seedAddr) (wIdx + 1) <<< (64 - sh)))
      hs3_pc
      (by rw [hs3_reg .x1 (by decide) (by decide) (by decide),
              hs1_reg .x1 (by decide) (by decide) (by decide) (by decide) (by decide), hx1])
      hs3_x10 hs3_mem
      (fun reg h6 h7 h10 h12 h13 h14 => by
        rw [hs3_reg reg h6 h10 h14, hs1_reg reg h6 h7 h10 h12 h13]) with
      ⟨fin, hfin_pc, hfin_x10, hfin_mem, hfin_reg, h2⟩
    refine ⟨fin, hfin_pc, ?_, hfin_mem, hfin_reg, ?_⟩
    · rw [hfin_x10]; simpa [bitOff, wIdx, sh, hsh] using hspec
    · unfold extractQuerySteps; simp only [show ¬ ((5 * qIdx) % 64 < 60) from hsh, ↓reduceIte]
      rw [show (17 : Nat) = 9 + (1 + (5 + 2)) by omega,
          execute_compose_pure h9, execute_compose_pure hbltu, ← hs2_def]
      simp only [instructionCycles, eqBltuInstr]
      rw [execute_compose_pure h5, h2]; simp only [pure_bind, Execution.charge]

/-! ## Section 4: `climbFromProofSub` (`climbBase + 0..37`, `depth` oracle calls) -/

/-- Exact step count of one level of `climbFromProofSub` (bit 0: 20 steps, bit 1: 29 steps). -/
def climbLevelSteps (idx : Nat) : Nat :=
  if idx % 2 = 0 then 20 else 29

/-- Exact cycle count of one level of `climbFromProofSub` (includes `COMPRESSION_CYCLES`). -/
def climbLevelCycles (idx : Nat) : Nat :=
  (if idx % 2 = 0 then 19 else 28) + COMPRESSION_CYCLES

/-- Total step count of `climbFromProofSub` for `depth` levels starting at `idx`. -/
def climbSteps (idx : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => climbLevelSteps idx + climbSteps (idx / 2) d

/-- Total cycle count of `climbFromProofSub` for `depth` levels starting at `idx`. -/
def climbCycles (idx : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => climbLevelCycles idx + climbCycles (idx / 2) d

/-- Upper bound on `climbSteps` (useful for `STEP_LIMIT` termination). -/
theorem climbSteps_le (idx depth : Nat) : climbSteps idx depth ≤ 29 * depth + 1 := by
  induction depth generalizing idx with
  | zero => simp [climbSteps]
  | succ d ih =>
    simp only [climbSteps, climbLevelSteps]
    have h1 := ih (idx / 2)
    split <;> omega

/-- Polymorphic oracle model for `climbFromProofSub`, returning `(finalRoot, intermediateDigests)`. -/
def climbTraceOracle (cur : Digest) (idx : Nat) : List Digest → OracleComp World (Digest × List Digest)
  | [] => pure (cur, [])
  | sib :: rest => do
    let next ← World.query (.inr (.inl (if idx % 2 = 0 then sib ++ cur else cur ++ sib)))
    let (root, ds) ← climbTraceOracle next (idx / 2) rest
    pure (root, next :: ds)

/-- Simulating `climbTraceOracle` against a deterministic `compress` yields `climbPath` as `fst`. -/
theorem climbTraceOracle_simulate {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (cur : Digest) (idx : Nat) (sibs : List Digest) :
    ∃ ds : List Digest,
      simulateQ impl (climbTraceOracle cur idx sibs) = pure (climbPath compress cur idx sibs, ds) := by
  induction sibs generalizing cur idx with
  | nil => exact ⟨[], by simp [climbTraceOracle, climbPath]⟩
  | cons sib rest ih =>
    dsimp only [climbTraceOracle, climbPath]
    by_cases h0 : idx % 2 = 0
    · rw [simulateQ_bind, simulateQ_spec_query, hcomp, LawfulMonad.pure_bind]
      simp only [h0, show ¬ (0 = 1) by decide, ↓reduceIte, combine]
      rcases ih (compress (sib ++ cur)) (idx / 2) with ⟨ds, hds⟩
      refine ⟨compress (sib ++ cur) :: ds, ?_⟩
      rw [simulateQ_bind, hds, LawfulMonad.pure_bind, simulateQ_pure]
    · have h1 : idx % 2 = 1 := by omega
      rw [simulateQ_bind, simulateQ_spec_query, hcomp, LawfulMonad.pure_bind]
      simp only [h1, show ¬ (1 = 0) by decide, ↓reduceIte, combine]
      rcases ih (compress (cur ++ sib)) (idx / 2) with ⟨ds, hds⟩
      refine ⟨compress (cur ++ sib) :: ds, ?_⟩
      rw [simulateQ_bind, hds, LawfulMonad.pure_bind, simulateQ_pure]

/-- Polymorphic oracle model for `climbFromProofSub` (root only). -/
def climbOracle (cur : Digest) (idx : Nat) : List Digest → OracleComp World Digest
  | [] => pure cur
  | sib :: rest => do
    let next ← World.query (.inr (.inl (if idx % 2 = 0 then sib ++ cur else cur ++ sib)))
    climbOracle next (idx / 2) rest

theorem climbTraceOracle_fst (cur : Digest) (idx : Nat) (sibs : List Digest) :
    Prod.fst <$> climbTraceOracle cur idx sibs = climbOracle cur idx sibs := by
  induction sibs generalizing cur idx with
  | nil => simp [climbTraceOracle, climbOracle]
  | cons sib rest ih =>
    simp only [climbTraceOracle, climbOracle, map_bind]
    congr 1; funext next
    simp only [map_pure, bind_pure_comp]
    exact ih next (idx / 2)

/-- Simulating `climbOracle` against a deterministic `compress` yields `CanopyVCRSpec.climbPath`. -/
theorem climbOracle_simulate {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (cur : Digest) (idx : Nat) (sibs : List Digest) :
    simulateQ impl (climbOracle cur idx sibs) = pure (climbPath compress cur idx sibs) := by
  rw [← climbTraceOracle_fst, simulateQ_map]
  rcases climbTraceOracle_simulate impl compress hcomp cur idx sibs with ⟨ds, hds⟩
  rw [hds, map_pure]

/-- Single level of `climbFromProofSub` (`climbBase + 0..36`, 1 compress call). -/
private theorem execute_climb_step (image : Image) (climbBase bufAddr sibPtr idx depth : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hcl : HasClimbProof image climbBase)
    (hdepth : 0 < depth) (hdepthLt : depth < 2 ^ 64)
    (hidxLt : idx < 2 ^ 64)
    (hbufA : bufAddr % 8 = 0) (hbufB : bufAddr + 64 ≤ MEMORY_BYTES)
    (hsibA : sibPtr % 8 = 0) (hsibB : sibPtr + 32 ≤ MEMORY_BYTES)
    (hdisj : sibPtr + 32 ≤ bufAddr ∨ bufAddr + 64 ≤ sibPtr)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * climbBase))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 idx)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 bufAddr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 sibPtr)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 depth) :
    let cur := readDigest s bufAddr
    let sib := readDigest s sibPtr
    ∃ stepFin : Digest → MachineState,
      (∀ d : Digest,
        (stepFin d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if depth = 1 then climbBase + 37 else climbBase)) ∧
        (stepFin d).getReg .x20 = BitVec.ofNat 64 (idx / 2) ∧
        (stepFin d).getReg .x25 = BitVec.ofNat 64 (sibPtr + 32) ∧
        (stepFin d).getReg .x29 = BitVec.ofNat 64 (depth - 1) ∧
        readDigest (stepFin d) bufAddr = d ∧
        (∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
          reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x20 → reg ≠ .x25 → reg ≠ .x29 →
          (stepFin d).getReg reg = s.getReg reg) ∧
        (∀ w : Word,
          (w.toNat < bufAddr ∨ bufAddr + 64 ≤ w.toNat) →
          (stepFin d).getMem w = s.getMem w)) ∧
      execute image (climbLevelSteps idx) s allowCoins =
        (do
          let d ← World.query (.inr (.inl (if idx % 2 = 0 then sib ++ cur else cur ++ sib)))
          pure ⟨.unfinished, stepFin d, climbLevelCycles idx, 1⟩) := by
  dsimp only
  set cur := readDigest s bufAddr
  set sib := readDigest s sibPtr
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have handi_sl : HasSlice image climbBase [climbAndiInstr] :=
    hasSlice_climb hcl 0 _ (by decide) (by decide)
  have hbeq_sl : HasSlice image (climbBase + 1) [climbBeqInstr] :=
    hasSlice_climb hcl 1 _ (by decide) (by decide)
  have hcp0_sl : HasSlice image (climbBase + 2) (copyDigestInstrs .x21 .x21 0 32) :=
    hasSlice_climb hcl 2 _ (by decide) (by decide)
  have hcp1_sl : HasSlice image (climbBase + 10) (copyDigestInstrs .x25 .x21 0 0) :=
    hasSlice_climb hcl 10 _ (by decide) (by decide)
  have hjal_sl : HasSlice image (climbBase + 18) [climbJalInstr] :=
    hasSlice_climb hcl 18 _ (by decide) (by decide)
  have hcp2_sl : HasSlice image (climbBase + 19) (copyDigestInstrs .x25 .x21 0 32) :=
    hasSlice_climb hcl 19 _ (by decide) (by decide)
  have hcomp_sl : HasSlice image (climbBase + 27) compressScratchInstrs :=
    hasSlice_climb hcl 27 _ (by decide) (by decide)
  have htail_sl : HasSlice image (climbBase + 33) climbTailPreInstrs :=
    hasSlice_climb hcl 33 _ (by decide) (by decide)
  have hbne_sl : HasSlice image (climbBase + 36) [climbBneInstr] :=
    hasSlice_climb hcl 36 _ (by decide) (by decide)
  -- ANDI + BEQ (2 steps)
  have hf_andi : fetch image s = some (.base climbAndiInstr) :=
    fetch_of_hasSlice handi_sl s 0 (by decide) (by simpa [Nat.add_zero] using hpc)
  have handi := execute_step_base image s allowCoins climbAndiInstr hf_andi rfl rfl
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = execInstrBr s climbAndiInstr := ⟨_, rfl⟩
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (climbBase + 1)) := by
    rw [hs1_def]; simp only [climbAndiInstr, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 (idx % 2) := by
    rw [hs1_def]; simp only [climbAndiInstr, execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hx20, signExtend12_ofNat_lt 1 (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hidxLt, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx % 2 < 2 ^ 64),
        show (1 : Nat) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hs1_reg : ∀ reg : Reg, reg ≠ .x7 → s1.getReg reg = s.getReg reg := by
    intro reg h7; rw [hs1_def]
    simp only [climbAndiInstr, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h7, not_false_eq_true]
  have hs1_mem : s1.mem = s.mem := by
    rw [hs1_def]; simp only [climbAndiInstr, execInstrBr, setPC_mem, setReg_mem]
  have hf_beq : fetch image s1 = some (.base climbBeqInstr) :=
    fetch_of_hasSlice hbeq_sl s1 0 (by decide) (by simpa [Nat.add_zero] using hs1_pc)
  have hbeq := execute_step_base image s1 allowCoins climbBeqInstr hf_beq rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 climbBeqInstr := ⟨_, rfl⟩
  -- Build state sPre at climbBase + 27 with exact buffer contents
  have hpre : ∃ sPre : MachineState,
      sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * (climbBase + 27)) ∧
      readBuffer sPre bufAddr 64 =
        (if idx % 2 = 0 then sib ++ cur else cur ++ sib) ∧
      (∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → sPre.getReg reg = s.getReg reg) ∧
      (∀ w : Word, (w.toNat < bufAddr ∨ bufAddr + 64 ≤ w.toNat) → sPre.getMem w = s.getMem w) ∧
      execute image (if idx % 2 = 0 then 10 else 19) s allowCoins =
        pure ⟨.unfinished, sPre, if idx % 2 = 0 then 10 else 19, 0⟩ := by
    by_cases h0 : idx % 2 = 0
    · have hs2_eq : s2 = s1.setPC (BitVec.ofNat 64 (0x1000 + 4 * (climbBase + 19))) := by
        rw [hs2_def]; simp only [climbBeqInstr, execInstrBr, hs1_x7, h0, getReg_x0',
          beq_self_eq_true, ↓reduceIte, hs1_pc, se13_clBeq]
        rw [← BitVec.ofNat_add, show 0x1000 + 4 * (climbBase + 1) + 4 * 18 = 0x1000 + 4 * (climbBase + 19) by omega]
      have hcp2 := execute_copyDigest image (climbBase + 19) .x25 .x21 0 32 sibPtr bufAddr s2 allowCoins
        hcp2_sl (by rw [hs2_eq, setPC_pc'])
        (by rw [hs2_eq, getReg_setPC', hs1_reg .x25 (by decide), hx25])
        (by rw [hs2_eq, getReg_setPC', hs1_reg .x21 (by decide), hx21])
        (by decide) (by decide) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨sPre, hsPre_def⟩ : ∃ sPre, sPre = copyDigestState s2 sibPtr bufAddr 0 32 (climbBase + 19) := ⟨_, rfl⟩
      have hcp2' : execute image 8 s2 allowCoins = pure ⟨.unfinished, sPre, 8, 0⟩ := by
        rw [hsPre_def]; exact hcp2
      have hsPre_buf : readBuffer sPre bufAddr 64 = sib ++ cur := by
        rw [readBuffer_64_eq_readDigest sPre bufAddr hbufA]
        have hlo : readDigest sPre bufAddr = cur := by
          apply readDigest_congr; intro k hk
          rw [hsPre_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg']
          rw [setDigestWords_getMem_outside _ _ _ _ (fun l hl => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega)),
              hs2_eq, getMem_setPC']; simp only [MachineState.getMem, hs1_mem]
        have hhi : readDigest sPre (bufAddr + 32) = sib := by
          rw [hsPre_def]; simp only [copyDigestState, Nat.add_zero]
          rw [readDigest_congr _ (setDigestWords s2 (bufAddr + 32) (readDigest s2 sibPtr)) _
                (fun k _ => by simp only [getMem_setPC', getMem_setReg']),
              readDigest_setDigestWords_eq _ _ _ (by omega)]
          exact readDigest_congr s2 s _ (fun k _ => by rw [hs2_eq, getMem_setPC']; simp only [MachineState.getMem, hs1_mem])
        rw [hlo, hhi]
      refine ⟨sPre, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsPre_def]; simp only [copyDigestState, setPC_pc']
      · simp only [h0, ↓reduceIte, hsPre_buf]
      · intro reg h6 h7
        rw [hsPre_def]; simp only [copyDigestState, getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, h6, not_false_eq_true]
        rw [hs2_eq, getReg_setPC', hs1_reg reg h7]
      · intro w hnot
        rw [hsPre_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg']
        rw [setDigestWords_getMem_outside _ _ _ w (fun k hk heq => by
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega),
            hs2_eq, getMem_setPC']; simp only [MachineState.getMem, hs1_mem]
      · simp only [h0, ↓reduceIte]
        rw [show (10 : Nat) = 1 + (1 + 8) by omega, execute_compose_pure handi, ← hs1_def]
        simp only [instructionCycles, climbAndiInstr]
        rw [execute_compose_pure hbeq, ← hs2_def]
        simp only [instructionCycles, climbBeqInstr]
        rw [hcp2']; simp only [pure_bind, Execution.charge]
    · have h1 : idx % 2 = 1 := by omega
      have hs2_eq : s2 = s1.setPC (BitVec.ofNat 64 (0x1000 + 4 * (climbBase + 2))) := by
        rw [hs2_def]; simp only [climbBeqInstr, execInstrBr, hs1_x7, h1, getReg_x0', hs1_pc, pc_add_four]
        have hne : (BitVec.ofNat 64 1 == 0#64) = false := by decide
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hcp0 := execute_copyDigest image (climbBase + 2) .x21 .x21 0 32 bufAddr bufAddr s2 allowCoins
        hcp0_sl (by rw [hs2_eq, setPC_pc'])
        (by rw [hs2_eq, getReg_setPC', hs1_reg .x21 (by decide), hx21])
        (by rw [hs2_eq, getReg_setPC', hs1_reg .x21 (by decide), hx21])
        (by decide) (by decide) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = copyDigestState s2 bufAddr bufAddr 0 32 (climbBase + 2) := ⟨_, rfl⟩
      have hcp0' : execute image 8 s2 allowCoins = pure ⟨.unfinished, s3, 8, 0⟩ := by
        rw [hs3_def]; exact hcp0
      have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (climbBase + 10)) := by
        rw [hs3_def]; simp only [copyDigestState, setPC_pc']
      have hcp1 := execute_copyDigest image (climbBase + 10) .x25 .x21 0 0 sibPtr bufAddr s3 allowCoins
        hcp1_sl hs3_pc
        (by rw [hs3_def]; simp only [copyDigestState, getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, reduceCtorEq, not_false_eq_true]; rw [hs2_eq, getReg_setPC', hs1_reg .x25 (by decide), hx25])
        (by rw [hs3_def]; simp only [copyDigestState, getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, reduceCtorEq, not_false_eq_true]; rw [hs2_eq, getReg_setPC', hs1_reg .x21 (by decide), hx21])
        (by decide) (by decide) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = copyDigestState s3 sibPtr bufAddr 0 0 (climbBase + 10) := ⟨_, rfl⟩
      have hcp1' : execute image 8 s3 allowCoins = pure ⟨.unfinished, s4, 8, 0⟩ := by
        rw [hs4_def]; exact hcp1
      have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (climbBase + 18)) := by
        rw [hs4_def]; simp only [copyDigestState, setPC_pc']
      have hf_jal : fetch image s4 = some (.base climbJalInstr) :=
        fetch_of_hasSlice hjal_sl s4 0 (by decide) (by simpa [Nat.add_zero] using hs4_pc)
      have hjal := execute_step_base image s4 allowCoins climbJalInstr hf_jal rfl rfl
      obtain ⟨sPre, hsPre_def⟩ : ∃ sPre, sPre = execInstrBr s4 climbJalInstr := ⟨_, rfl⟩
      have hsPre_eq : sPre = s4.setPC (BitVec.ofNat 64 (0x1000 + 4 * (climbBase + 27))) := by
        rw [hsPre_def]; simp only [climbJalInstr, execInstrBr, hs4_pc, setReg_x0', se21_clJal]
        rw [← BitVec.ofNat_add, show 0x1000 + 4 * (climbBase + 18) + 4 * 9 = 0x1000 + 4 * (climbBase + 27) by omega]
      have hsPre_buf : readBuffer sPre bufAddr 64 = cur ++ sib := by
        rw [readBuffer_64_eq_readDigest sPre bufAddr hbufA]
        have hhi : readDigest sPre (bufAddr + 32) = cur := by
          rw [readDigest_congr sPre s3 _ (fun k hk => by
            rw [hsPre_eq, getMem_setPC', hs4_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
            exact setDigestWords_getMem_outside _ _ _ _ (fun l hl => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega)))]
          rw [hs3_def]; simp only [copyDigestState, Nat.add_zero]
          rw [readDigest_congr _ (setDigestWords s2 (bufAddr + 32) (readDigest s2 bufAddr)) _
                (fun k _ => by simp only [getMem_setPC', getMem_setReg']),
              readDigest_setDigestWords_eq _ _ _ (by omega)]
          exact readDigest_congr s2 s _ (fun k _ => by rw [hs2_eq, getMem_setPC']; simp only [MachineState.getMem, hs1_mem])
        have hlo : readDigest sPre bufAddr = sib := by
          rw [readDigest_congr sPre s4 _ (fun k _ => by rw [hsPre_eq, getMem_setPC'])]
          rw [hs4_def]; simp only [copyDigestState, Nat.add_zero]
          rw [readDigest_congr _ (setDigestWords s3 bufAddr (readDigest s3 sibPtr)) _
                (fun k _ => by simp only [getMem_setPC', getMem_setReg']),
              readDigest_setDigestWords_eq _ _ _ (by omega)]
          apply readDigest_congr; intro k hk
          rw [hs3_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg']
          rw [setDigestWords_getMem_outside _ _ _ _ (fun l hl => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega)),
              hs2_eq, getMem_setPC']; simp only [MachineState.getMem, hs1_mem]
        rw [hlo, hhi]
      refine ⟨sPre, by rw [hsPre_eq, setPC_pc'], by simp only [h0, ↓reduceIte, hsPre_buf], ?_, ?_, ?_⟩
      · intro reg h6 h7
        rw [hsPre_eq, getReg_setPC', hs4_def]
        simp only [copyDigestState, getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, h6, not_false_eq_true]
        rw [hs3_def]; simp only [copyDigestState, getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, h6, not_false_eq_true]
        rw [hs2_eq, getReg_setPC', hs1_reg reg h7]
      · intro w hnot
        rw [hsPre_eq, getMem_setPC', hs4_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
        rw [setDigestWords_getMem_outside _ _ _ w (fun k hk heq => by
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega),
            hs3_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg']
        rw [setDigestWords_getMem_outside _ _ _ w (fun k hk heq => by
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega),
            hs2_eq, getMem_setPC']; simp only [MachineState.getMem, hs1_mem]
      · simp only [h0, ↓reduceIte]
        rw [show (19 : Nat) = 1 + (1 + (8 + (8 + 1))) by omega, execute_compose_pure handi, ← hs1_def]
        simp only [instructionCycles, climbAndiInstr]
        rw [execute_compose_pure hbeq, ← hs2_def]
        simp only [instructionCycles, climbBeqInstr]
        rw [execute_compose_pure hcp0', execute_compose_pure hcp1', hjal, ← hsPre_def]
        simp only [pure_bind, Execution.charge, instructionCycles, climbJalInstr]
  rcases hpre with ⟨sPre, hsPre_pc, hsPre_buf, hsPre_reg, hsPre_mem, hpre_ex⟩
  -- Compress (6 steps, 1 call)
  have hcomp := execute_compressScratch image (climbBase + 27) bufAddr sPre allowCoins
    hcomp_sl hsPre_pc
    (by rw [hsPre_reg .x21 (by decide) (by decide), hx21])
    hbufA hbufB
  have hbuf_eq : readDigest sPre (bufAddr + 32) ++ readDigest sPre bufAddr =
      (if idx % 2 = 0 then sib ++ cur else cur ++ sib) := by
    rw [← readBuffer_64_eq_readDigest sPre bufAddr hbufA, hsPre_buf]
  rw [hbuf_eq] at hcomp
  -- Tail (3 + 1 = 4 steps) on `compressScratchNext sPre (climbBase + 27) bufAddr d`
  set sPost : Digest → MachineState := fun d => compressScratchNext sPre (climbBase + 27) bufAddr d
  set sTail1 : Digest → MachineState := fun d => climbTailPreInstrs.foldl execInstrBr (sPost d)
  set stepFin : Digest → MachineState := fun d => execInstrBr (sTail1 d) climbBneInstr
  have htail_prop : ∀ d : Digest,
      execute image 4 (sPost d) allowCoins = pure ⟨.unfinished, stepFin d, 4, 0⟩ ∧
      (stepFin d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if depth = 1 then climbBase + 37 else climbBase)) ∧
      (stepFin d).getReg .x20 = BitVec.ofNat 64 (idx / 2) ∧
      (stepFin d).getReg .x25 = BitVec.ofNat 64 (sibPtr + 32) ∧
      (stepFin d).getReg .x29 = BitVec.ofNat 64 (depth - 1) ∧
      readDigest (stepFin d) bufAddr = d ∧
      (∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
        reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x20 → reg ≠ .x25 → reg ≠ .x29 →
        (stepFin d).getReg reg = s.getReg reg) ∧
      (∀ w : Word, (w.toNat < bufAddr ∨ bufAddr + 64 ≤ w.toNat) → (stepFin d).getMem w = s.getMem w) := by
    intro d
    have hsp_pc : (sPost d).pc = BitVec.ofNat 64 (0x1000 + 4 * (climbBase + 33)) := by
      simp only [sPost, compressScratchNext, setPC_pc']
    have hsp_reg : ∀ reg : Reg, reg ≠ .x5 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        (sPost d).getReg reg = sPre.getReg reg := by
      intro reg h5 h10 h11 h12 h13
      simp only [sPost, compressScratchNext, getReg_setPC', setDigestWords_getReg, getReg_setReg_ne',
        ne_eq, h5, h10, h11, h12, h13, not_false_eq_true]
    have h3 := execute_linear_block image (climbBase + 33) climbTailPreInstrs (sPost d) allowCoins
      htail_sl hsp_pc climbTailPre_lin (fun k hk => by
        have hk3 : k < 3 := by simpa [climbTailPreInstrs] using hk
        interval_cases k <;> rfl)
    change execute image 3 (sPost d) allowCoins = pure ⟨.unfinished, sTail1 d, 3, 0⟩ at h3
    have hst1_pc : (sTail1 d).pc = BitVec.ofNat 64 (0x1000 + 4 * (climbBase + 36)) := by
      simp only [sTail1, climbTailPreInstrs, List.foldl, execInstrBr, setPC_pc', hsp_pc, pc_add_four]
    have hst1_x25 : (sTail1 d).getReg .x25 = BitVec.ofNat 64 (sibPtr + 32) := by
      simp only [sTail1, climbTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hsp_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide),
        hsPre_reg .x25 (by decide) (by decide), hx25, signExtend12_ofNat_lt 0x20 (by omega)]
      rw [← BitVec.ofNat_add]
    have hst1_x20 : (sTail1 d).getReg .x20 = BitVec.ofNat 64 (idx / 2) := by
      simp only [sTail1, climbTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hsp_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide),
        hsPre_reg .x20 (by decide) (by decide), hx20, show (1#6 : BitVec 6).toNat = 1 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hidxLt, Nat.mod_eq_of_lt (by omega : idx / 2 < 2 ^ 64),
          Nat.shiftRight_eq_div_pow]
    have hst1_x29 : (sTail1 d).getReg .x29 = BitVec.ofNat 64 (depth - 1) := by
      simp only [sTail1, climbTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hsp_reg .x29 (by decide) (by decide) (by decide) (by decide) (by decide),
        hsPre_reg .x29 (by decide) (by decide), hx29, se12_neg1]
      rw [← sub_eq_add_neg, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
          bv_ofNat_sub depth 1 hdepth hdepthLt]
    have hst1_mem : (sTail1 d).mem = (sPost d).mem := by
      simp only [sTail1, climbTailPreInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
    have hf_bne : fetch image (sTail1 d) = some (.base climbBneInstr) :=
      fetch_of_hasSlice hbne_sl (sTail1 d) 0 (by decide) (by simpa [Nat.add_zero] using hst1_pc)
    have hbne := execute_step_base image (sTail1 d) allowCoins climbBneInstr hf_bne rfl rfl
    have hsf_eq : stepFin d = (sTail1 d).setPC
        (BitVec.ofNat 64 (0x1000 + 4 * (if depth = 1 then climbBase + 37 else climbBase))) := by
      simp only [stepFin, climbBneInstr, execInstrBr, hst1_x29, getReg_x0', hst1_pc, se13_clBne]
      by_cases h1 : depth = 1
      · subst h1; simp only [Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pc_add_four]
      · have hne : BitVec.ofNat 64 (depth - 1) ≠ 0#64 :=
          bv_ofNat_ne_of_ne (by omega) (by decide) (by omega)
        simp only [h1, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]
        rw [pc_sub_4k (climbBase + 36) 36 (by omega)]
        simp [show climbBase + 36 - 36 = climbBase by omega]
    have hsf_mem : ∀ w, (stepFin d).getMem w = (setDigestWords sPre bufAddr d).getMem w := by
      intro w
      rw [hsf_eq, getMem_setPC', show (sTail1 d).getMem w = (sPost d).getMem w by
            simp [MachineState.getMem, hst1_mem]]
      simp only [sPost, compressScratchNext, getMem_setPC', getMem_setReg']
    refine ⟨?_, by rw [hsf_eq, setPC_pc'], by rw [hsf_eq, getReg_setPC', hst1_x20],
      by rw [hsf_eq, getReg_setPC', hst1_x25], by rw [hsf_eq, getReg_setPC', hst1_x29], ?_, ?_, ?_⟩
    · rw [show (4 : Nat) = 3 + 1 from rfl, execute_compose_pure h3, hbne]
      simp only [pure_bind, Execution.charge, instructionCycles, climbBneInstr]; rfl
    · rw [readDigest_congr (stepFin d) (setDigestWords sPre bufAddr d) _ (fun k _ => hsf_mem _),
          readDigest_setDigestWords_eq _ _ _ (by omega)]
    · intro reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29
      rw [hsf_eq, getReg_setPC']
      have htreg : (sTail1 d).getReg reg = (sPost d).getReg reg := by
        simp only [sTail1, climbTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
          ne_eq, h20, h25, h29, not_false_eq_true]
      rw [htreg, hsp_reg reg h5 h10 h11 h12 h13, hsPre_reg reg h6 h7]
    · intro w hnot
      rw [hsf_mem w, setDigestWords_getMem_outside _ _ _ w (fun k hk heq => by
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega)]
      exact hsPre_mem w hnot
  refine ⟨stepFin, fun d => (htail_prop d).2, ?_⟩
  have hstep_split : climbLevelSteps idx = ((if idx % 2 = 0 then 10 else 19) + 6) + 4 := by
    unfold climbLevelSteps; split <;> omega
  have h16 : execute image ((if idx % 2 = 0 then 10 else 19) + 6) s allowCoins =
      (do
        let d ← World.query (.inr (.inl (if idx % 2 = 0 then sib ++ cur else cur ++ sib)))
        pure ⟨.unfinished, sPost d, (if idx % 2 = 0 then 15 else 24) + COMPRESSION_CYCLES, 1⟩) := by
    rw [execute_compose_pure hpre_ex, hcomp]
    simp only [bind_assoc, pure_bind]
    congr 1; funext d
    simp only [Execution.charge, sPost, Nat.add_zero]
    congr 1; by_cases h0 : idx % 2 = 0 <;> simp [h0] <;> omega
  have h16u : ∀ res ∈ support (execute image ((if idx % 2 = 0 then 10 else 19) + 6) s allowCoins),
      res.exit = .unfinished := by
    rw [h16]; intro res hres; simp at hres; rcases hres with ⟨_, _, rfl⟩; rfl
  rw [hstep_split, execute_compose_bind h16u, h16]
  simp only [bind_assoc, pure_bind]
  congr 1; funext d
  rw [(htail_prop d).1]
  simp only [pure_bind, Execution.charge, Nat.add_zero]
  congr 1; unfold climbLevelCycles; by_cases h0 : idx % 2 = 0 <;> simp [h0] <;> omega

/-- Full RV64IM refinement of `climbFromProofSub` (`climbBase + 0..37`, `depth` oracle calls, `depth > 0`). -/
theorem execute_climbFromProofSub (image : Image) (climbBase bufAddr sibBase idx depth retIdx : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hcl : HasClimbProof image climbBase)
    (hdepth : 0 < depth) (hdepthLt : depth < 2 ^ 64)
    (hidxLt : idx < 2 ^ 64)
    (hbufA : bufAddr % 8 = 0) (hbufB : bufAddr + 64 ≤ MEMORY_BYTES)
    (hsibA : sibBase % 8 = 0) (hsibB : sibBase + 32 * depth ≤ MEMORY_BYTES)
    (hdisj : sibBase + 32 * depth ≤ bufAddr ∨ bufAddr + 64 ≤ sibBase)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * climbBase))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 idx)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 bufAddr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 sibBase)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 depth) :
    let cur := readDigest s bufAddr
    let sibs := (List.range depth).map (fun d => readDigest s (sibBase + 32 * d))
    ∃ finOf : Digest × List Digest → MachineState,
      (∀ res : Digest × List Digest,
        (finOf res).pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx) ∧
        readDigest (finOf res) bufAddr = res.1 ∧
        (finOf res).getReg .x25 = BitVec.ofNat 64 (sibBase + 32 * depth) ∧
        (∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
          reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x20 → reg ≠ .x25 → reg ≠ .x29 →
          (finOf res).getReg reg = s.getReg reg) ∧
        (∀ w : Word, (w.toNat < bufAddr ∨ bufAddr + 64 ≤ w.toNat) →
          (finOf res).getMem w = s.getMem w)) ∧
      execute image (climbSteps idx depth) s allowCoins =
        (do
          let res ← climbTraceOracle cur idx sibs
          pure ⟨.unfinished, finOf res, climbCycles idx depth, depth⟩) := by
  dsimp only
  have hloop : ∀ (d sibPtr idx' : Nat) (s0 : MachineState),
      0 < d → d < 2 ^ 64 → idx' < 2 ^ 64 →
      sibPtr % 8 = 0 → sibPtr + 32 * d ≤ MEMORY_BYTES →
      (sibPtr + 32 * d ≤ bufAddr ∨ bufAddr + 64 ≤ sibPtr) →
      s0.pc = BitVec.ofNat 64 (0x1000 + 4 * climbBase) →
      s0.getReg .x20 = BitVec.ofNat 64 idx' →
      s0.getReg .x21 = BitVec.ofNat 64 bufAddr →
      s0.getReg .x25 = BitVec.ofNat 64 sibPtr →
      s0.getReg .x29 = BitVec.ofNat 64 d →
      ∃ endOf : Digest × List Digest → MachineState,
        (∀ res : Digest × List Digest,
          (endOf res).pc = BitVec.ofNat 64 (0x1000 + 4 * (climbBase + 37)) ∧
          readDigest (endOf res) bufAddr = res.1 ∧
          (endOf res).getReg .x25 = BitVec.ofNat 64 (sibPtr + 32 * d) ∧
          (∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
            reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x20 → reg ≠ .x25 → reg ≠ .x29 →
            (endOf res).getReg reg = s0.getReg reg) ∧
          (∀ w : Word, (w.toNat < bufAddr ∨ bufAddr + 64 ≤ w.toNat) →
            (endOf res).getMem w = s0.getMem w)) ∧
        execute image (climbSteps idx' d - 1) s0 allowCoins =
          (do
            let res ← climbTraceOracle (readDigest s0 bufAddr) idx'
              ((List.range d).map (fun k => readDigest s0 (sibPtr + 32 * k)))
            pure ⟨.unfinished, endOf res, climbCycles idx' d - 1, d⟩) := by
    intro d
    induction d with
    | zero => intro _ _ _ hd; omega
    | succ d' ih =>
      intro sibPtr idx' s0 _ hdLt hiLt hsA' hsB' hdj' hpc' hx20' hx21' hx25' hx29'
      rcases execute_climb_step image climbBase bufAddr sibPtr idx' (d' + 1) s0 allowCoins
        hcl (by omega) hdLt hiLt hbufA hbufB hsA' (by omega) (by omega)
        hpc' hx20' hx21' hx25' hx29' with ⟨stepFin, hsf, hstep_ex⟩
      cases d' with
      | zero =>
        refine ⟨fun res => stepFin res.1, fun res => ?_, ?_⟩
        · have h := hsf res.1
          simp only [↓reduceIte] at h
          exact ⟨h.1, h.2.2.2.2.1, by simpa using h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        · simp only [climbSteps, climbCycles, List.range_succ, List.range_zero, List.nil_append,
            List.map_cons, List.map_nil, Nat.mul_zero, Nat.add_zero, climbTraceOracle, bind_pure,
            pure_bind, Nat.add_sub_cancel]
          exact hstep_ex
      | succ d'' =>
        have hnot1 : d'' + 1 + 1 ≠ 1 := by omega
        have hsub : ∀ x : Digest, ∃ endOf : Digest × List Digest → MachineState,
            (∀ res : Digest × List Digest,
              (endOf res).pc = BitVec.ofNat 64 (0x1000 + 4 * (climbBase + 37)) ∧
              readDigest (endOf res) bufAddr = res.1 ∧
              (endOf res).getReg .x25 = BitVec.ofNat 64 (sibPtr + 32 + 32 * (d'' + 1)) ∧
              (∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
                reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x20 → reg ≠ .x25 → reg ≠ .x29 →
                (endOf res).getReg reg = (stepFin x).getReg reg) ∧
              (∀ w : Word, (w.toNat < bufAddr ∨ bufAddr + 64 ≤ w.toNat) →
                (endOf res).getMem w = (stepFin x).getMem w)) ∧
            execute image (climbSteps (idx' / 2) (d'' + 1) - 1) (stepFin x) allowCoins =
              (do
                let res ← climbTraceOracle x (idx' / 2)
                  ((List.range (d'' + 1)).map (fun k => readDigest s0 (sibPtr + 32 * (k + 1))))
                pure ⟨.unfinished, endOf res, climbCycles (idx' / 2) (d'' + 1) - 1, d'' + 1⟩) := by
          intro x
          have h := hsf x
          simp only [hnot1, ↓reduceIte] at h
          rcases ih (sibPtr + 32) (idx' / 2) (stepFin x) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) h.1 h.2.1
            (by rw [h.2.2.2.2.2.1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide), hx21'])
            h.2.2.1 h.2.2.2.1 with ⟨endOf, hend, hex⟩
          have hsib_eq : ((List.range (d'' + 1)).map (fun k => readDigest (stepFin x) (sibPtr + 32 + 32 * k))) =
              ((List.range (d'' + 1)).map (fun k => readDigest s0 (sibPtr + 32 * (k + 1)))) := by
            apply List.map_congr_left
            intro k hk
            have hklt : k < d'' + 1 := List.mem_range.mp hk
            rw [show sibPtr + 32 + 32 * k = sibPtr + 32 * (k + 1) by ring]
            exact readDigest_congr (stepFin x) s0 _ (fun l hl => h.2.2.2.2.2.2 _ (by
              have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
          rw [h.2.2.2.2.1, hsib_eq] at hex
          exact ⟨endOf, hend, hex⟩
        choose endOf hend hex using hsub
        let combEnd : Digest × List Digest → MachineState := fun res =>
          match res.2 with
          | x :: ds => endOf x (res.1, ds)
          | [] => endOf 0 (res.1, [])
        refine ⟨combEnd, ?_, ?_⟩
        · intro ⟨root, ds⟩
          dsimp only [combEnd]
          cases ds with
          | nil =>
            have he := hend 0 (root, [])
            have hs := hsf 0
            refine ⟨he.1, he.2.1, by simpa [show sibPtr + 32 + 32 * (d'' + 1) = sibPtr + 32 * (d'' + 1 + 1) by ring] using he.2.2.1,
              fun reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29 =>
                (he.2.2.2.1 reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29).trans
                  (hs.2.2.2.2.2.1 reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29),
              fun w hnot => (he.2.2.2.2 w hnot).trans (hs.2.2.2.2.2.2 w hnot)⟩
          | cons x ds' =>
            have he := hend x (root, ds')
            have hs := hsf x
            refine ⟨he.1, he.2.1, by simpa [show sibPtr + 32 + 32 * (d'' + 1) = sibPtr + 32 * (d'' + 1 + 1) by ring] using he.2.2.1,
              fun reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29 =>
                (he.2.2.2.1 reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29).trans
                  (hs.2.2.2.2.2.1 reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29),
              fun w hnot => (he.2.2.2.2 w hnot).trans (hs.2.2.2.2.2.2 w hnot)⟩
        · have hge1 : 1 ≤ climbSteps (idx' / 2) (d'' + 1) := by
            simp only [climbSteps, climbLevelSteps]; split <;> omega
          have hge1c : 1 ≤ climbCycles (idx' / 2) (d'' + 1) := by
            simp only [climbCycles, climbLevelCycles]; split <;> omega
          have hsp : climbSteps idx' (d'' + 1 + 1) - 1 =
              climbLevelSteps idx' + (climbSteps (idx' / 2) (d'' + 1) - 1) := by
            change climbLevelSteps idx' + climbSteps (idx' / 2) (d'' + 1) - 1 = _
            omega
          have h1u : ∀ res ∈ support (execute image (climbLevelSteps idx') s0 allowCoins), res.exit = .unfinished := by
            rw [hstep_ex]; intro res hres; simp at hres; rcases hres with ⟨_, _, rfl⟩; rfl
          have hrange : (List.range (d'' + 1 + 1)).map (fun k => readDigest s0 (sibPtr + 32 * k)) =
              readDigest s0 sibPtr :: (List.range (d'' + 1)).map (fun k => readDigest s0 (sibPtr + 32 * (k + 1))) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [Nat.mul_zero, Nat.add_zero, Function.comp_def]
          rw [hrange, hsp, execute_compose_bind h1u, hstep_ex]
          simp only [climbTraceOracle, bind_assoc, pure_bind]
          congr 1; funext x
          rw [hex x]
          simp only [bind_assoc, pure_bind, Execution.charge]
          congr 1; funext res
          simp only [combEnd]
          congr 1; congr 1
          · change climbLevelCycles idx' + (climbCycles (idx' / 2) (d'' + 1) - 1) =
              climbLevelCycles idx' + climbCycles (idx' / 2) (d'' + 1) - 1
            omega
          · omega
  rcases hloop depth sibBase idx s hdepth hdepthLt hidxLt hsibA hsibB hdisj
    hpc hx20 hx21 hx25 hx29 with ⟨endOf, hend, hloop_ex⟩
  have hret_sl : HasSlice image (climbBase + 37) [bfpRetInstr] :=
    hasSlice_climb hcl 37 _ (by decide) (by decide)
  set finOf : Digest × List Digest → MachineState :=
    fun res => (endOf res).setPC (BitVec.ofNat 64 (0x1000 + 4 * retIdx))
  have hret_step : ∀ res : Digest × List Digest,
      execute image 1 (endOf res) allowCoins = pure ⟨.unfinished, finOf res, 1, 0⟩ := by
    intro res
    have he := hend res
    have hf : fetch image (endOf res) = some (.base bfpRetInstr) :=
      fetch_of_hasSlice hret_sl (endOf res) 0 (by decide) (by simpa [Nat.add_zero] using he.1)
    have h1 := execute_step_base image (endOf res) allowCoins bfpRetInstr hf rfl rfl
    have hx1_end : (endOf res).getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
      rw [he.2.2.2.1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), hx1]
    have hst : execInstrBr (endOf res) bfpRetInstr = finOf res := by
      simp only [bfpRetInstr, execInstrBr, hx1_end, signExtend12_ofNat_lt 0 (by omega),
        BitVec.add_zero, setReg_x0', finOf]
      rw [jalr_mask_aligned (0x1000 + 4 * retIdx) (by omega) hret]
    rw [hst] at h1
    simpa [instructionCycles, bfpRetInstr] using h1
  refine ⟨finOf, fun res => ?_, ?_⟩
  · have he := hend res
    refine ⟨by simp [finOf, setPC_pc'],
      by rw [readDigest_congr (finOf res) (endOf res) _ (fun k _ => by simp [finOf, getMem_setPC']), he.2.1],
      by simp [finOf, getReg_setPC', he.2.2.1],
      fun reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29 => by
        simp only [finOf, getReg_setPC']
        exact he.2.2.2.1 reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29,
      fun w hnot => by simp only [finOf, getMem_setPC']; exact he.2.2.2.2 w hnot⟩
  · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0)
    have hge1 : 1 ≤ climbSteps idx depth := by
      rw [hd']; simp only [climbSteps, climbLevelSteps]; split <;> omega
    have hge1c : 1 ≤ climbCycles idx depth := by
      rw [hd']; simp only [climbCycles, climbLevelCycles]; split <;> omega
    have hlu : ∀ r ∈ support (execute image (climbSteps idx depth - 1) s allowCoins), r.exit = .unfinished := by
      rw [hloop_ex]; intro r hr; simp at hr; rcases hr with ⟨_, _, _, hr⟩; rw [← hr]
    rw [show climbSteps idx depth = (climbSteps idx depth - 1) + 1 by omega,
        execute_compose_bind hlu, hloop_ex]
    simp only [bind_assoc, pure_bind]
    congr 1; funext res
    rw [hret_step res]
    simp only [pure_bind, Execution.charge, Nat.add_zero]
    congr 1; congr 1; omega

end CommitGolfCandidate.VcrSubFull

