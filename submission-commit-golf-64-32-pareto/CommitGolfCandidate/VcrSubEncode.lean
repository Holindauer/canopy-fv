import CommitGolfCandidate.VcrSubGfMul
import CommitGolfCandidate.CanopyBaseFoldRS

/-! # Verified RV64IM `bfEncode0` Subroutine & Inline Macros (`fsAbsorb`, `cmpDigestOrReject`)

Proves exact RV64IM execution refinement for:
1. `fsAbsorb` (inline 29-instruction macro, 1 compression oracle call): absorbs a 32-byte digest
   into `offTR(x3)` via `x21 = scratchCompress`.
2. `cmpDigestOrReject` (inline 12-instruction macro, 0 oracle calls): compares two 32-byte digests
   word-by-word, falling through if equal or branching to `reject` on the first mismatch.
3. `bfEncode0Sub` (`libBase + 87..209`, 123 instructions, `832,694` cycles, 0 oracle calls):
   encodes `y[0..15]` at `scratchY0` into `c0[0..63] = bfEncode 0 y` at `scratchC0` using
   `execute_gfMulSub` and the read-only BaseFold twiddle table (`HasTwiddles`). -/

namespace CommitGolfCandidate.VcrSubEncode

open CommitGolf CommitGolf.Riscv OracleComp OracleSpec RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubGfMul

/-! ## Local BitVec / Memory Helpers -/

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

private theorem copyDigestState_getReg (s : MachineState) (srcBase dstBase srcOff dstOff baseIdx : Nat)
    (r : Reg) (hr : r ≠ .x6) :
    (copyDigestState s srcBase dstBase srcOff dstOff baseIdx).getReg r = s.getReg r := by
  simp only [copyDigestState, getReg_setPC', getReg_setReg_ne', setDigestWords_getReg,
    ne_eq, hr, not_false_eq_true]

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
    have hlt : v < 2 ^ (64 * 2) := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.div_eq_of_lt hlt]
  · apply BitVec.eq_of_toNat_eq
    simp only [digestWord, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv256, Nat.shiftRight_eq_div_pow]
    have hlt : v < 2 ^ (64 * 3) := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.div_eq_of_lt hlt]

private theorem wordsToDigest_ofNat_lt64 (v : Nat) (hv : v < 2 ^ 64) :
    wordsToDigest (BitVec.ofNat 64 v) 0#64 0#64 0#64 = BitVec.ofNat 256 v := by
  have h := digestWord_ofNat_lt64 v hv
  have hw := wordsToDigest_digestWord (BitVec.ofNat 256 v)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2] at hw
  exact hw

/-! ## Section 1: Inline Macro `fsAbsorb` (30 steps, `29 + COMPRESSION_CYCLES` cycles, 1 call) -/

/-- Decoded instructions for `fsAbsorb srcReg srcOff` (`8 + 8 + 6 + 8 = 30` instructions). -/
def fsAbsorbInstrs (srcReg : Reg) (srcOff : Nat) : List Instr :=
  copyDigestInstrs .x3 .x21 offTR 0 ++
  copyDigestInstrs srcReg .x21 srcOff 32 ++
  compressScratchInstrs ++
  copyDigestInstrs .x21 .x3 0 offTR

theorem fsAbsorbInstrs_len (srcReg : Reg) (srcOff : Nat) :
    (fsAbsorbInstrs srcReg srcOff).length = 30 := by
  simp [fsAbsorbInstrs, copyDigestInstrs, compressScratchInstrs]

/-- Postcondition after `fsAbsorb`. -/
structure FsAbsorbPost (init : MachineState) (baseIdx : Nat) (d : Digest)
    (fin : MachineState) : Prop where
  pc_eq : fin.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 30))
  tr_eq : readDigest fin (scratchState + offTR) = d
  reg_pres : ∀ r : Reg,
    r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
    fin.getReg r = init.getReg r
  mem_pres : ∀ w : Word,
    (∀ j < 8, w ≠ BitVec.ofNat 64 (scratchCompress + 8 * j)) →
    (∀ j < 4, w ≠ BitVec.ofNat 64 (scratchState + offTR + 8 * j)) →
    fin.getMem w = init.getMem w

/-- Execute `fsAbsorb srcReg srcOff` (`30` steps, `29 + COMPRESSION_CYCLES` cycles, `1` call):
absorbs the 32-byte digest at `srcBase + srcOff` into `scratchState + offTR`. -/
theorem execute_fsAbsorb (image : Image) (baseIdx : Nat)
    (srcReg : Reg) (srcOff srcBase : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx (fsAbsorbInstrs srcReg srcOff))
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx3 : state.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hsrc : state.getReg srcReg = BitVec.ofNat 64 srcBase)
    (hsrcNe6 : srcReg ≠ .x6)
    (hsrcOffLt : srcOff + 24 < 2048) (hsrcOffA : srcOff % 8 = 0)
    (hsrcA : (srcBase + srcOff) % 8 = 0) (hsrcB : srcBase + srcOff + 32 ≤ MEMORY_BYTES)
    (hsrcDisj : scratchCompress + 64 ≤ srcBase + srcOff ∨ srcBase + srcOff + 32 ≤ scratchCompress) :
    ∃ fin : Digest → MachineState,
      (∀ d, FsAbsorbPost state baseIdx d (fin d)) ∧
      execute image 30 state allowCoins =
        (do
          let d ← World.query (.inr (.inl
            (readDigest state (srcBase + srcOff) ++ readDigest state (scratchState + offTR))))
          pure ⟨.unfinished, fin d, 29 + COMPRESSION_CYCLES, 1⟩) := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hcp0_sl : HasSlice image baseIdx (copyDigestInstrs .x3 .x21 offTR 0) := by
    have h := hasSlice_subslice hslice 0 8 (by rw [fsAbsorbInstrs_len]; decide)
    simpa [fsAbsorbInstrs, copyDigestInstrs, compressScratchInstrs] using h
  have hcp1_sl : HasSlice image (baseIdx + 8) (copyDigestInstrs srcReg .x21 srcOff 32) := by
    have h := hasSlice_subslice hslice 8 8 (by rw [fsAbsorbInstrs_len]; decide)
    simpa [fsAbsorbInstrs, copyDigestInstrs, compressScratchInstrs] using h
  have hcs_sl : HasSlice image (baseIdx + 16) compressScratchInstrs := by
    have h := hasSlice_subslice hslice 16 6 (by rw [fsAbsorbInstrs_len]; decide)
    simpa [fsAbsorbInstrs, copyDigestInstrs, compressScratchInstrs] using h
  have hcp2_sl : HasSlice image (baseIdx + 22) (copyDigestInstrs .x21 .x3 0 offTR) := by
    have h := hasSlice_subslice hslice 22 8 (by rw [fsAbsorbInstrs_len])
    simpa [fsAbsorbInstrs, copyDigestInstrs, compressScratchInstrs] using h
  -- Step 1: copyDigest x3 x21 offTR 0
  have hcp0 := execute_copyDigest image baseIdx .x3 .x21 offTR 0 scratchState scratchCompress
    state allowCoins hcp0_sl hpc hx3 hx21 (by decide) (by decide)
    (by unfold offTR; omega) (by omega)
    (by unfold scratchState offTR; omega) (by unfold scratchCompress; omega)
    (by unfold offTR; omega) (by omega)
    (by unfold scratchState offTR MEMORY_BYTES; omega)
    (by unfold scratchCompress MEMORY_BYTES; omega)
    (by unfold scratchState offTR scratchCompress; omega)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = copyDigestState state scratchState scratchCompress offTR 0 baseIdx := ⟨_, rfl⟩
  have hcp0' : execute image 8 state allowCoins = pure ⟨.unfinished, s1, 8, 0⟩ := by
    rw [hs1_def]; exact hcp0
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8)) := by
    rw [hs1_def]; simp only [copyDigestState, setPC_pc']
  -- Step 2: copyDigest srcReg x21 srcOff 32
  have hcp1 := execute_copyDigest image (baseIdx + 8) srcReg .x21 srcOff 32 srcBase scratchCompress
    s1 allowCoins hcp1_sl hs1_pc
    (by rw [hs1_def, copyDigestState_getReg _ _ _ _ _ _ srcReg hsrcNe6, hsrc])
    (by rw [hs1_def, copyDigestState_getReg _ _ _ _ _ _ .x21 (by decide), hx21])
    hsrcNe6 (by decide) hsrcOffLt (by omega) hsrcA (by unfold scratchCompress; omega)
    hsrcOffA (by omega) hsrcB (by unfold scratchCompress MEMORY_BYTES; omega) (by omega)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = copyDigestState s1 srcBase scratchCompress srcOff 32 (baseIdx + 8) := ⟨_, rfl⟩
  have hcp1' : execute image 8 s1 allowCoins = pure ⟨.unfinished, s2, 8, 0⟩ := by
    rw [hs2_def]; exact hcp1
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 16)) := by
    rw [hs2_def]; simp only [copyDigestState, setPC_pc']
  have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs2_def, copyDigestState_getReg _ _ _ _ _ _ .x21 (by decide),
        hs1_def, copyDigestState_getReg _ _ _ _ _ _ .x21 (by decide), hx21]
  have hs2_lo : readDigest s2 scratchCompress = readDigest state (scratchState + offTR) := by
    have h1 : readDigest s2 scratchCompress = readDigest s1 scratchCompress := by
      apply readDigest_congr; intro j hj
      rw [hs2_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg']
      exact setDigestWords_getMem_outside s1 (scratchCompress + 32) _ _
        (fun k hk => bv_ofNat_ne_of_ne (by unfold scratchCompress; omega) (by unfold scratchCompress; omega) (by omega))
    rw [h1]
    have h2 : readDigest s1 scratchCompress =
        readDigest (setDigestWords state scratchCompress (readDigest state (scratchState + offTR))) scratchCompress :=
      readDigest_congr _ _ _ (fun j _ => by
        rw [hs1_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero])
    rw [h2]
    exact readDigest_setDigestWords_eq state scratchCompress _ (by unfold scratchCompress; omega)
  have hs2_hi : readDigest s2 (scratchCompress + 32) = readDigest state (srcBase + srcOff) := by
    have h1 : readDigest s2 (scratchCompress + 32) =
        readDigest (setDigestWords s1 (scratchCompress + 32) (readDigest s1 (srcBase + srcOff))) (scratchCompress + 32) :=
      readDigest_congr _ _ _ (fun j _ => by
        rw [hs2_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg'])
    rw [h1, readDigest_setDigestWords_eq s1 (scratchCompress + 32) _ (by unfold scratchCompress; omega)]
    apply readDigest_congr; intro j hj
    rw [hs1_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
    exact setDigestWords_getMem_outside state scratchCompress _ _
      (fun k hk => bv_ofNat_ne_of_ne (by omega) (by unfold scratchCompress; omega) (by omega))
  -- Step 3: compressScratch
  have hcs := execute_compressScratch image (baseIdx + 16) scratchCompress s2 allowCoins hcs_sl
    hs2_pc hs2_x21 (by unfold scratchCompress; omega) (by unfold scratchCompress MEMORY_BYTES; omega)
  rw [hs2_lo, hs2_hi] at hcs
  -- Step 4: copyDigest x21 x3 0 offTR
  let fin (d : Digest) : MachineState :=
    copyDigestState (compressScratchNext s2 (baseIdx + 16) scratchCompress d)
      scratchCompress scratchState 0 offTR (baseIdx + 22)
  have hcp2 : ∀ d : Digest,
      execute image 8 (compressScratchNext s2 (baseIdx + 16) scratchCompress d) allowCoins =
        pure ⟨.unfinished, fin d, 8, 0⟩ := by
    intro d
    have hpc3 : (compressScratchNext s2 (baseIdx + 16) scratchCompress d).pc =
        BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 22)) := by
      simp [compressScratchNext, setPC_pc']
    have hx21_3 : (compressScratchNext s2 (baseIdx + 16) scratchCompress d).getReg .x21 =
        BitVec.ofNat 64 scratchCompress := by
      simp only [compressScratchNext, getReg_setPC', setDigestWords_getReg, getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hs2_x21]
    have hx3_3 : (compressScratchNext s2 (baseIdx + 16) scratchCompress d).getReg .x3 =
        BitVec.ofNat 64 scratchState := by
      simp only [compressScratchNext, getReg_setPC', setDigestWords_getReg, getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hs2_def, copyDigestState_getReg _ _ _ _ _ _ .x3 (by decide),
          hs1_def, copyDigestState_getReg _ _ _ _ _ _ .x3 (by decide), hx3]
    exact execute_copyDigest image (baseIdx + 22) .x21 .x3 0 offTR scratchCompress scratchState
      _ allowCoins hcp2_sl hpc3 hx21_3 hx3_3 (by decide) (by decide)
      (by omega) (by unfold offTR; omega)
      (by unfold scratchCompress; omega) (by unfold scratchState offTR; omega)
      (by omega) (by unfold offTR; omega)
      (by unfold scratchCompress MEMORY_BYTES; omega)
      (by unfold scratchState offTR MEMORY_BYTES; omega)
      (by unfold scratchCompress scratchState offTR; omega)
  refine ⟨fin, fun d => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [fin, copyDigestState, setPC_pc']
    · have h1 : readDigest (fin d) (scratchState + offTR) =
          readDigest (compressScratchNext s2 (baseIdx + 16) scratchCompress d) scratchCompress := by
        have hm : readDigest (fin d) (scratchState + offTR) =
            readDigest (setDigestWords (compressScratchNext s2 (baseIdx + 16) scratchCompress d)
              (scratchState + offTR)
              (readDigest (compressScratchNext s2 (baseIdx + 16) scratchCompress d) scratchCompress))
              (scratchState + offTR) :=
          readDigest_congr _ _ _ (fun j _ => by
            simp only [fin, copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero])
        rw [hm]
        exact readDigest_setDigestWords_eq _ _ _ (by unfold scratchState offTR; omega)
      rw [h1]
      have hm2 : readDigest (compressScratchNext s2 (baseIdx + 16) scratchCompress d) scratchCompress =
          readDigest (setDigestWords s2 scratchCompress d) scratchCompress :=
        readDigest_congr _ _ _ (fun j _ => by
          simp only [compressScratchNext, getMem_setPC', getMem_setReg'])
      rw [hm2]
      exact readDigest_setDigestWords_eq _ _ _ (by unfold scratchCompress; omega)
    · intro r h5 h6 h10 h11 h12 h13
      rw [show (fin d).getReg r = (compressScratchNext s2 (baseIdx + 16) scratchCompress d).getReg r from
            copyDigestState_getReg _ _ _ _ _ _ r h6]
      simp only [compressScratchNext, getReg_setPC', setDigestWords_getReg, getReg_setReg_ne',
        ne_eq, h5, h10, h11, h12, h13, not_false_eq_true]
      rw [hs2_def, copyDigestState_getReg _ _ _ _ _ _ r h6,
          hs1_def, copyDigestState_getReg _ _ _ _ _ _ r h6]
    · intro w hsc htr
      simp only [fin, copyDigestState, getMem_setPC', getMem_setReg']
      rw [setDigestWords_getMem_outside _ (scratchState + offTR) _ w htr]
      simp only [compressScratchNext, getMem_setPC', getMem_setReg']
      rw [setDigestWords_getMem_outside _ scratchCompress _ w (fun j hj => hsc j (by omega))]
      rw [hs2_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg']
      rw [setDigestWords_getMem_outside _ (scratchCompress + 32) _ w
        (fun j hj => by have heq : scratchCompress + 32 + 8 * j = scratchCompress + 8 * (j + 4) := by omega
                        rw [heq]; exact hsc (j + 4) (by omega))]
      rw [hs1_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
      exact setDigestWords_getMem_outside _ scratchCompress _ w (fun j hj => hsc j (by omega))
  · have h22 : execute image 22 state allowCoins =
        (do
          let d ← World.query (.inr (.inl
            (readDigest state (srcBase + srcOff) ++ readDigest state (scratchState + offTR))))
          pure ⟨.unfinished, compressScratchNext s2 (baseIdx + 16) scratchCompress d,
            21 + COMPRESSION_CYCLES, 1⟩) := by
      rw [show (22 : Nat) = 8 + (8 + 6) by omega,
          execute_compose_pure hcp0', execute_compose_pure hcp1', hcs]
      simp only [bind_assoc, pure_bind, Execution.charge, Nat.zero_add]
      rfl
    have h22u : ∀ res ∈ support (execute image 22 state allowCoins), res.exit = .unfinished := by
      rw [h22]; intro res hres; simp at hres; rcases hres with ⟨_, _, rfl⟩; rfl
    rw [show (30 : Nat) = 22 + 8 by omega, execute_compose_bind h22u, h22]
    simp only [bind_assoc, pure_bind]
    congr 1; funext d
    rw [hcp2 d]
    simp only [pure_bind, Execution.charge, Nat.add_zero]
    rfl

/-! ## Section 2: Inline Macro `cmpDigestOrReject` (12 instructions, 0 calls) -/

/-- Decoded instructions for `cmpDigestOrReject a b aOff bOff` targeting `rejectIdx` from `baseIdx`. -/
def cmpDigestWordImm (baseIdx rejectIdx j : Nat) : BitVec 13 :=
  BitVec.ofNat 13 (((4 * ((rejectIdx : Int) - (baseIdx + 3 * j + 2 : Nat))) % (8192 : Nat)).toNat)

def cmpDigestInstrs (a b : Reg) (aOff bOff baseIdx rejectIdx : Nat) : List Instr :=
  [.LD .x6 a (BitVec.ofNat 12 aOff),        .LD .x7 b (BitVec.ofNat 12 bOff),        .BNE .x6 .x7 (cmpDigestWordImm baseIdx rejectIdx 0),
   .LD .x6 a (BitVec.ofNat 12 (aOff + 8)),  .LD .x7 b (BitVec.ofNat 12 (bOff + 8)),  .BNE .x6 .x7 (cmpDigestWordImm baseIdx rejectIdx 1),
   .LD .x6 a (BitVec.ofNat 12 (aOff + 16)), .LD .x7 b (BitVec.ofNat 12 (bOff + 16)), .BNE .x6 .x7 (cmpDigestWordImm baseIdx rejectIdx 2),
   .LD .x6 a (BitVec.ofNat 12 (aOff + 24)), .LD .x7 b (BitVec.ofNat 12 (bOff + 24)), .BNE .x6 .x7 (cmpDigestWordImm baseIdx rejectIdx 3)]

private theorem execute_cmpWord (image : Image) (idx : Nat) (a b : Reg)
    (aOff bOff aBase bBase rejectIdx : Nat) (imm13 : BitVec 13)
    (state : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image idx
      [.LD .x6 a (BitVec.ofNat 12 aOff), .LD .x7 b (BitVec.ofNat 12 bOff), .BNE .x6 .x7 imm13])
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (haReg : state.getReg a = BitVec.ofNat 64 aBase)
    (hbReg : state.getReg b = BitVec.ofNat 64 bBase)
    (haNe6 : a ≠ .x6) (hbNe6 : b ≠ .x6)
    (haOffLt : aOff < 2048) (hbOffLt : bOff < 2048)
    (haA : (aBase + aOff) % 8 = 0) (hbA : (bBase + bOff) % 8 = 0)
    (haB : aBase + aOff + 8 ≤ MEMORY_BYTES) (hbB : bBase + bOff + 8 ≤ MEMORY_BYTES)
    (hbranchTgt : BitVec.ofNat 64 (0x1000 + 4 * (idx + 2)) + signExtend13 imm13 =
      BitVec.ofNat 64 (0x1000 + 4 * rejectIdx)) :
    execute image 3 state allowCoins =
      pure ⟨.unfinished,
        ((state.setReg .x6 (state.getMem (BitVec.ofNat 64 (aBase + aOff)))).setReg
          .x7 (state.getMem (BitVec.ofNat 64 (bBase + bOff)))).setPC
          (BitVec.ofNat 64 (0x1000 + 4 *
            (if state.getMem (BitVec.ofNat 64 (aBase + aOff)) =
                state.getMem (BitVec.ofNat 64 (bBase + bOff)) then idx + 3 else rejectIdx))),
        3, 0⟩ := by
  have hld_sl : HasSlice image idx [.LD .x6 a (BitVec.ofNat 12 aOff), .LD .x7 b (BitVec.ofNat 12 bOff)] :=
    hasSlice_subslice hslice 0 2 (by simp)
  have hbne_sl : HasSlice image (idx + 2) [.BNE .x6 .x7 imm13] :=
    hasSlice_subslice hslice 2 1 (by simp)
  have hld_mem : ∀ k (hk : k < 2),
      memoryArgumentsValid (([.LD .x6 a (BitVec.ofNat 12 aOff), .LD .x7 b (BitVec.ofNat 12 bOff)].take k).foldl execInstrBr state)
        ([.LD .x6 a (BitVec.ofNat 12 aOff), .LD .x7 b (BitVec.ofNat 12 bOff)][k]) = true := by
    intro k hk
    have hk2 : k = 0 ∨ k = 1 := by omega
    rcases hk2 with rfl | rfl
    · exact memValid_ld state .x6 a aOff aBase haOffLt haReg haA haB
    · apply memValid_ld _ .x7 b bOff bBase hbOffLt _ hbA hbB
      simp only [List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, hbNe6, not_false_eq_true, hbReg]
  have h2 := execute_linear_block image idx
    [.LD .x6 a (BitVec.ofNat 12 aOff), .LD .x7 b (BitVec.ofNat 12 bOff)]
    state allowCoins hld_sl hpc (by intro ins hins; simp at hins; rcases hins with rfl | rfl <;> rfl) hld_mem
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = [.LD .x6 a (BitVec.ofNat 12 aOff), .LD .x7 b (BitVec.ofNat 12 bOff)].foldl execInstrBr state := ⟨_, rfl⟩
  rw [← hs1_def] at h2
  simp only [List.length_cons, List.length_nil] at h2
  have hs1_eq : s1 = ((state.setReg .x6 (state.getMem (BitVec.ofNat 64 (aBase + aOff)))).setReg
      .x7 (state.getMem (BitVec.ofNat 64 (bBase + bOff)))).setPC (BitVec.ofNat 64 (0x1000 + 4 * (idx + 2))) := by
    have haAdd : state.getReg a + signExtend12 (BitVec.ofNat 12 aOff) = BitVec.ofNat 64 (aBase + aOff) := by
      rw [haReg, signExtend12_ofNat_lt aOff haOffLt, ← BitVec.ofNat_add]
    have hbAdd : state.getReg b + signExtend12 (BitVec.ofNat 12 bOff) = BitVec.ofNat 64 (bBase + bOff) := by
      rw [hbReg, signExtend12_ofNat_lt bOff hbOffLt, ← BitVec.ofNat_add]
    have hpc2 : (state.pc + 4) + 4 = BitVec.ofNat 64 (0x1000 + 4 * (idx + 2)) := by
      rw [hpc, pc_add_four, pc_add_four]
    simp only [hs1_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', getMem_setPC',
      getMem_setReg', ne_eq, hbNe6, not_false_eq_true, haAdd, hbAdd, setPC_pc']
    cases state; simp only [MachineState.setReg, MachineState.setPC]
    rw [hpc2]
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 2)) := by rw [hs1_eq, setPC_pc']
  have hfetch : fetch image s1 = some (.base (.BNE .x6 .x7 imm13)) :=
    fetch_of_hasSlice hbne_sl s1 0 (by simp) hs1_pc
  have h1 := execute_step_base image s1 allowCoins (.BNE .x6 .x7 imm13) hfetch rfl rfl
  rw [show (3 : Nat) = 2 + 1 by omega, execute_compose_pure h2, h1]
  simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]
  congr 1; congr 1
  have h6 : s1.getReg .x6 = state.getMem (BitVec.ofNat 64 (aBase + aOff)) := by
    rw [hs1_eq]; simp only [getReg_setPC', getReg_setReg_ne', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true]
  have h7 : s1.getReg .x7 = state.getMem (BitVec.ofNat 64 (bBase + bOff)) := by
    rw [hs1_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true]
  by_cases heq : state.getMem (BitVec.ofNat 64 (aBase + aOff)) =
      state.getMem (BitVec.ofNat 64 (bBase + bOff))
  · simp only [execInstrBr, h6, h7, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hs1_pc, pc_add_four]
    rw [hs1_eq, heq]; cases state; simp only [MachineState.setReg, MachineState.setPC]
  · simp only [execInstrBr, h6, h7, bne_iff_ne, ne_eq, heq, not_false_eq_true, ↓reduceIte,
      hs1_pc, hbranchTgt]
    rw [hs1_eq]; cases state; simp only [MachineState.setReg, MachineState.setPC]

/-- If the two 32-byte digests match, `cmpDigestOrReject` runs 12 steps (`12` cycles, `0` calls)
to `baseIdx + 12`, preserving all memory and every register other than `x6, x7`. -/
theorem execute_cmpDigestOrReject_eq (image : Image) (baseIdx rejectIdx : Nat)
    (a b : Reg) (aOff bOff aBase bBase : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx (cmpDigestInstrs a b aOff bOff baseIdx rejectIdx))
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (haReg : state.getReg a = BitVec.ofNat 64 aBase)
    (hbReg : state.getReg b = BitVec.ofNat 64 bBase)
    (haNe6 : a ≠ .x6) (haNe7 : a ≠ .x7) (hbNe6 : b ≠ .x6) (hbNe7 : b ≠ .x7)
    (haOffLt : aOff + 24 < 2048) (hbOffLt : bOff + 24 < 2048)
    (haOffA : aOff % 8 = 0) (hbOffA : bOff % 8 = 0)
    (haA : (aBase + aOff) % 8 = 0) (hbA : (bBase + bOff) % 8 = 0)
    (haB : aBase + aOff + 32 ≤ MEMORY_BYTES) (hbB : bBase + bOff + 32 ≤ MEMORY_BYTES)
    (hbr : ∀ j < 4,
      BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * j + 2)) + signExtend13 (cmpDigestWordImm baseIdx rejectIdx j) =
        BitVec.ofNat 64 (0x1000 + 4 * rejectIdx))
    (heq : readDigest state (aBase + aOff) = readDigest state (bBase + bOff)) :
    ∃ fin : MachineState,
      fin.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 12)) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → fin.getReg r = state.getReg r) ∧
      fin.mem = state.mem ∧
      execute image 12 state allowCoins = pure ⟨.unfinished, fin, 12, 0⟩ := by
  have hwEq : ∀ j < 4, state.getMem (BitVec.ofNat 64 (aBase + aOff + 8 * j)) =
      state.getMem (BitVec.ofNat 64 (bBase + bOff + 8 * j)) := by
    intro j hj
    have h := congrArg (fun d => digestWord d j) heq
    rw [digestWord_readDigest state (aBase + aOff) j hj,
        digestWord_readDigest state (bBase + bOff) j hj] at h
    exact h
  have hstep : ∀ (j : Nat) (hj : j < 4) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * j)) →
      s.getReg a = BitVec.ofNat 64 aBase →
      s.getReg b = BitVec.ofNat 64 bBase →
      s.mem = state.mem →
      ∃ s' : MachineState,
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * (j + 1))) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s'.getReg r = s.getReg r) ∧
        s'.mem = state.mem ∧
        execute image 3 s allowCoins = pure ⟨.unfinished, s', 3, 0⟩ := by
    intro j hj s hspc hsa hsb hsm
    have hsl : HasSlice image (baseIdx + 3 * j)
        [.LD .x6 a (BitVec.ofNat 12 (aOff + 8 * j)),
         .LD .x7 b (BitVec.ofNat 12 (bOff + 8 * j)), .BNE .x6 .x7 (cmpDigestWordImm baseIdx rejectIdx j)] := by
      have hlen : (cmpDigestInstrs a b aOff bOff baseIdx rejectIdx).length = 12 := by simp [cmpDigestInstrs]
      have h := hasSlice_subslice hslice (3 * j) 3 (by omega)
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj4 with rfl | rfl | rfl | rfl <;> simpa [cmpDigestInstrs] using h
    have hex := execute_cmpWord image (baseIdx + 3 * j) a b (aOff + 8 * j) (bOff + 8 * j)
      aBase bBase rejectIdx (cmpDigestWordImm baseIdx rejectIdx j) s allowCoins hsl hspc hsa hsb
      haNe6 hbNe6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hbr j hj)
    have hweq' : s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * j))) =
        s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * j))) := by
      simp only [MachineState.getMem, hsm, ← Nat.add_assoc]
      exact hwEq j hj
    rw [if_pos hweq'] at hex
    refine ⟨_, ?_, ?_, ?_, hex⟩
    · simp only [setPC_pc']; congr 1
    · intro r h6 h7
      simp only [getReg_setPC', getReg_setReg_ne', ne_eq, h6, h7, not_false_eq_true]
    · simp only [setPC_mem, setReg_mem, hsm]
  rcases hstep 0 (by omega) state hpc haReg hbReg rfl with ⟨s1, hs1_pc, hs1_reg, hs1_mem, hs1_ex⟩
  rcases hstep 1 (by omega) s1 hs1_pc (by rw [hs1_reg a haNe6 haNe7, haReg])
    (by rw [hs1_reg b hbNe6 hbNe7, hbReg]) hs1_mem with ⟨s2, hs2_pc, hs2_reg, hs2_mem, hs2_ex⟩
  rcases hstep 2 (by omega) s2 hs2_pc (by rw [hs2_reg a haNe6 haNe7, hs1_reg a haNe6 haNe7, haReg])
    (by rw [hs2_reg b hbNe6 hbNe7, hs1_reg b hbNe6 hbNe7, hbReg]) hs2_mem with ⟨s3, hs3_pc, hs3_reg, hs3_mem, hs3_ex⟩
  rcases hstep 3 (by omega) s3 hs3_pc
    (by rw [hs3_reg a haNe6 haNe7, hs2_reg a haNe6 haNe7, hs1_reg a haNe6 haNe7, haReg])
    (by rw [hs3_reg b hbNe6 hbNe7, hs2_reg b hbNe6 hbNe7, hs1_reg b hbNe6 hbNe7, hbReg])
    hs3_mem with ⟨s4, hs4_pc, hs4_reg, hs4_mem, hs4_ex⟩
  refine ⟨s4, hs4_pc, ?_, hs4_mem, ?_⟩
  · intro r h6 h7
    rw [hs4_reg r h6 h7, hs3_reg r h6 h7, hs2_reg r h6 h7, hs1_reg r h6 h7]
  · rw [show (12 : Nat) = 3 + (3 + (3 + 3)) by omega,
        execute_compose_pure hs1_ex, execute_compose_pure hs2_ex,
        execute_compose_pure hs3_ex, hs4_ex]
    simp only [pure_bind, Execution.charge]

/-- If the two 32-byte digests differ, `cmpDigestOrReject` branches to `rejectIdx` in `3*(j0+1) ≤ 12`
steps (`0` oracle calls). -/
theorem execute_cmpDigestOrReject_ne (image : Image) (baseIdx rejectIdx : Nat)
    (a b : Reg) (aOff bOff aBase bBase : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx (cmpDigestInstrs a b aOff bOff baseIdx rejectIdx))
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (haReg : state.getReg a = BitVec.ofNat 64 aBase)
    (hbReg : state.getReg b = BitVec.ofNat 64 bBase)
    (haNe6 : a ≠ .x6) (haNe7 : a ≠ .x7) (hbNe6 : b ≠ .x6) (hbNe7 : b ≠ .x7)
    (haOffLt : aOff + 24 < 2048) (hbOffLt : bOff + 24 < 2048)
    (haOffA : aOff % 8 = 0) (hbOffA : bOff % 8 = 0)
    (haA : (aBase + aOff) % 8 = 0) (hbA : (bBase + bOff) % 8 = 0)
    (haB : aBase + aOff + 32 ≤ MEMORY_BYTES) (hbB : bBase + bOff + 32 ≤ MEMORY_BYTES)
    (hbr : ∀ j < 4,
      BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * j + 2)) + signExtend13 (cmpDigestWordImm baseIdx rejectIdx j) =
        BitVec.ofNat 64 (0x1000 + 4 * rejectIdx))
    (hne : readDigest state (aBase + aOff) ≠ readDigest state (bBase + bOff)) :
    ∃ (steps : Nat) (fin : MachineState),
      steps ≤ 12 ∧
      fin.pc = BitVec.ofNat 64 (0x1000 + 4 * rejectIdx) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → fin.getReg r = state.getReg r) ∧
      fin.mem = state.mem ∧
      execute image steps state allowCoins = pure ⟨.unfinished, fin, steps, 0⟩ := by
  have hex_diff : ∃ j < 4, state.getMem (BitVec.ofNat 64 (aBase + aOff + 8 * j)) ≠
      state.getMem (BitVec.ofNat 64 (bBase + bOff + 8 * j)) := by
    by_contra hall
    push Not at hall
    apply hne
    unfold readDigest
    have h0 := hall 0 (by omega)
    have h1 := hall 1 (by omega)
    have h2 := hall 2 (by omega)
    have h3 := hall 3 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [h0, h1, h2, h3]
  have hstep : ∀ (j : Nat) (hj : j < 4) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * j)) →
      s.getReg a = BitVec.ofNat 64 aBase →
      s.getReg b = BitVec.ofNat 64 bBase →
      s.mem = state.mem →
      let wa := state.getMem (BitVec.ofNat 64 (aBase + aOff + 8 * j))
      let wb := state.getMem (BitVec.ofNat 64 (bBase + bOff + 8 * j))
      ∃ s' : MachineState,
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if wa = wb then baseIdx + 3 * (j + 1) else rejectIdx)) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s'.getReg r = s.getReg r) ∧
        s'.mem = state.mem ∧
        execute image 3 s allowCoins = pure ⟨.unfinished, s', 3, 0⟩ := by
    intro j hj s hspc hsa hsb hsm
    have hsl : HasSlice image (baseIdx + 3 * j)
        [.LD .x6 a (BitVec.ofNat 12 (aOff + 8 * j)),
         .LD .x7 b (BitVec.ofNat 12 (bOff + 8 * j)), .BNE .x6 .x7 (cmpDigestWordImm baseIdx rejectIdx j)] := by
      have hlen : (cmpDigestInstrs a b aOff bOff baseIdx rejectIdx).length = 12 := by simp [cmpDigestInstrs]
      have h := hasSlice_subslice hslice (3 * j) 3 (by omega)
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj4 with rfl | rfl | rfl | rfl <;> simpa [cmpDigestInstrs] using h
    have hex := execute_cmpWord image (baseIdx + 3 * j) a b (aOff + 8 * j) (bOff + 8 * j)
      aBase bBase rejectIdx (cmpDigestWordImm baseIdx rejectIdx j) s allowCoins hsl hspc hsa hsb
      haNe6 hbNe6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hbr j hj)
    have hwa : s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * j))) =
        state.getMem (BitVec.ofNat 64 (aBase + aOff + 8 * j)) := by
      simp only [MachineState.getMem, hsm, Nat.add_assoc]
    have hwb : s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * j))) =
        state.getMem (BitVec.ofNat 64 (bBase + bOff + 8 * j)) := by
      simp only [MachineState.getMem, hsm, Nat.add_assoc]
    rw [hwa, hwb] at hex
    refine ⟨_, ?_, ?_, ?_, hex⟩
    · simp only [setPC_pc']; split_ifs <;> congr 1 <;> omega
    · intro r h6 h7
      simp only [getReg_setPC', getReg_setReg_ne', ne_eq, h6, h7, not_false_eq_true]
    · simp only [setPC_mem, setReg_mem, hsm]
  rcases hstep 0 (by omega) state hpc haReg hbReg rfl with ⟨s1, hs1_pc, hs1_reg, hs1_mem, hs1_ex⟩
  by_cases h0 : state.getMem (BitVec.ofNat 64 (aBase + aOff + 8 * 0)) =
      state.getMem (BitVec.ofNat 64 (bBase + bOff + 8 * 0))
  · rw [if_pos h0] at hs1_pc
    rcases hstep 1 (by omega) s1 hs1_pc (by rw [hs1_reg a haNe6 haNe7, haReg])
      (by rw [hs1_reg b hbNe6 hbNe7, hbReg]) hs1_mem with ⟨s2, hs2_pc, hs2_reg, hs2_mem, hs2_ex⟩
    by_cases h1 : state.getMem (BitVec.ofNat 64 (aBase + aOff + 8 * 1)) =
        state.getMem (BitVec.ofNat 64 (bBase + bOff + 8 * 1))
    · rw [if_pos h1] at hs2_pc
      rcases hstep 2 (by omega) s2 hs2_pc
        (by rw [hs2_reg a haNe6 haNe7, hs1_reg a haNe6 haNe7, haReg])
        (by rw [hs2_reg b hbNe6 hbNe7, hs1_reg b hbNe6 hbNe7, hbReg])
        hs2_mem with ⟨s3, hs3_pc, hs3_reg, hs3_mem, hs3_ex⟩
      by_cases h2 : state.getMem (BitVec.ofNat 64 (aBase + aOff + 8 * 2)) =
          state.getMem (BitVec.ofNat 64 (bBase + bOff + 8 * 2))
      · rw [if_pos h2] at hs3_pc
        rcases hstep 3 (by omega) s3 hs3_pc
          (by rw [hs3_reg a haNe6 haNe7, hs2_reg a haNe6 haNe7, hs1_reg a haNe6 haNe7, haReg])
          (by rw [hs3_reg b hbNe6 hbNe7, hs2_reg b hbNe6 hbNe7, hs1_reg b hbNe6 hbNe7, hbReg])
          hs3_mem with ⟨s4, hs4_pc, hs4_reg, hs4_mem, hs4_ex⟩
        have h3 : state.getMem (BitVec.ofNat 64 (aBase + aOff + 8 * 3)) ≠
            state.getMem (BitVec.ofNat 64 (bBase + bOff + 8 * 3)) := by
          rcases hex_diff with ⟨j, hj, hjd⟩
          have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hj4 with rfl | rfl | rfl | rfl
          · exact absurd h0 hjd
          · exact absurd h1 hjd
          · exact absurd h2 hjd
          · exact hjd
        rw [if_neg h3] at hs4_pc
        refine ⟨12, s4, by omega, hs4_pc, fun r h6 h7 => by
          rw [hs4_reg r h6 h7, hs3_reg r h6 h7, hs2_reg r h6 h7, hs1_reg r h6 h7], hs4_mem, ?_⟩
        rw [show (12 : Nat) = 3 + (3 + (3 + 3)) by omega,
            execute_compose_pure hs1_ex, execute_compose_pure hs2_ex,
            execute_compose_pure hs3_ex, hs4_ex]
        simp only [pure_bind, Execution.charge]
      · rw [if_neg h2] at hs3_pc
        refine ⟨9, s3, by omega, hs3_pc, fun r h6 h7 => by
          rw [hs3_reg r h6 h7, hs2_reg r h6 h7, hs1_reg r h6 h7], hs3_mem, ?_⟩
        rw [show (9 : Nat) = 3 + (3 + 3) by omega,
            execute_compose_pure hs1_ex, execute_compose_pure hs2_ex, hs3_ex]
        simp only [pure_bind, Execution.charge]
    · rw [if_neg h1] at hs2_pc
      refine ⟨6, s2, by omega, hs2_pc, fun r h6 h7 => by
        rw [hs2_reg r h6 h7, hs1_reg r h6 h7], hs2_mem, ?_⟩
      rw [show (6 : Nat) = 3 + 3 by omega, execute_compose_pure hs1_ex, hs2_ex]
      simp only [pure_bind, Execution.charge]
  · rw [if_neg h0] at hs1_pc
    exact ⟨3, s1, by omega, hs1_pc, hs1_reg, hs1_mem, hs1_ex⟩

/-! ## Section 3: `bfEncode0Sub` (`libBase + 87..209`, 123 insns, `832,694` steps, 0 calls) -/

/-- Exact step/cycle count of `bfEncode0Sub`. -/
def bfEncode0StepCount : Nat := 832694

/-- Sub-message of length `bfMsgLen j` for block `blk < 2 ^ j` of `y : Fin 16 → GF256`. -/
def sliceMsg (j blk : Nat) (hj : j ≤ 4) (hblk : blk < 2 ^ j) (y : Fin 16 → GF256) :
    Fin (bfMsgLen j) → GF256 :=
  fun i => y ⟨blk * bfMsgLen j + i.val, by
    have hi := i.isLt
    unfold bfMsgLen at hi ⊢
    have hpow : 2 ^ j * 2 ^ (4 - j) = 16 := by
      rw [← pow_add, show j + (4 - j) = 4 by omega]; decide
    nlinarith⟩

private lemma splitHalfL_sliceMsg (j blk : Nat) (hj : j < 4) (hblk : blk < 2 ^ j)
    (y : Fin 16 → GF256) :
    splitHalfL hj (sliceMsg j blk (by omega) hblk y) =
      sliceMsg (j + 1) (2 * blk) (by omega) (by rw [pow_succ']; omega) y := by
  funext i
  unfold splitHalfL sliceMsg
  congr 1; ext
  have hml : bfMsgLen j = 2 * bfMsgLen (j + 1) := by
    unfold bfMsgLen; rw [show 4 - j = (4 - (j + 1)) + 1 by omega, pow_succ']
  dsimp only; rw [hml]; ring

private lemma splitHalfR_sliceMsg (j blk : Nat) (hj : j < 4) (hblk : blk < 2 ^ j)
    (y : Fin 16 → GF256) :
    splitHalfR hj (sliceMsg j blk (by omega) hblk y) =
      sliceMsg (j + 1) (2 * blk + 1) (by omega) (by rw [pow_succ']; omega) y := by
  funext i
  unfold splitHalfR sliceMsg
  congr 1; ext
  have hml : bfMsgLen j = 2 * bfMsgLen (j + 1) := by
    unfold bfMsgLen; rw [show 4 - j = (4 - (j + 1)) + 1 by omega, pow_succ']
  dsimp only; rw [hml]; ring

/-- Memory addresses that `bfEncode0Sub` is permitted to overwrite. -/
def BfEncode0Writable (w : Word) : Prop :=
  (scratchC0 ≤ w.toNat ∧ w.toNat < scratchC0 + 2048) ∨
  (scratchState + offTmpA ≤ w.toNat ∧ w.toNat < scratchState + offTmpA + 64) ∨
  w = BitVec.ofNat 64 (scratchState + offSavedRA) ∨
  w = BitVec.ofNat 64 (scratchState + offSavedL) ∨
  w = BitVec.ofNat 64 (scratchState + offSavedR)

/-- Postcondition after `bfEncode0Sub`. -/
structure BfEncode0Post (init : MachineState) (retIdx : Nat) (y : Fin 16 → GF256)
    (fin : MachineState) : Prop where
  pc_eq : fin.pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx)
  code_eq : ∀ idx (hidx : idx < 64),
    readDigest fin (scratchC0 + 32 * idx) = (bfEncode 0 y ⟨idx, hidx⟩).bits
  reg_pres : ∀ r : Reg,
    r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
    r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x20 → r ≠ .x22 → r ≠ .x23 →
    r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
    fin.getReg r = init.getReg r
  mem_pres : ∀ w : Word, ¬ BfEncode0Writable w → fin.getMem w = init.getMem w

/-! ### Decoded Sub-Slices of `bfEncode0Sub` (`libBase + 87..209`) -/

private def bfeEntryInstrs : List Instr :=
  [.SD .x3 .x1 0x300#12,
   .ADDI .x20 .x0 0#12,
   .ADDI .x23 .x0 0x200#12,
   .ADDI .x22 .x0 0#12, .SLLI .x22 .x22 11#6, .ADDI .x22 .x22 1#12,
   .SLLI .x22 .x22 11#6, .ADDI .x22 .x22 0#12]

private def bfeExpTailInstrs : List Instr :=
  [.ADDI .x23 .x23 32#12, .ADDI .x22 .x22 128#12, .ADDI .x20 .x20 1#12, .ADDI .x6 .x0 16#12]

private def bfeExpBneInstr : Instr := .BNE .x20 .x6 0x1f70#13
private def bfeLvlInitInstr : Instr := .ADDI .x23 .x0 4#12
private def bfeBlkInitInstr : Instr := .ADDI .x20 .x0 0#12
private def bfeXInitInstr : Instr := .ADDI .x10 .x0 0#12

private def bfeXPrepAInstrs : List Instr :=
  [.SD .x3 .x10 0x370#12,
   .ADD .x6 .x20 .x10, .SLLI .x6 .x6 5#6,
   .ADDI .x7 .x0 0#12, .SLLI .x7 .x7 11#6, .ADDI .x7 .x7 1#12, .SLLI .x7 .x7 11#6, .ADDI .x7 .x7 0#12,
   .ADD .x10 .x7 .x6, .SLLI .x7 .x23 5#6, .ADD .x11 .x10 .x7,
   .SD .x3 .x10 0x378#12]

private def bfeXPrepBInstrs : List Instr :=
  [.SLLI .x6 .x23 4#6, .ADDI .x7 .x0 0x200#12, .SUB .x6 .x7 .x6,
   .LD .x7 .x3 0x370#12, .SLLI .x7 .x7 3#6, .ADD .x6 .x6 .x7,
   .ADD .x6 .x2 .x6, .LD .x6 .x6 0#12]

private def bfeXPrepCInstrs : List Instr :=
  [.SD .x3 .x6 0x180#12, .SD .x3 .x0 0x188#12, .SD .x3 .x0 0x190#12, .SD .x3 .x0 0x198#12,
   .ADDI .x10 .x11 0#12, .ADDI .x11 .x3 0x180#12, .ADDI .x12 .x3 0x1a0#12]

private def bfeXPrepInstrs : List Instr :=
  bfeXPrepAInstrs ++ bfeXPrepBInstrs ++ bfeXPrepCInstrs

private def bfeJalGfMulInstr : Instr := .JAL .x1 0x1ffd78#21

private def bfePostMulInstrs : List Instr :=
  [.LD .x10 .x3 0x378#12, .SLLI .x7 .x23 5#6, .ADD .x11 .x10 .x7]

private def bfeXTailPreInstrs : List Instr :=
  [.LD .x10 .x3 0x370#12, .ADDI .x10 .x10 1#12]
private def bfeXBneInstr : Instr := .BNE .x10 .x23 0x1efc#13

private def bfeBlkTailPreInstrs : List Instr :=
  [.SLLI .x6 .x23 1#6, .ADD .x20 .x20 .x6, .ADDI .x6 .x0 64#12]
private def bfeBlkBneInstr : Instr := .BNE .x20 .x6 0x1ee8#13

private def bfeLvlTailPreInstrs : List Instr :=
  [.SLLI .x23 .x23 1#6, .ADDI .x6 .x0 64#12]
private def bfeLvlBneInstr : Instr := .BNE .x23 .x6 0x1ed8#13

private def bfeEpilogueLdInstr : Instr := .LD .x1 .x3 0x300#12
private def bfeRetInstr : Instr := .JALR .x0 .x1 0#12

private def bfeAllInstrs : List Instr :=
  bfeEntryInstrs ++
  copyDigestInstrs .x23 .x22 0 0 ++ copyDigestInstrs .x23 .x22 0 32 ++
  copyDigestInstrs .x23 .x22 0 64 ++ copyDigestInstrs .x23 .x22 0 96 ++
  bfeExpTailInstrs ++ [bfeExpBneInstr, bfeLvlInitInstr, bfeBlkInitInstr, bfeXInitInstr] ++
  bfeXPrepInstrs ++ [bfeJalGfMulInstr] ++ bfePostMulInstrs ++
  xorDigestInstrs .x10 .x3 .x10 0 offTmpB 0 ++
  xorDigestInstrs .x10 .x11 .x11 0 0 0 ++
  bfeXTailPreInstrs ++ [bfeXBneInstr] ++
  bfeBlkTailPreInstrs ++ [bfeBlkBneInstr] ++
  bfeLvlTailPreInstrs ++ [bfeLvlBneInstr, bfeEpilogueLdInstr, bfeRetInstr]

private theorem vcrLibBasic_len : vcrLibBasicInstrs.length = 210 := by
  rw [vcrLibBasicInstrs, decodeInstrs_length, vcrLibBasicWords_len]

set_option maxRecDepth 65536 in
private theorem bfe_all_slice : (vcrLibBasicInstrs.drop 87).take 123 = bfeAllInstrs := by decide

private theorem hasSlice_bfe {image : Image} {libBase : Nat} (hlib : HasVcrLibBasic image libBase)
    (off : Nat) (sub : List Instr) (hbound : off + sub.length ≤ 123)
    (heq : (bfeAllInstrs.drop off).take sub.length = sub) :
    HasSlice image (libBase + (87 + off)) sub := by
  have hlen : bfeAllInstrs.length = 123 := rfl
  have hall : HasSlice image (libBase + 87) bfeAllInstrs :=
    hasSlice_extract hlib 87 (by rw [vcrLibBasic_len, hlen]) bfe_all_slice
  have hsub := hasSlice_extract hall off (by rw [hlen]; exact hbound) heq
  simpa [Nat.add_assoc] using hsub

private theorem bfe_sl_entry : (bfeAllInstrs.drop 0).take 8 = bfeEntryInstrs := rfl
private theorem bfe_sl_cp0 : (bfeAllInstrs.drop 8).take 8 = copyDigestInstrs .x23 .x22 0 0 := rfl
private theorem bfe_sl_cp1 : (bfeAllInstrs.drop 16).take 8 = copyDigestInstrs .x23 .x22 0 32 := rfl
private theorem bfe_sl_cp2 : (bfeAllInstrs.drop 24).take 8 = copyDigestInstrs .x23 .x22 0 64 := rfl
private theorem bfe_sl_cp3 : (bfeAllInstrs.drop 32).take 8 = copyDigestInstrs .x23 .x22 0 96 := rfl
private theorem bfe_sl_exptail : (bfeAllInstrs.drop 40).take 4 = bfeExpTailInstrs := rfl
private theorem bfe_sl_expbne : (bfeAllInstrs.drop 44).take 1 = [bfeExpBneInstr] := rfl
private theorem bfe_sl_lvlinit : (bfeAllInstrs.drop 45).take 1 = [bfeLvlInitInstr] := rfl
private theorem bfe_sl_blkinit : (bfeAllInstrs.drop 46).take 1 = [bfeBlkInitInstr] := rfl
private theorem bfe_sl_xinit : (bfeAllInstrs.drop 47).take 1 = [bfeXInitInstr] := rfl
private theorem bfe_sl_xprepA : (bfeAllInstrs.drop 48).take 12 = bfeXPrepAInstrs := rfl
private theorem bfe_sl_xprepB : (bfeAllInstrs.drop 60).take 8 = bfeXPrepBInstrs := rfl
private theorem bfe_sl_xprepC : (bfeAllInstrs.drop 68).take 7 = bfeXPrepCInstrs := rfl
private theorem bfe_sl_jal : (bfeAllInstrs.drop 75).take 1 = [bfeJalGfMulInstr] := rfl
private theorem bfe_sl_postmul : (bfeAllInstrs.drop 76).take 3 = bfePostMulInstrs := rfl
private theorem bfe_sl_xor0 : (bfeAllInstrs.drop 79).take 16 = xorDigestInstrs .x10 .x3 .x10 0 offTmpB 0 := rfl
private theorem bfe_sl_xor1 : (bfeAllInstrs.drop 95).take 16 = xorDigestInstrs .x10 .x11 .x11 0 0 0 := rfl
private theorem bfe_sl_xtailpre : (bfeAllInstrs.drop 111).take 2 = bfeXTailPreInstrs := rfl
private theorem bfe_sl_xbne : (bfeAllInstrs.drop 113).take 1 = [bfeXBneInstr] := rfl
private theorem bfe_sl_blktailpre : (bfeAllInstrs.drop 114).take 3 = bfeBlkTailPreInstrs := rfl
private theorem bfe_sl_blkbne : (bfeAllInstrs.drop 117).take 1 = [bfeBlkBneInstr] := rfl
private theorem bfe_sl_lvltailpre : (bfeAllInstrs.drop 118).take 2 = bfeLvlTailPreInstrs := rfl
private theorem bfe_sl_lvlbne : (bfeAllInstrs.drop 120).take 1 = [bfeLvlBneInstr] := rfl
private theorem bfe_sl_epild : (bfeAllInstrs.drop 121).take 1 = [bfeEpilogueLdInstr] := rfl
private theorem bfe_sl_ret : (bfeAllInstrs.drop 122).take 1 = [bfeRetInstr] := rfl

private theorem se13_expbne : signExtend13 0x1f70#13 = -(BitVec.ofNat 64 (4 * 36)) := by decide
private theorem se21_jalgf : signExtend21 0x1ffd78#21 = -(BitVec.ofNat 64 (4 * 162)) := by decide
private theorem se13_xbne : signExtend13 0x1efc#13 = -(BitVec.ofNat 64 (4 * 65)) := by decide
private theorem se13_blkbne : signExtend13 0x1ee8#13 = -(BitVec.ofNat 64 (4 * 70)) := by decide
private theorem se13_lvlbne : signExtend13 0x1ed8#13 = -(BitVec.ofNat 64 (4 * 74)) := by decide

private theorem bfeEntry_lin : ∀ ins ∈ bfeEntryInstrs, IsLinearOneCycle ins = true := by
  intro ins hins; simp only [bfeEntryInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem bfeExpTail_lin : ∀ ins ∈ bfeExpTailInstrs, IsLinearOneCycle ins = true := by
  intro ins hins; simp only [bfeExpTailInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl <;> rfl

private theorem bfeXPrepA_lin : ∀ ins ∈ bfeXPrepAInstrs, IsLinearOneCycle ins = true := by
  intro ins hins; simp only [bfeXPrepAInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem bfeXPrepB_lin : ∀ ins ∈ bfeXPrepBInstrs, IsLinearOneCycle ins = true := by
  intro ins hins; simp only [bfeXPrepBInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem bfeXPrepC_lin : ∀ ins ∈ bfeXPrepCInstrs, IsLinearOneCycle ins = true := by
  intro ins hins; simp only [bfeXPrepCInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem bfePostMul_lin : ∀ ins ∈ bfePostMulInstrs, IsLinearOneCycle ins = true := by
  intro ins hins; simp only [bfePostMulInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl <;> rfl

private theorem bfeXTailPre_lin : ∀ ins ∈ bfeXTailPreInstrs, IsLinearOneCycle ins = true := by
  intro ins hins; simp only [bfeXTailPreInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl <;> rfl

private theorem bfeBlkTailPre_lin : ∀ ins ∈ bfeBlkTailPreInstrs, IsLinearOneCycle ins = true := by
  intro ins hins; simp only [bfeBlkTailPreInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl <;> rfl

private theorem bfeLvlTailPre_lin : ∀ ins ∈ bfeLvlTailPreInstrs, IsLinearOneCycle ins = true := by
  intro ins hins; simp only [bfeLvlTailPreInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl <;> rfl

/-! ### Phase 1: Expand `y[0..15]` into `c0[0..63]` (`16 * 37 = 592` steps) -/

private theorem execute_bfeExp_step (image : Image) (libBase k : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase) (hk : k < 16)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 95)))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 k)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (scratchY0 + 32 * k))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (scratchC0 + 128 * k)) :
    ∃ fin : MachineState,
      fin.pc = BitVec.ofNat 64 (0x1000 + 4 * (if k + 1 = 16 then libBase + 132 else libBase + 95)) ∧
      fin.getReg .x20 = BitVec.ofNat 64 (k + 1) ∧
      fin.getReg .x23 = BitVec.ofNat 64 (scratchY0 + 32 * (k + 1)) ∧
      fin.getReg .x22 = BitVec.ofNat 64 (scratchC0 + 128 * (k + 1)) ∧
      (∀ r < 4, readDigest fin (scratchC0 + 32 * (4 * k + r)) = readDigest s (scratchY0 + 32 * k)) ∧
      (∀ reg : Reg, reg ≠ .x6 → reg ≠ .x20 → reg ≠ .x22 → reg ≠ .x23 → fin.getReg reg = s.getReg reg) ∧
      (∀ w : Word, (∀ r < 4, ∀ j < 4, w ≠ BitVec.ofNat 64 (scratchC0 + 32 * (4 * k + r) + 8 * j)) →
        fin.getMem w = s.getMem w) ∧
      execute image 37 s allowCoins = pure ⟨.unfinished, fin, 37, 0⟩ := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hcp0_sl : HasSlice image (libBase + 95) (copyDigestInstrs .x23 .x22 0 0) :=
    hasSlice_bfe hlib 8 _ (by decide) bfe_sl_cp0
  have hcp1_sl : HasSlice image (libBase + 103) (copyDigestInstrs .x23 .x22 0 32) :=
    hasSlice_bfe hlib 16 _ (by decide) bfe_sl_cp1
  have hcp2_sl : HasSlice image (libBase + 111) (copyDigestInstrs .x23 .x22 0 64) :=
    hasSlice_bfe hlib 24 _ (by decide) bfe_sl_cp2
  have hcp3_sl : HasSlice image (libBase + 119) (copyDigestInstrs .x23 .x22 0 96) :=
    hasSlice_bfe hlib 32 _ (by decide) bfe_sl_cp3
  have htail_sl : HasSlice image (libBase + 127) bfeExpTailInstrs :=
    hasSlice_bfe hlib 40 _ (by decide) bfe_sl_exptail
  have hbne_sl : HasSlice image (libBase + 131) [bfeExpBneInstr] :=
    hasSlice_bfe hlib 44 _ (by decide) bfe_sl_expbne
  -- 4 copies
  have hcp0 := execute_copyDigest image (libBase + 95) .x23 .x22 0 0
    (scratchY0 + 32 * k) (scratchC0 + 128 * k) s allowCoins hcp0_sl hpc hx23 hx22
    (by decide) (by decide) (by omega) (by omega)
    (by unfold scratchY0; omega) (by unfold scratchC0; omega) (by omega) (by omega)
    (by unfold scratchY0 MEMORY_BYTES; omega) (by unfold scratchC0 MEMORY_BYTES; omega)
    (by unfold scratchY0 scratchC0; omega)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = copyDigestState s (scratchY0 + 32 * k) (scratchC0 + 128 * k) 0 0 (libBase + 95) := ⟨_, rfl⟩
  have hcp0' : execute image 8 s allowCoins = pure ⟨.unfinished, s1, 8, 0⟩ := by rw [hs1_def]; exact hcp0
  have hcp1 := execute_copyDigest image (libBase + 103) .x23 .x22 0 32
    (scratchY0 + 32 * k) (scratchC0 + 128 * k) s1 allowCoins hcp1_sl
    (by rw [hs1_def]; simp only [copyDigestState, setPC_pc'])
    (by rw [hs1_def, copyDigestState_getReg _ _ _ _ _ _ .x23 (by decide), hx23])
    (by rw [hs1_def, copyDigestState_getReg _ _ _ _ _ _ .x22 (by decide), hx22])
    (by decide) (by decide) (by omega) (by omega)
    (by unfold scratchY0; omega) (by unfold scratchC0; omega) (by omega) (by omega)
    (by unfold scratchY0 MEMORY_BYTES; omega) (by unfold scratchC0 MEMORY_BYTES; omega)
    (by unfold scratchY0 scratchC0; omega)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = copyDigestState s1 (scratchY0 + 32 * k) (scratchC0 + 128 * k) 0 32 (libBase + 103) := ⟨_, rfl⟩
  have hcp1' : execute image 8 s1 allowCoins = pure ⟨.unfinished, s2, 8, 0⟩ := by rw [hs2_def]; exact hcp1
  have hcp2 := execute_copyDigest image (libBase + 111) .x23 .x22 0 64
    (scratchY0 + 32 * k) (scratchC0 + 128 * k) s2 allowCoins hcp2_sl
    (by rw [hs2_def]; simp only [copyDigestState, setPC_pc'])
    (by rw [hs2_def, copyDigestState_getReg _ _ _ _ _ _ .x23 (by decide),
            hs1_def, copyDigestState_getReg _ _ _ _ _ _ .x23 (by decide), hx23])
    (by rw [hs2_def, copyDigestState_getReg _ _ _ _ _ _ .x22 (by decide),
            hs1_def, copyDigestState_getReg _ _ _ _ _ _ .x22 (by decide), hx22])
    (by decide) (by decide) (by omega) (by omega)
    (by unfold scratchY0; omega) (by unfold scratchC0; omega) (by omega) (by omega)
    (by unfold scratchY0 MEMORY_BYTES; omega) (by unfold scratchC0 MEMORY_BYTES; omega)
    (by unfold scratchY0 scratchC0; omega)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = copyDigestState s2 (scratchY0 + 32 * k) (scratchC0 + 128 * k) 0 64 (libBase + 111) := ⟨_, rfl⟩
  have hcp2' : execute image 8 s2 allowCoins = pure ⟨.unfinished, s3, 8, 0⟩ := by rw [hs3_def]; exact hcp2
  have hcp3 := execute_copyDigest image (libBase + 119) .x23 .x22 0 96
    (scratchY0 + 32 * k) (scratchC0 + 128 * k) s3 allowCoins hcp3_sl
    (by rw [hs3_def]; simp only [copyDigestState, setPC_pc'])
    (by rw [hs3_def, copyDigestState_getReg _ _ _ _ _ _ .x23 (by decide),
            hs2_def, copyDigestState_getReg _ _ _ _ _ _ .x23 (by decide),
            hs1_def, copyDigestState_getReg _ _ _ _ _ _ .x23 (by decide), hx23])
    (by rw [hs3_def, copyDigestState_getReg _ _ _ _ _ _ .x22 (by decide),
            hs2_def, copyDigestState_getReg _ _ _ _ _ _ .x22 (by decide),
            hs1_def, copyDigestState_getReg _ _ _ _ _ _ .x22 (by decide), hx22])
    (by decide) (by decide) (by omega) (by omega)
    (by unfold scratchY0; omega) (by unfold scratchC0; omega) (by omega) (by omega)
    (by unfold scratchY0 MEMORY_BYTES; omega) (by unfold scratchC0 MEMORY_BYTES; omega)
    (by unfold scratchY0 scratchC0; omega)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = copyDigestState s3 (scratchY0 + 32 * k) (scratchC0 + 128 * k) 0 96 (libBase + 119) := ⟨_, rfl⟩
  have hcp3' : execute image 8 s3 allowCoins = pure ⟨.unfinished, s4, 8, 0⟩ := by rw [hs4_def]; exact hcp3
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 127)) := by
    rw [hs4_def]; simp only [copyDigestState, setPC_pc']
  have hs4_reg : ∀ reg : Reg, reg ≠ .x6 → s4.getReg reg = s.getReg reg := fun reg h6 => by
    rw [hs4_def, copyDigestState_getReg _ _ _ _ _ _ reg h6,
        hs3_def, copyDigestState_getReg _ _ _ _ _ _ reg h6,
        hs2_def, copyDigestState_getReg _ _ _ _ _ _ reg h6,
        hs1_def, copyDigestState_getReg _ _ _ _ _ _ reg h6]
  -- Tail 4 linear insns + BNE
  have h4 := execute_linear_block image (libBase + 127) bfeExpTailInstrs s4 allowCoins htail_sl hs4_pc
    bfeExpTail_lin (by intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [bfeExpTailInstrs] at hi; omega
                       rcases this with rfl | rfl | rfl | rfl <;> rfl)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = bfeExpTailInstrs.foldl execInstrBr s4 := ⟨_, rfl⟩
  rw [← hs5_def] at h4
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 131)) := by
    simp only [hs5_def, bfeExpTailInstrs, List.foldl, execInstrBr, setPC_pc', hs4_pc, pc_add_four]
  have hs5_x20 : s5.getReg .x20 = BitVec.ofNat 64 (k + 1) := by
    have h20 : s4.getReg .x20 = BitVec.ofNat 64 k := by rw [hs4_reg .x20 (by decide), hx20]
    simp only [hs5_def, bfeExpTailInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, h20, signExtend12_ofNat_lt 1 (by omega)]
    rw [← BitVec.ofNat_add]
  have hs5_x23 : s5.getReg .x23 = BitVec.ofNat 64 (scratchY0 + 32 * (k + 1)) := by
    have h23 : s4.getReg .x23 = BitVec.ofNat 64 (scratchY0 + 32 * k) := by rw [hs4_reg .x23 (by decide), hx23]
    simp only [hs5_def, bfeExpTailInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, h23, signExtend12_ofNat_lt 32 (by omega)]
    rw [← BitVec.ofNat_add]; congr 1
  have hs5_x22 : s5.getReg .x22 = BitVec.ofNat 64 (scratchC0 + 128 * (k + 1)) := by
    have h22 : s4.getReg .x22 = BitVec.ofNat 64 (scratchC0 + 128 * k) := by rw [hs4_reg .x22 (by decide), hx22]
    simp only [hs5_def, bfeExpTailInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, h22, signExtend12_ofNat_lt 128 (by omega)]
    rw [← BitVec.ofNat_add]; congr 1
  have hs5_x6 : s5.getReg .x6 = BitVec.ofNat 64 16 := by
    simp only [hs5_def, bfeExpTailInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_x0', signExtend12_ofNat_lt 16 (by omega), BitVec.zero_add]
    rfl
  have hs5_mem : s5.mem = s4.mem := by
    simp only [hs5_def, bfeExpTailInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hfetch : fetch image s5 = some (.base bfeExpBneInstr) :=
    fetch_of_hasSlice hbne_sl s5 0 (by decide) hs5_pc
  have h1 := execute_step_base image s5 allowCoins bfeExpBneInstr hfetch rfl rfl
  obtain ⟨fin, hfin_def⟩ : ∃ fin, fin = execInstrBr s5 bfeExpBneInstr := ⟨_, rfl⟩
  have hfin_eq : fin = s5.setPC (BitVec.ofNat 64 (0x1000 + 4 * (if k + 1 = 16 then libBase + 132 else libBase + 95))) := by
    rw [hfin_def]
    by_cases h16 : k + 1 = 16
    · simp only [bfeExpBneInstr, execInstrBr, hs5_x20, hs5_x6, h16, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, hs5_pc, pc_add_four]
    · have hne : BitVec.ofNat 64 (k + 1) ≠ BitVec.ofNat 64 16 :=
        bv_ofNat_ne_of_ne (by omega) (by decide) h16
      simp only [bfeExpBneInstr, execInstrBr, hs5_x20, hs5_x6, bne_iff_ne, ne_eq, hne,
        not_false_eq_true, ↓reduceIte, h16, hs5_pc, se13_expbne]
      rw [pc_sub_4k (libBase + 131) 36 (by omega)]
      congr 2
  -- Helper: source digest scratchY0 + 32*k unchanged through s1..s4
  have hsrc_s1 : readDigest s1 (scratchY0 + 32 * k) = readDigest s (scratchY0 + 32 * k) := by
    apply readDigest_congr; intro j hj; rw [hs1_def]
    simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
    exact setDigestWords_getMem_outside _ _ _ _ (fun l hl => bv_ofNat_ne_of_ne
      (by unfold scratchY0; omega) (by unfold scratchC0; omega) (by unfold scratchY0 scratchC0; omega))
  have hsrc_s2 : readDigest s2 (scratchY0 + 32 * k) = readDigest s (scratchY0 + 32 * k) := by
    rw [← hsrc_s1]; apply readDigest_congr; intro j hj; rw [hs2_def]
    simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
    exact setDigestWords_getMem_outside _ _ _ _ (fun l hl => bv_ofNat_ne_of_ne
      (by unfold scratchY0; omega) (by unfold scratchC0; omega) (by unfold scratchY0 scratchC0; omega))
  have hsrc_s3 : readDigest s3 (scratchY0 + 32 * k) = readDigest s (scratchY0 + 32 * k) := by
    rw [← hsrc_s2]; apply readDigest_congr; intro j hj; rw [hs3_def]
    simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
    exact setDigestWords_getMem_outside _ _ _ _ (fun l hl => bv_ofNat_ne_of_ne
      (by unfold scratchY0; omega) (by unfold scratchC0; omega) (by unfold scratchY0 scratchC0; omega))
  have hfin_mem : ∀ w, fin.getMem w = s4.getMem w := fun w => by
    rw [hfin_eq, getMem_setPC']; simp only [MachineState.getMem, hs5_mem]
  refine ⟨fin, by rw [hfin_eq, setPC_pc'], by rw [hfin_eq, getReg_setPC', hs5_x20],
          by rw [hfin_eq, getReg_setPC', hs5_x23], by rw [hfin_eq, getReg_setPC', hs5_x22],
          ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [readDigest_congr fin s4 _ (fun j _ => hfin_mem _)]
    have h4r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases h4r with rfl | rfl | rfl | rfl
    · have ha : scratchC0 + 32 * (4 * k + 0) = scratchC0 + 128 * k := by omega
      rw [ha]
      have hnot : ∀ (st : MachineState) (off : Nat) (hoff : off = 32 ∨ off = 64 ∨ off = 96),
          readDigest (copyDigestState st (scratchY0 + 32 * k) (scratchC0 + 128 * k) 0 off (libBase + 95 + off / 4)) (scratchC0 + 128 * k) =
            readDigest st (scratchC0 + 128 * k) := fun st off hoff => by
        apply readDigest_congr; intro j hj
        simp only [copyDigestState, getMem_setPC', getMem_setReg']
        exact setDigestWords_getMem_outside _ _ _ _ (fun l hl => bv_ofNat_ne_of_ne
          (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega))
      rw [hs4_def, hnot s3 96 (by omega), hs3_def, hnot s2 64 (by omega), hs2_def, hnot s1 32 (by omega), hs1_def]
      have hm : readDigest (copyDigestState s (scratchY0 + 32 * k) (scratchC0 + 128 * k) 0 0 (libBase + 95)) (scratchC0 + 128 * k) =
          readDigest (setDigestWords s (scratchC0 + 128 * k) (readDigest s (scratchY0 + 32 * k))) (scratchC0 + 128 * k) :=
        readDigest_congr _ _ _ (fun j _ => by simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero])
      rw [hm, readDigest_setDigestWords_eq _ _ _ (by unfold scratchC0; omega)]
    · have ha : scratchC0 + 32 * (4 * k + 1) = scratchC0 + 128 * k + 32 := by omega
      rw [ha]
      have hnot : ∀ (st : MachineState) (off : Nat) (hoff : off = 64 ∨ off = 96),
          readDigest (copyDigestState st (scratchY0 + 32 * k) (scratchC0 + 128 * k) 0 off (libBase + 95 + off / 4)) (scratchC0 + 128 * k + 32) =
            readDigest st (scratchC0 + 128 * k + 32) := fun st off hoff => by
        apply readDigest_congr; intro j hj
        simp only [copyDigestState, getMem_setPC', getMem_setReg']
        exact setDigestWords_getMem_outside _ _ _ _ (fun l hl => bv_ofNat_ne_of_ne
          (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega))
      rw [hs4_def, hnot s3 96 (by omega), hs3_def, hnot s2 64 (by omega), hs2_def]
      have hm : readDigest (copyDigestState s1 (scratchY0 + 32 * k) (scratchC0 + 128 * k) 0 32 (libBase + 103)) (scratchC0 + 128 * k + 32) =
          readDigest (setDigestWords s1 (scratchC0 + 128 * k + 32) (readDigest s1 (scratchY0 + 32 * k))) (scratchC0 + 128 * k + 32) :=
        readDigest_congr _ _ _ (fun j _ => by simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero])
      rw [hm, readDigest_setDigestWords_eq _ _ _ (by unfold scratchC0; omega), hsrc_s1]
    · have ha : scratchC0 + 32 * (4 * k + 2) = scratchC0 + 128 * k + 64 := by omega
      rw [ha]
      have hnot : readDigest s4 (scratchC0 + 128 * k + 64) = readDigest s3 (scratchC0 + 128 * k + 64) := by
        apply readDigest_congr; intro j hj; rw [hs4_def]
        simp only [copyDigestState, getMem_setPC', getMem_setReg']
        exact setDigestWords_getMem_outside _ _ _ _ (fun l hl => bv_ofNat_ne_of_ne
          (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega))
      rw [hnot, hs3_def]
      have hm : readDigest (copyDigestState s2 (scratchY0 + 32 * k) (scratchC0 + 128 * k) 0 64 (libBase + 111)) (scratchC0 + 128 * k + 64) =
          readDigest (setDigestWords s2 (scratchC0 + 128 * k + 64) (readDigest s2 (scratchY0 + 32 * k))) (scratchC0 + 128 * k + 64) :=
        readDigest_congr _ _ _ (fun j _ => by simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero])
      rw [hm, readDigest_setDigestWords_eq _ _ _ (by unfold scratchC0; omega), hsrc_s2]
    · have ha : scratchC0 + 32 * (4 * k + 3) = scratchC0 + 128 * k + 96 := by omega
      rw [ha, hs4_def]
      have hm : readDigest (copyDigestState s3 (scratchY0 + 32 * k) (scratchC0 + 128 * k) 0 96 (libBase + 119)) (scratchC0 + 128 * k + 96) =
          readDigest (setDigestWords s3 (scratchC0 + 128 * k + 96) (readDigest s3 (scratchY0 + 32 * k))) (scratchC0 + 128 * k + 96) :=
        readDigest_congr _ _ _ (fun j _ => by simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero])
      rw [hm, readDigest_setDigestWords_eq _ _ _ (by unfold scratchC0; omega), hsrc_s3]
  · intro reg h6 h20 h22 h23
    rw [hfin_eq, getReg_setPC']
    have h5r : s5.getReg reg = s4.getReg reg := by
      simp only [hs5_def, bfeExpTailInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h6, h20, h22, h23, not_false_eq_true]
    rw [h5r, hs4_reg reg h6]
  · intro w hnot
    rw [hfin_mem w, hs4_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg']
    rw [setDigestWords_getMem_outside _ _ _ w (fun j hj => by
      have : scratchC0 + 128 * k + 96 + 8 * j = scratchC0 + 32 * (4 * k + 3) + 8 * j := by omega
      rw [this]; exact hnot 3 (by omega) j hj)]
    rw [hs3_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg']
    rw [setDigestWords_getMem_outside _ _ _ w (fun j hj => by
      have : scratchC0 + 128 * k + 64 + 8 * j = scratchC0 + 32 * (4 * k + 2) + 8 * j := by omega
      rw [this]; exact hnot 2 (by omega) j hj)]
    rw [hs2_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg']
    rw [setDigestWords_getMem_outside _ _ _ w (fun j hj => by
      have : scratchC0 + 128 * k + 32 + 8 * j = scratchC0 + 32 * (4 * k + 1) + 8 * j := by omega
      rw [this]; exact hnot 1 (by omega) j hj)]
    rw [hs1_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
    exact setDigestWords_getMem_outside _ _ _ w (fun j hj => by
      have : scratchC0 + 128 * k + 8 * j = scratchC0 + 32 * (4 * k + 0) + 8 * j := by omega
      rw [this]; exact hnot 0 (by omega) j hj)
  · change execute image 4 s4 allowCoins = pure ⟨.unfinished, s5, 4, 0⟩ at h4
    rw [show (37 : Nat) = 8 + (8 + (8 + (8 + (4 + 1)))) by omega,
        execute_compose_pure hcp0', execute_compose_pure hcp1', execute_compose_pure hcp2',
        execute_compose_pure hcp3', execute_compose_pure h4, h1, ← hfin_def]
    simp only [pure_bind, Execution.charge, instructionCycles, bfeExpBneInstr]

private theorem execute_bfeExp_loop (image : Image) (libBase : Nat) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase) (y : Fin 16 → GF256) :
    ∀ (rem k : Nat) (_hpos : 0 < rem) (hsum : k + rem = 16) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 95)) →
      s.getReg .x20 = BitVec.ofNat 64 k →
      s.getReg .x23 = BitVec.ofNat 64 (scratchY0 + 32 * k) →
      s.getReg .x22 = BitVec.ofNat 64 (scratchC0 + 128 * k) →
      (∀ i (hi : i < 16), readDigest s (scratchY0 + 32 * i) = (y ⟨i, hi⟩).bits) →
      (∀ i (hi : i < k), ∀ r < 4, readDigest s (scratchC0 + 32 * (4 * i + r)) = (y ⟨i, by omega⟩).bits) →
      ∃ fin : MachineState,
        fin.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 132)) ∧
        (∀ i (hi : i < 16), ∀ r < 4, readDigest fin (scratchC0 + 32 * (4 * i + r)) = (y ⟨i, hi⟩).bits) ∧
        (∀ reg : Reg, reg ≠ .x6 → reg ≠ .x20 → reg ≠ .x22 → reg ≠ .x23 → fin.getReg reg = s.getReg reg) ∧
        (∀ w : Word, (∀ idx < 64, ∀ j < 4, w ≠ BitVec.ofNat 64 (scratchC0 + 32 * idx + 8 * j)) →
          fin.getMem w = s.getMem w) ∧
        execute image (rem * 37) s allowCoins = pure ⟨.unfinished, fin, rem * 37, 0⟩ := by
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ r ih =>
    intro k _ hsum s hpc hx20 hx23 hx22 hy hprev
    have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
    rcases execute_bfeExp_step image libBase k s allowCoins hlib (by omega) hpc hx20 hx23 hx22 with
      ⟨s1, hs1_pc, hs1_x20, hs1_x23, hs1_x22, hs1_c, hs1_reg, hs1_mem, hs1_ex⟩
    cases r with
    | zero =>
      have hk16 : k + 1 = 16 := by omega
      rw [if_pos hk16] at hs1_pc
      refine ⟨s1, hs1_pc, ?_, hs1_reg, fun w hw => hs1_mem w (fun r hr j hj => hw (4 * k + r) (by omega) j hj),
        by simpa [Nat.one_mul] using hs1_ex⟩
      intro i hi r hr
      by_cases hik : i = k
      · subst hik; rw [hs1_c r hr, hy i hi]
      · rw [readDigest_congr s1 s _ (fun j hj => hs1_mem _ (fun r' hr' l hl =>
              bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega)))]
        exact hprev i (by omega) r hr
    | succ r' =>
      have hne : k + 1 ≠ 16 := by omega
      rw [if_neg hne] at hs1_pc
      have ih' := ih (k + 1) (by omega) (by omega) s1 hs1_pc hs1_x20 hs1_x23 hs1_x22
        (fun i hi => by
          rw [readDigest_congr s1 s _ (fun j hj => hs1_mem _ (fun r' hr' l hl =>
            bv_ofNat_ne_of_ne (by unfold scratchY0; omega) (by unfold scratchC0; omega)
              (by unfold scratchY0 scratchC0; omega)))]
          exact hy i hi)
        (fun i hi r hr => by
          by_cases hik : i = k
          · subst hik; rw [hs1_c r hr, hy i (by omega)]
          · rw [readDigest_congr s1 s _ (fun j hj => hs1_mem _ (fun r' hr' l hl =>
              bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega)))]
            exact hprev i (by omega) r hr)
      rcases ih' with ⟨fin, hfin_pc, hfin_c, hfin_reg, hfin_mem, hfin_ex⟩
      refine ⟨fin, hfin_pc, hfin_c, fun reg h6 h20 h22 h23 => by
        rw [hfin_reg reg h6 h20 h22 h23, hs1_reg reg h6 h20 h22 h23],
        fun w hw => by
          rw [hfin_mem w hw, hs1_mem w (fun r hr j hj => hw (4 * k + r) (by omega) j hj)], ?_⟩
      rw [show (r' + 2) * 37 = 37 + (r' + 1) * 37 by omega,
          execute_compose_pure hs1_ex, hfin_ex]
      simp only [pure_bind, Execution.charge]

/-! ### Phase 2: Butterfly Step (`6500` steps), Block Loop, and 4-Level Loop -/

private theorem twiddle_load_eq (image : Image) (s : MachineState) (j x : Nat)
    (hj : j < 4) (hx : x < bfCodeLen (j + 1)) (htw : HasTwiddles image s) :
    let half := bfCodeLen (j + 1)
    let off := (512 - 16 * half) + 8 * x
    s.getMem (BitVec.ofNat 64 (dataBase image + off)) = BitVec.ofNat 64 (bfTwiddleNat j x) := by
  dsimp only
  have htwE := twiddleTable_eq_bfTwiddleNat
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj4 with rfl | rfl | rfl | rfl
  · have hhalf : bfCodeLen 1 = 32 := by decide
    have hlt : x < 32 := by simpa [hhalf] using hx
    have hoff : 512 - 16 * bfCodeLen 1 + 8 * x = 8 * x := by rw [hhalf]; omega
    rw [hoff, htw.2 x (by omega), htwE.1 x hlt]
  · have hhalf : bfCodeLen 2 = 16 := by decide
    have hlt : x < 16 := by simpa [hhalf] using hx
    have hoff : 512 - 16 * bfCodeLen 2 + 8 * x = 8 * (32 + x) := by rw [hhalf]; omega
    rw [hoff, htw.2 (32 + x) (by omega), htwE.2.1 x hlt]
  · have hhalf : bfCodeLen 3 = 8 := by decide
    have hlt : x < 8 := by simpa [hhalf] using hx
    have hoff : 512 - 16 * bfCodeLen 3 + 8 * x = 8 * (48 + x) := by rw [hhalf]; omega
    rw [hoff, htw.2 (48 + x) (by omega), htwE.2.2.1 x hlt]
  · have hhalf : bfCodeLen 4 = 4 := by decide
    have hlt : x < 4 := by simpa [hhalf] using hx
    have hoff : 512 - 16 * bfCodeLen 4 + 8 * x = 8 * (56 + x) := by rw [hhalf]; omega
    rw [hoff, htw.2 (56 + x) (by omega), htwE.2.2.2 x hlt]

private theorem bfTwiddleNat_lt_pow64 (j x : Nat) (hj : j < 4) (hx : x < bfCodeLen (j + 1)) :
    bfTwiddleNat j x < 2 ^ 64 := by
  have h17 : bfTwiddleNat j x < 2 ^ 17 := by
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj4 with rfl | rfl | rfl | rfl <;>
    · revert x hx; decide
  exact lt_trans h17 (by decide)

set_option maxHeartbeats 400000 in
private theorem execute_bfeXPrep (image : Image) (libBase j base x : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (hdbA : dataBase image % 8 = 0) (hdbB : dataBase image + 480 ≤ MEMORY_BYTES)
    (hdbDisj : scratchState + 2048 ≤ dataBase image)
    (hj : j < 4)
    (hbase : base + 2 * bfCodeLen (j + 1) ≤ 64)
    (hx : x < bfCodeLen (j + 1))
    (htw : HasTwiddles image s)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 135)))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (bfCodeLen (j + 1)))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 x) :
    let half := bfCodeLen (j + 1)
    let Lptr := scratchC0 + 32 * (base + x)
    let Rptr := scratchC0 + 32 * (base + x + half)
    ∃ s1 : MachineState,
      s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 162)) ∧
      s1.getReg .x10 = BitVec.ofNat 64 Rptr ∧
      s1.getReg .x11 = BitVec.ofNat 64 (scratchState + offTmpA) ∧
      s1.getReg .x12 = BitVec.ofNat 64 (scratchState + offTmpB) ∧
      (∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
        s1.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpA + 8 * k)) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedR) →
        s1.getMem w = s.getMem w) ∧
      s1.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) = BitVec.ofNat 64 x ∧
      s1.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) = BitVec.ofNat 64 Lptr ∧
      readDigest s1 (scratchState + offTmpA) = (bfTwiddle j x).bits ∧
      execute image 27 s allowCoins = pure ⟨.unfinished, s1, 27, 0⟩ := by
  dsimp only
  set half := bfCodeLen (j + 1)
  have hhalf_range : 4 ≤ half ∧ half ≤ 32 := by
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj4 with rfl | rfl | rfl | rfl <;> change 4 ≤ bfCodeLen _ ∧ bfCodeLen _ ≤ 32 <;> decide
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  set Lptr := scratchC0 + 32 * (base + x)
  set Rptr := scratchC0 + 32 * (base + x + half)
  set twOff := (512 - 16 * half) + 8 * x
  have htwOff_lt : twOff + 8 ≤ 480 := by omega
  have htwOff_al : twOff % 8 = 0 := by omega
  have hprepA_sl : HasSlice image (libBase + 135) bfeXPrepAInstrs :=
    hasSlice_bfe hlib 48 _ (by decide) bfe_sl_xprepA
  have hprepB_sl : HasSlice image (libBase + 147) bfeXPrepBInstrs :=
    hasSlice_bfe hlib 60 _ (by decide) bfe_sl_xprepB
  have hprepC_sl : HasSlice image (libBase + 155) bfeXPrepCInstrs :=
    hasSlice_bfe hlib 68 _ (by decide) bfe_sl_xprepC
  have hs1_li2048 : (((((0#64 + signExtend12 0#12) <<< 11) + signExtend12 1#12) <<< 11) +
      signExtend12 0#12 : Word) = BitVec.ofNat 64 scratchC0 := by decide
  -- 1a. PrepA (12 steps)
  have hprepA_mem : ∀ k (hk : k < bfeXPrepAInstrs.length),
      memoryArgumentsValid ((bfeXPrepAInstrs.take k).foldl execInstrBr s) bfeXPrepAInstrs[k] = true := by
    intro k hk
    have hk12 : k < 12 := by simpa [bfeXPrepAInstrs] using hk
    interval_cases k
    · exact memValid_sd s .x3 .x10 0x370 scratchState (by omega) hx3
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · apply memValid_sd _ .x3 .x10 0x378 scratchState (by omega) _
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      simp only [bfeXPrepAInstrs, List.take, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hx3]
  have h12 := execute_linear_block image (libBase + 135) bfeXPrepAInstrs s allowCoins hprepA_sl hpc
    bfeXPrepA_lin hprepA_mem
  obtain ⟨sa, hsa_def⟩ : ∃ sa, sa = bfeXPrepAInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [← hsa_def] at h12
  change execute image 12 s allowCoins = pure ⟨.unfinished, sa, 12, 0⟩ at h12
  have hsa_pc : sa.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 147)) := by
    simp only [hsa_def, bfeXPrepAInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hsa_reg : ∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 → sa.getReg reg = s.getReg reg := by
    intro reg h6 h7 h10 h11
    simp only [hsa_def, bfeXPrepAInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      getReg_setMem', ne_eq, h6, h7, h10, h11, not_false_eq_true]
  have hsa_x11 : sa.getReg .x11 = BitVec.ofNat 64 Rptr := by
    simp only [hsa_def, bfeXPrepAInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      hx20, hx10, hx23]
    change BitVec.ofNat 64 scratchC0 + ((BitVec.ofNat 64 base + BitVec.ofNat 64 x) <<< 5) +
      (BitVec.ofNat 64 half <<< 5) = BitVec.ofNat 64 Rptr
    rw [← BitVec.ofNat_add, bv_ofNat_shl, bv_ofNat_shl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1; unfold Rptr; ring
  have hsa_mem_out : ∀ w : Word,
      w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
      w ≠ BitVec.ofNat 64 (scratchState + offSavedR) → sa.getMem w = s.getMem w := by
    intro w hL hR
    simp only [hsa_def, bfeXPrepAInstrs, List.foldl, execInstrBr, getMem_setPC',
      getReg_setPC', getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
      signExtend12_ofNat_lt 0x370 (by omega), signExtend12_ofNat_lt 0x378 (by omega)]
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add,
        getMem_setMem_ne' _ _ _ _ (by simpa [offSavedR] using hR)]
    simp only [getMem_setPC', getMem_setReg']
    exact getMem_setMem_ne' _ _ _ _ (by simpa [offSavedL] using hL)
  have hsa_savedL : sa.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) = BitVec.ofNat 64 x := by
    simp only [hsa_def, bfeXPrepAInstrs, List.foldl, execInstrBr, getMem_setPC',
      getReg_setPC', getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
      signExtend12_ofNat_lt 0x370 (by omega), signExtend12_ofNat_lt 0x378 (by omega)]
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add,
        getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offSavedL; omega) (by unfold scratchState; omega) (by unfold offSavedL; omega))]
    simp only [getMem_setPC', getMem_setReg']
    unfold offSavedL; rw [getMem_setMem_eq', hx10]
  have hsa_savedR : sa.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) = BitVec.ofNat 64 Lptr := by
    simp only [hsa_def, bfeXPrepAInstrs, List.foldl, execInstrBr, getMem_setPC',
      getReg_setPC', getReg_setReg_eq', getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq,
      reduceCtorEq, not_false_eq_true, hx3, hx20, hx10,
      signExtend12_ofNat_lt 0x370 (by omega), signExtend12_ofNat_lt 0x378 (by omega)]
    rw [show BitVec.ofNat 64 scratchState + BitVec.ofNat 64 0x378 =
          BitVec.ofNat 64 (scratchState + offSavedR) by rw [← BitVec.ofNat_add]; rfl,
        getMem_setMem_eq']
    change BitVec.ofNat 64 scratchC0 + ((BitVec.ofNat 64 base + BitVec.ofNat 64 x) <<< 5) = BitVec.ofNat 64 Lptr
    rw [← BitVec.ofNat_add, bv_ofNat_shl, ← BitVec.ofNat_add]
    congr 1; unfold Lptr; ring
  -- 1b. PrepB (8 steps)
  have hsa_x2 : sa.getReg .x2 = BitVec.ofNat 64 (dataBase image) := by
    rw [hsa_reg .x2 (by decide) (by decide) (by decide) (by decide), htw.1]
  have hsa_x3 : sa.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hsa_reg .x3 (by decide) (by decide) (by decide) (by decide), hx3]
  have hsa_x23 : sa.getReg .x23 = BitVec.ofNat 64 half := by
    rw [hsa_reg .x23 (by decide) (by decide) (by decide) (by decide), hx23]
  have htw_addr_eq : BitVec.ofNat 64 (dataBase image) +
      ((BitVec.ofNat 64 512 - (BitVec.ofNat 64 half <<< 4)) + (BitVec.ofNat 64 x <<< 3)) =
      BitVec.ofNat 64 (dataBase image + twOff) := by
    rw [bv_ofNat_shl, bv_ofNat_shl, show half * 2 ^ 4 = 16 * half by omega,
        show x * 2 ^ 3 = 8 * x by omega,
        bv_ofNat_sub 512 (16 * half) (by omega) (by decide), ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  have hprepB_mem : ∀ k (hk : k < bfeXPrepBInstrs.length),
      memoryArgumentsValid ((bfeXPrepBInstrs.take k).foldl execInstrBr sa) bfeXPrepBInstrs[k] = true := by
    intro k hk
    have hk8 : k < 8 := by simpa [bfeXPrepBInstrs] using hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · apply memValid_ld _ .x7 .x3 0x370 scratchState (by omega) _
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      simp only [bfeXPrepBInstrs, List.take, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hsa_x3]
    · rfl
    · rfl
    · rfl
    · apply memValid_ld _ .x6 .x6 0 (dataBase image + twOff) (by omega) _ (by omega) (by omega)
      simp only [bfeXPrepBInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', getReg_x0', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
        not_false_eq_true, hsa_x2, hsa_x3, hsa_x23, signExtend12_ofNat_lt 0x200 (by omega),
        signExtend12_ofNat_lt 0x370 (by omega), BitVec.zero_add]
      rw [← BitVec.ofNat_add]
      change BitVec.ofNat 64 (dataBase image) +
        ((BitVec.ofNat 64 512 - (BitVec.ofNat 64 half <<< 4)) +
          (sa.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) <<< 3)) = _
      rw [hsa_savedL]; exact htw_addr_eq
  have h8 := execute_linear_block image (libBase + 147) bfeXPrepBInstrs sa allowCoins hprepB_sl hsa_pc
    bfeXPrepB_lin hprepB_mem
  obtain ⟨sb, hsb_def⟩ : ∃ sb, sb = bfeXPrepBInstrs.foldl execInstrBr sa := ⟨_, rfl⟩
  rw [← hsb_def] at h8
  change execute image 8 sa allowCoins = pure ⟨.unfinished, sb, 8, 0⟩ at h8
  have hsb_pc : sb.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 155)) := by
    simp only [hsb_def, bfeXPrepBInstrs, List.foldl, execInstrBr, setPC_pc', hsa_pc, pc_add_four]
  have hsb_mem : sb.mem = sa.mem := by
    simp only [hsb_def, bfeXPrepBInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hsb_reg : ∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → sb.getReg reg = sa.getReg reg := by
    intro reg h6 h7
    simp only [hsb_def, bfeXPrepBInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h6, h7, not_false_eq_true]
  have hsb_x3 : sb.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hsb_reg .x3 (by decide) (by decide), hsa_x3]
  have hsb_x11 : sb.getReg .x11 = BitVec.ofNat 64 Rptr := by
    rw [hsb_reg .x11 (by decide) (by decide), hsa_x11]
  have hsb_x6 : sb.getReg .x6 = BitVec.ofNat 64 (bfTwiddleNat j x) := by
    have htwVal : s.getMem (BitVec.ofNat 64 (dataBase image + twOff)) =
        BitVec.ofNat 64 (bfTwiddleNat j x) := twiddle_load_eq image s j x hj hx htw
    simp only [hsb_def, bfeXPrepBInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_x0', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hsa_x2, hsa_x3, hsa_x23, signExtend12_ofNat_lt 0x200 (by omega),
      signExtend12_ofNat_lt 0x370 (by omega), signExtend12_ofNat_lt 0 (by omega),
      BitVec.zero_add, BitVec.add_zero]
    rw [← BitVec.ofNat_add]
    change sa.getMem (BitVec.ofNat 64 (dataBase image) +
      ((BitVec.ofNat 64 512 - (BitVec.ofNat 64 half <<< 4)) +
        (sa.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) <<< 3))) = _
    rw [hsa_savedL, htw_addr_eq,
        hsa_mem_out _
          (bv_ofNat_ne_of_ne (by omega) (by unfold scratchState offSavedL; omega) (by unfold scratchState offSavedL at *; omega))
          (bv_ofNat_ne_of_ne (by omega) (by unfold scratchState offSavedR; omega) (by unfold scratchState offSavedR at *; omega)),
        htwVal]
  -- 1c. PrepC (7 steps)
  have hprepC_mem : ∀ k (hk : k < bfeXPrepCInstrs.length),
      memoryArgumentsValid ((bfeXPrepCInstrs.take k).foldl execInstrBr sb) bfeXPrepCInstrs[k] = true := by
    intro k hk
    have hk7 : k < 7 := by simpa [bfeXPrepCInstrs] using hk
    interval_cases k
    · exact memValid_sd sb .x3 .x6 0x180 scratchState (by omega) hsb_x3
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
    · apply memValid_sd _ .x3 .x0 0x188 scratchState (by omega) _
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      simp only [bfeXPrepCInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hsb_x3]
    · apply memValid_sd _ .x3 .x0 0x190 scratchState (by omega) _
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      simp only [bfeXPrepCInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hsb_x3]
    · apply memValid_sd _ .x3 .x0 0x198 scratchState (by omega) _
        (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      simp only [bfeXPrepCInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hsb_x3]
    · rfl
    · rfl
    · rfl
  have h7 := execute_linear_block image (libBase + 155) bfeXPrepCInstrs sb allowCoins hprepC_sl hsb_pc
    bfeXPrepC_lin hprepC_mem
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = bfeXPrepCInstrs.foldl execInstrBr sb := ⟨_, rfl⟩
  rw [← hs1_def] at h7
  change execute image 7 sb allowCoins = pure ⟨.unfinished, s1, 7, 0⟩ at h7
  have h27 : execute image 27 s allowCoins = pure ⟨.unfinished, s1, 27, 0⟩ := by
    rw [show (27 : Nat) = 12 + (8 + 7) by omega,
        execute_compose_pure h12, execute_compose_pure h8, h7]
    simp only [pure_bind, Execution.charge]
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 162)) := by
    simp only [hs1_def, bfeXPrepCInstrs, List.foldl, execInstrBr, setPC_pc', hsb_pc, pc_add_four]
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 Rptr := by
    simp only [hs1_def, bfeXPrepCInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true,
      hsb_x11, signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (scratchState + offTmpA) := by
    simp only [hs1_def, bfeXPrepCInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hsb_x3,
      signExtend12_ofNat_lt 0x180 (by omega)]
    rw [← BitVec.ofNat_add]; rfl
  have hs1_x12 : s1.getReg .x12 = BitVec.ofNat 64 (scratchState + offTmpB) := by
    simp only [hs1_def, bfeXPrepCInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hsb_x3,
      signExtend12_ofNat_lt 0x1a0 (by omega)]
    rw [← BitVec.ofNat_add]; rfl
  have hs1_reg : ∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
      s1.getReg reg = s.getReg reg := by
    intro reg h6 h7 h10 h11 h12
    have hc : s1.getReg reg = sb.getReg reg := by
      simp only [hs1_def, bfeXPrepCInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        getReg_setMem', ne_eq, h10, h11, h12, not_false_eq_true]
    rw [hc, hsb_reg reg h6 h7, hsa_reg reg h6 h7 h10 h11]
  have hs1_mem_sb : ∀ w : Word,
      (∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpA + 8 * k)) →
      s1.getMem w = sb.getMem w := by
    intro w hA
    have h0 : w ≠ BitVec.ofNat 64 (scratchState + 0x180) := by simpa [offTmpA] using hA 0 (by omega)
    have h1 : w ≠ BitVec.ofNat 64 (scratchState + 0x188) := by simpa [offTmpA] using hA 1 (by omega)
    have h2 : w ≠ BitVec.ofNat 64 (scratchState + 0x190) := by simpa [offTmpA] using hA 2 (by omega)
    have h3 : w ≠ BitVec.ofNat 64 (scratchState + 0x198) := by simpa [offTmpA] using hA 3 (by omega)
    simp only [hs1_def, bfeXPrepCInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
      getReg_setPC', getReg_setMem', hsb_x3,
      signExtend12_ofNat_lt 0x180 (by omega), signExtend12_ofNat_lt 0x188 (by omega),
      signExtend12_ofNat_lt 0x190 (by omega), signExtend12_ofNat_lt 0x198 (by omega)]
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        getMem_setMem_ne' _ _ _ _ h3, getMem_setPC',
        getMem_setMem_ne' _ _ _ _ h2, getMem_setPC',
        getMem_setMem_ne' _ _ _ _ h1, getMem_setPC',
        getMem_setMem_ne' _ _ _ _ h0]
  have hs1_mem_out : ∀ w : Word,
      (∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpA + 8 * k)) →
      w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
      w ≠ BitVec.ofNat 64 (scratchState + offSavedR) →
      s1.getMem w = s.getMem w := by
    intro w hA hL hR
    rw [hs1_mem_sb w hA]; simp only [MachineState.getMem, hsb_mem]
    exact hsa_mem_out w hL hR
  have hs1_savedL : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) = BitVec.ofNat 64 x := by
    rw [hs1_mem_sb _ (fun k hk => bv_ofNat_ne_of_ne (by unfold scratchState offSavedL; omega)
      (by unfold scratchState offTmpA; omega) (by unfold offSavedL offTmpA; omega))]
    simp only [MachineState.getMem, hsb_mem]; exact hsa_savedL
  have hs1_savedR : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) = BitVec.ofNat 64 Lptr := by
    rw [hs1_mem_sb _ (fun k hk => bv_ofNat_ne_of_ne (by unfold scratchState offSavedR; omega)
      (by unfold scratchState offTmpA; omega) (by unfold offSavedR offTmpA; omega))]
    simp only [MachineState.getMem, hsb_mem]; exact hsa_savedR
  have hs1_tmpA : readDigest s1 (scratchState + offTmpA) = (bfTwiddle j x).bits := by
    have htwLt64 : bfTwiddleNat j x < 2 ^ 64 := bfTwiddleNat_lt_pow64 j x hj hx
    have hstepC : ∀ (k : Nat) (hk : k < 4),
        s1.getMem (BitVec.ofNat 64 (scratchState + offTmpA + 8 * k)) =
          if k = 0 then BitVec.ofNat 64 (bfTwiddleNat j x) else 0#64 := by
      intro k hk
      have hbase : s1.getMem (BitVec.ofNat 64 (scratchState + offTmpA + 8 * k)) =
          ((((sb.setMem (BitVec.ofNat 64 (scratchState + 0x180)) (BitVec.ofNat 64 (bfTwiddleNat j x))).setMem
                (BitVec.ofNat 64 (scratchState + 0x188)) 0#64).setMem
              (BitVec.ofNat 64 (scratchState + 0x190)) 0#64).setMem
            (BitVec.ofNat 64 (scratchState + 0x198)) 0#64).getMem
            (BitVec.ofNat 64 (scratchState + offTmpA + 8 * k)) := by
        simp only [hs1_def, bfeXPrepCInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
          getReg_setPC', getReg_setMem', getReg_x0', hsb_x3, hsb_x6,
          signExtend12_ofNat_lt 0x180 (by omega), signExtend12_ofNat_lt 0x188 (by omega),
          signExtend12_ofNat_lt 0x190 (by omega), signExtend12_ofNat_lt 0x198 (by omega)]
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        simp only [MachineState.getMem, MachineState.setMem, MachineState.setPC]
      rw [hbase]
      have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4k with rfl | rfl | rfl | rfl
      · rw [getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState; omega) (by unfold offTmpA; omega)),
            getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState; omega) (by unfold offTmpA; omega)),
            getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState; omega) (by unfold offTmpA; omega))]
        unfold offTmpA; rw [Nat.mul_zero, Nat.add_zero, getMem_setMem_eq']; rfl
      · rw [getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState; omega) (by unfold offTmpA; omega)),
            getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState; omega) (by unfold offTmpA; omega))]
        rw [show scratchState + offTmpA + 8 * 1 = scratchState + 0x188 by unfold scratchState offTmpA; rfl, getMem_setMem_eq']; rfl
      · rw [getMem_setMem_ne' _ _ _ _ (bv_ofNat_ne_of_ne (by unfold scratchState offTmpA; omega) (by unfold scratchState; omega) (by unfold offTmpA; omega))]
        rw [show scratchState + offTmpA + 8 * 2 = scratchState + 0x190 by unfold scratchState offTmpA; rfl, getMem_setMem_eq']; rfl
      · rw [show scratchState + offTmpA + 8 * 3 = scratchState + 0x198 by unfold scratchState offTmpA; rfl, getMem_setMem_eq']; rfl
    have hm0 : s1.getMem (BitVec.ofNat 64 (scratchState + offTmpA)) = BitVec.ofNat 64 (bfTwiddleNat j x) := by
      simpa [Nat.mul_zero, Nat.add_zero] using hstepC 0 (by omega)
    have hm1 : s1.getMem (BitVec.ofNat 64 (scratchState + offTmpA + 8)) = 0#64 := by
      simpa using hstepC 1 (by omega)
    have hm2 : s1.getMem (BitVec.ofNat 64 (scratchState + offTmpA + 16)) = 0#64 := by
      simpa using hstepC 2 (by omega)
    have hm3 : s1.getMem (BitVec.ofNat 64 (scratchState + offTmpA + 24)) = 0#64 := by
      simpa using hstepC 3 (by omega)
    unfold readDigest bfTwiddle gfOfNat
    rw [hm0, hm1, hm2, hm3]
    exact wordsToDigest_ofNat_lt64 (bfTwiddleNat j x) htwLt64
  exact ⟨s1, hs1_pc, hs1_x10, hs1_x11, hs1_x12, hs1_reg, hs1_mem_out, hs1_savedL, hs1_savedR, hs1_tmpA, h27⟩

private theorem execute_bfeButterfly_step (image : Image) (libBase j base x : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (hdbA : dataBase image % 8 = 0) (hdbB : dataBase image + 480 ≤ MEMORY_BYTES)
    (hdbDisj : scratchState + 2048 ≤ dataBase image)
    (hj : j < 4)
    (hbase : base + 2 * bfCodeLen (j + 1) ≤ 64)
    (hx : x < bfCodeLen (j + 1))
    (htw : HasTwiddles image s)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 135)))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (bfCodeLen (j + 1)))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 x) :
    let half := bfCodeLen (j + 1)
    let L : GF256 := ⟨readDigest s (scratchC0 + 32 * (base + x))⟩
    let R : GF256 := ⟨readDigest s (scratchC0 + 32 * (base + x + half))⟩
    let L' : GF256 := L + bfTwiddle j x * R
    let R' : GF256 := L' + R
    ∃ fin : MachineState,
      fin.pc = BitVec.ofNat 64 (0x1000 + 4 * (if x + 1 = half then libBase + 201 else libBase + 135)) ∧
      fin.getReg .x10 = BitVec.ofNat 64 (x + 1) ∧
      readDigest fin (scratchC0 + 32 * (base + x)) = L'.bits ∧
      readDigest fin (scratchC0 + 32 * (base + x + half)) = R'.bits ∧
      HasTwiddles image fin ∧
      (∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 →
        reg ≠ .x17 → reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        fin.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (∀ k < 4, w ≠ BitVec.ofNat 64 (scratchC0 + 32 * (base + x) + 8 * k)) →
        (∀ k < 4, w ≠ BitVec.ofNat 64 (scratchC0 + 32 * (base + x + half) + 8 * k)) →
        (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpA + 64 ≤ w.toNat) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedR) →
        fin.getMem w = s.getMem w) ∧
      execute image 6500 s allowCoins = pure ⟨.unfinished, fin, 6500, 0⟩ := by
  dsimp only
  set half := bfCodeLen (j + 1)
  have hhalf_range : 4 ≤ half ∧ half ≤ 32 := by
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj4 with rfl | rfl | rfl | rfl <;> change 4 ≤ bfCodeLen _ ∧ bfCodeLen _ ≤ 32 <;> decide
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hLptr_def : scratchC0 + 32 * (base + x) + 32 * half = scratchC0 + 32 * (base + x + half) := by ring
  set Lptr := scratchC0 + 32 * (base + x)
  set Rptr := scratchC0 + 32 * (base + x + half)
  have hjal_sl : HasSlice image (libBase + 162) [bfeJalGfMulInstr] :=
    hasSlice_bfe hlib 75 _ (by decide) bfe_sl_jal
  have hpm_sl : HasSlice image (libBase + 163) bfePostMulInstrs :=
    hasSlice_bfe hlib 76 _ (by decide) bfe_sl_postmul
  have hxor0_sl : HasSlice image (libBase + 166) (xorDigestInstrs .x10 .x3 .x10 0 offTmpB 0) :=
    hasSlice_bfe hlib 79 _ (by decide) bfe_sl_xor0
  have hxor1_sl : HasSlice image (libBase + 182) (xorDigestInstrs .x10 .x11 .x11 0 0 0) :=
    hasSlice_bfe hlib 95 _ (by decide) bfe_sl_xor1
  have hxt_sl : HasSlice image (libBase + 198) bfeXTailPreInstrs :=
    hasSlice_bfe hlib 111 _ (by decide) bfe_sl_xtailpre
  have hxbne_sl : HasSlice image (libBase + 200) [bfeXBneInstr] :=
    hasSlice_bfe hlib 113 _ (by decide) bfe_sl_xbne
  -- 1. Prep (27 steps)
  rcases execute_bfeXPrep image libBase j base x s allowCoins hlib hdbA hdbB hdbDisj hj hbase hx htw hpc hx3 hx23 hx20 hx10 with
    ⟨s1, hs1_pc, hs1_x10, hs1_x11, hs1_x12, hs1_reg, hs1_mem_out, hs1_savedL, hs1_savedR, hs1_tmpA, h27⟩
  -- 2. JAL x1 gf-mul (1 step)
  have hfetch_jal : fetch image s1 = some (.base bfeJalGfMulInstr) :=
    fetch_of_hasSlice hjal_sl s1 0 (by decide) hs1_pc
  have hjal := execute_step_base image s1 allowCoins bfeJalGfMulInstr hfetch_jal rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 bfeJalGfMulInstr := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.setReg .x1 (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 163)))).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * libBase)) := by
    rw [hs2_def]; simp only [bfeJalGfMulInstr, execInstrBr, hs1_pc, pc_add_four, se21_jalgf]
    rw [pc_sub_4k (libBase + 162) 162 (by omega)]
    simp [show libBase + 162 - 162 = libBase by omega]
  -- 3. gfMulSub (6434 steps)
  have hgf := execute_gfMulSub image libBase Rptr (scratchState + offTmpA) (scratchState + offTmpB)
    (libBase + 163) s2 allowCoins hlib (by rw [hs2_eq, setPC_pc'])
    (by rw [hs2_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true])
    (by have := hlib.1; have := hlib.2.1; omega)
    (by rw [hs2_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs1_x10])
    (by rw [hs2_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs1_x11])
    (by rw [hs2_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs1_x12])
    (by unfold Rptr scratchC0; omega) (by unfold Rptr scratchC0 MEMORY_BYTES; omega)
    (by unfold scratchState offTmpA; omega) (by unfold scratchState offTmpA MEMORY_BYTES; omega)
    (by unfold scratchState offTmpB; omega) (by unfold scratchState offTmpB MEMORY_BYTES; omega)
  rcases hgf with ⟨s3, hs3_post, hs3_ex⟩
  have hs2_R : readDigest s2 Rptr = readDigest s Rptr := by
    apply readDigest_congr; intro k hk
    rw [hs2_eq, getMem_setPC', getMem_setReg']
    exact hs1_mem_out _
      (fun l hl => bv_ofNat_ne_of_ne (by unfold Rptr scratchC0; omega) (by unfold scratchState offTmpA; omega) (by unfold Rptr scratchC0 scratchState offTmpA; omega))
      (bv_ofNat_ne_of_ne (by unfold Rptr scratchC0; omega) (by unfold scratchState offSavedL; omega) (by unfold Rptr scratchC0 scratchState offSavedL; omega))
      (bv_ofNat_ne_of_ne (by unfold Rptr scratchC0; omega) (by unfold scratchState offSavedR; omega) (by unfold Rptr scratchC0 scratchState offSavedR; omega))
  have hs2_A : readDigest s2 (scratchState + offTmpA) = (bfTwiddle j x).bits := by
    rw [readDigest_congr s2 s1 _ (fun k _ => by rw [hs2_eq, getMem_setPC', getMem_setReg']), hs1_tmpA]
  have hs3_tmpB : readDigest s3 (scratchState + offTmpB) = (bfTwiddle j x * ⟨readDigest s Rptr⟩).bits := by
    have h1 := hs3_post.digest_eq
    rw [hs2_R, hs2_A] at h1
    rw [h1, mul_comm]
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs3_post.reg_pres .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs2_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
        hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
  have hs3_x23 : s3.getReg .x23 = BitVec.ofNat 64 half := by
    rw [hs3_post.reg_pres .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs2_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
        hs1_reg .x23 (by decide) (by decide) (by decide) (by decide) (by decide), hx23]
  have hs3_savedR : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) = BitVec.ofNat 64 Lptr := by
    rw [hs3_post.mem_pres _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)]
      unfold scratchState offSavedR offTmpB; omega),
      hs2_eq, getMem_setPC', getMem_setReg', hs1_savedR]
  -- 4. Post-mul (3 steps): LD x10 x3 0x378; SLLI x7 x23 5; ADD x11 x10 x7
  have hpm := execute_linear_block image (libBase + 163) bfePostMulInstrs s3 allowCoins hpm_sl
    hs3_post.pc_eq bfePostMul_lin (by
      intro k hk; have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by simp [bfePostMulInstrs] at hk; omega
      rcases hk3 with rfl | rfl | rfl
      · exact memValid_ld s3 .x10 .x3 0x378 scratchState (by omega) hs3_x3
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      · rfl
      · rfl)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = bfePostMulInstrs.foldl execInstrBr s3 := ⟨_, rfl⟩
  rw [← hs4_def] at hpm
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 166)) := by
    simp only [hs4_def, bfePostMulInstrs, List.foldl, execInstrBr, setPC_pc', hs3_post.pc_eq, pc_add_four]
  have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 Lptr := by
    simp only [hs4_def, bfePostMulInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs3_x3,
      signExtend12_ofNat_lt 0x378 (by omega)]
    rw [← BitVec.ofNat_add]; exact hs3_savedR
  have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 Rptr := by
    simp only [hs4_def, bfePostMulInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs3_x3, hs3_x23,
      signExtend12_ofNat_lt 0x378 (by omega)]
    rw [← BitVec.ofNat_add]
    change s3.getMem (BitVec.ofNat 64 (scratchState + offSavedR)) + (BitVec.ofNat 64 half <<< 5) = BitVec.ofNat 64 Rptr
    rw [hs3_savedR, bv_ofNat_shl, ← BitVec.ofNat_add, show half * 2 ^ 5 = 32 * half by omega, hLptr_def]
  have hs4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState := by
    simp only [hs4_def, bfePostMulInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hs3_x3]
  have hs4_mem : s4.mem = s3.mem := by
    simp only [hs4_def, bfePostMulInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  -- 5. xorDigest x10 x3 x10 0 offTmpB 0 (16 steps): L' = L ^ (t*R)
  have hxor0 := execute_xorDigest image (libBase + 166) .x10 .x3 .x10 0 offTmpB 0
    Lptr scratchState Lptr s4 allowCoins hxor0_sl hs4_pc hs4_x10 hs4_x3 hs4_x10
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by unfold offTmpB; omega) (by omega)
    (by unfold Lptr scratchC0; omega) (by unfold scratchState offTmpB; omega) (by unfold Lptr scratchC0; omega)
    (by omega) (by unfold offTmpB; omega) (by omega)
    (by unfold Lptr scratchC0 MEMORY_BYTES; omega) (by unfold scratchState offTmpB MEMORY_BYTES; omega)
    (by unfold Lptr scratchC0 MEMORY_BYTES; omega)
    (by omega) (by unfold Lptr scratchC0 scratchState offTmpB; omega)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = (((setDigestWords s4 (Lptr + 0)
      (readDigest s4 (Lptr + 0) ^^^ readDigest s4 (scratchState + offTmpB))).setReg
      .x6 (digestWord (readDigest s4 (Lptr + 0) ^^^ readDigest s4 (scratchState + offTmpB)) 3)).setReg
      .x7 (digestWord (readDigest s4 (scratchState + offTmpB)) 3)).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 166 + 16))) := ⟨_, rfl⟩
  rw [← hs5_def] at hxor0
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 182)) := by
    rw [hs5_def, setPC_pc']
  -- 6. xorDigest x10 x11 x11 0 0 0 (16 steps): R' = L' ^ R
  have hxor1 := execute_xorDigest image (libBase + 182) .x10 .x11 .x11 0 0 0
    Lptr Rptr Rptr s5 allowCoins hxor1_sl hs5_pc
    (by rw [hs5_def]; simp only [getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, reduceCtorEq, not_false_eq_true, hs4_x10])
    (by rw [hs5_def]; simp only [getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, reduceCtorEq, not_false_eq_true, hs4_x11])
    (by rw [hs5_def]; simp only [getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, reduceCtorEq, not_false_eq_true, hs4_x11])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
    (by unfold Lptr scratchC0; omega) (by unfold Rptr scratchC0; omega) (by unfold Rptr scratchC0; omega)
    (by omega) (by omega) (by omega)
    (by unfold Lptr scratchC0 MEMORY_BYTES; omega) (by unfold Rptr scratchC0 MEMORY_BYTES; omega)
    (by unfold Rptr scratchC0 MEMORY_BYTES; omega)
    (by unfold Lptr Rptr; omega) (by omega)
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = (((setDigestWords s5 (Rptr + 0)
      (readDigest s5 (Lptr + 0) ^^^ readDigest s5 (Rptr + 0))).setReg
      .x6 (digestWord (readDigest s5 (Lptr + 0) ^^^ readDigest s5 (Rptr + 0)) 3)).setReg
      .x7 (digestWord (readDigest s5 (Rptr + 0)) 3)).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 182 + 16))) := ⟨_, rfl⟩
  rw [← hs6_def] at hxor1
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 198)) := by rw [hs6_def, setPC_pc']
  have hs6_x3 : s6.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs6_def]; simp only [getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hs5_def]; simp only [getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, reduceCtorEq, not_false_eq_true, hs4_x3]
  have hs6_x23 : s6.getReg .x23 = BitVec.ofNat 64 half := by
    rw [hs6_def]; simp only [getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hs5_def]; simp only [getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, reduceCtorEq, not_false_eq_true]
    simp only [hs4_def, bfePostMulInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs3_x23]
  have hs6_mem_s3 : ∀ w : Word,
      (∀ k < 4, w ≠ BitVec.ofNat 64 (Lptr + 8 * k)) →
      (∀ k < 4, w ≠ BitVec.ofNat 64 (Rptr + 8 * k)) →
      s6.getMem w = s3.getMem w := by
    intro w hL hR
    rw [hs6_def]; simp only [getMem_setPC', getMem_setReg', Nat.add_zero]
    rw [setDigestWords_getMem_outside _ _ _ w hR]
    rw [hs5_def]; simp only [getMem_setPC', getMem_setReg', Nat.add_zero]
    rw [setDigestWords_getMem_outside _ _ _ w hL]
    simp only [MachineState.getMem, hs4_mem]
  -- 7. Tail: LD x10 x3 0x370; ADDI x10 x10 1; BNE x10 x23 (-260) (3 steps)
  have hxt := execute_linear_block image (libBase + 198) bfeXTailPreInstrs s6 allowCoins hxt_sl hs6_pc
    bfeXTailPre_lin (by
      intro k hk; have hk2 : k = 0 ∨ k = 1 := by simp [bfeXTailPreInstrs] at hk; omega
      rcases hk2 with rfl | rfl
      · exact memValid_ld s6 .x10 .x3 0x370 scratchState (by omega) hs6_x3
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      · rfl)
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = bfeXTailPreInstrs.foldl execInstrBr s6 := ⟨_, rfl⟩
  rw [← hs7_def] at hxt
  have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 200)) := by
    simp only [hs7_def, bfeXTailPreInstrs, List.foldl, execInstrBr, setPC_pc', hs6_pc, pc_add_four]
  have hs6_savedL : s6.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) = BitVec.ofNat 64 x := by
    rw [hs6_mem_s3 _
          (fun k hk => bv_ofNat_ne_of_ne (by unfold scratchState offSavedL; omega) (by unfold Lptr scratchC0; omega) (by unfold Lptr scratchC0 scratchState offSavedL; omega))
          (fun k hk => bv_ofNat_ne_of_ne (by unfold scratchState offSavedL; omega) (by unfold Rptr scratchC0; omega) (by unfold Rptr scratchC0 scratchState offSavedL; omega)),
        hs3_post.mem_pres _ (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)]
          unfold scratchState offSavedL offTmpB; omega),
        hs2_eq, getMem_setPC', getMem_setReg', hs1_savedL]
  have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 (x + 1) := by
    simp only [hs7_def, bfeXTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      hs6_x3, signExtend12_ofNat_lt 0x370 (by omega), signExtend12_ofNat_lt 1 (by omega)]
    rw [← BitVec.ofNat_add]
    change s6.getMem (BitVec.ofNat 64 (scratchState + offSavedL)) + BitVec.ofNat 64 1 = _
    rw [hs6_savedL, ← BitVec.ofNat_add]
  have hs7_x23 : s7.getReg .x23 = BitVec.ofNat 64 half := by
    simp only [hs7_def, bfeXTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hs6_x23]
  have hs7_mem : s7.mem = s6.mem := by
    simp only [hs7_def, bfeXTailPreInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hfetch_bne : fetch image s7 = some (.base bfeXBneInstr) :=
    fetch_of_hasSlice hxbne_sl s7 0 (by decide) hs7_pc
  have hbne := execute_step_base image s7 allowCoins bfeXBneInstr hfetch_bne rfl rfl
  obtain ⟨fin, hfin_def⟩ : ∃ fin, fin = execInstrBr s7 bfeXBneInstr := ⟨_, rfl⟩
  have hfin_eq : fin = s7.setPC (BitVec.ofNat 64 (0x1000 + 4 * (if x + 1 = half then libBase + 201 else libBase + 135))) := by
    rw [hfin_def]
    by_cases hxh : x + 1 = half
    · simp only [bfeXBneInstr, execInstrBr, hs7_x10, hs7_x23, hxh, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, hs7_pc, pc_add_four]
    · have hne : BitVec.ofNat 64 (x + 1) ≠ BitVec.ofNat 64 half :=
        bv_ofNat_ne_of_ne (by omega) (by omega) hxh
      simp only [bfeXBneInstr, execInstrBr, hs7_x10, hs7_x23, bne_iff_ne, ne_eq, hne,
        not_false_eq_true, ↓reduceIte, hxh, hs7_pc, se13_xbne]
      rw [pc_sub_4k (libBase + 200) 65 (by omega)]
      congr 2
  -- Compute L' and R' digests in fin
  have hs4_L : readDigest s4 Lptr = readDigest s Lptr := by
    apply readDigest_congr; intro k hk
    simp only [MachineState.getMem, hs4_mem]
    change s3.getMem _ = s.getMem _
    rw [hs3_post.mem_pres _ (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Lptr scratchC0; omega)]
          unfold Lptr scratchC0 scratchState offTmpB; omega),
        hs2_eq, getMem_setPC', getMem_setReg']
    exact hs1_mem_out _
      (fun l hl => bv_ofNat_ne_of_ne (by unfold Lptr scratchC0; omega) (by unfold scratchState offTmpA; omega) (by unfold Lptr scratchC0 scratchState offTmpA; omega))
      (bv_ofNat_ne_of_ne (by unfold Lptr scratchC0; omega) (by unfold scratchState offSavedL; omega) (by unfold Lptr scratchC0 scratchState offSavedL; omega))
      (bv_ofNat_ne_of_ne (by unfold Lptr scratchC0; omega) (by unfold scratchState offSavedR; omega) (by unfold Lptr scratchC0 scratchState offSavedR; omega))
  have hs4_R : readDigest s4 Rptr = readDigest s Rptr := by
    apply readDigest_congr; intro k hk
    simp only [MachineState.getMem, hs4_mem]
    change s3.getMem _ = s.getMem _
    rw [hs3_post.mem_pres _ (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Rptr scratchC0; omega)]
          unfold Rptr scratchC0 scratchState offTmpB; omega)]
    have := congrArg (fun d => digestWord d k) hs2_R
    rw [digestWord_readDigest s2 Rptr k hk, digestWord_readDigest s Rptr k hk] at this
    exact this
  have hs4_tmpB : readDigest s4 (scratchState + offTmpB) = (bfTwiddle j x * ⟨readDigest s Rptr⟩).bits := by
    rw [readDigest_congr s4 s3 _ (fun k _ => by simp only [MachineState.getMem, hs4_mem]), hs3_tmpB]
  have hs5_L : readDigest s5 Lptr = ((⟨readDigest s Lptr⟩ : GF256) + bfTwiddle j x * ⟨readDigest s Rptr⟩).bits := by
    have hm : readDigest s5 Lptr =
        readDigest (setDigestWords s4 Lptr (readDigest s4 Lptr ^^^ readDigest s4 (scratchState + offTmpB))) Lptr :=
      readDigest_congr _ _ _ (fun k _ => by rw [hs5_def]; simp only [getMem_setPC', getMem_setReg', Nat.add_zero])
    rw [hm, readDigest_setDigestWords_eq _ _ _ (by unfold Lptr scratchC0; omega), hs4_L, hs4_tmpB]
    exact (GF256.add_bits _ _).symm
  have hs5_R : readDigest s5 Rptr = readDigest s Rptr := by
    rw [← hs4_R]; apply readDigest_congr; intro k hk
    rw [hs5_def]; simp only [getMem_setPC', getMem_setReg', Nat.add_zero]
    exact setDigestWords_getMem_outside _ _ _ _ (fun l hl =>
      bv_ofNat_ne_of_ne (by unfold Rptr scratchC0; omega) (by unfold Lptr scratchC0; omega) (by unfold Lptr Rptr; omega))
  have hfin_mem_s6 : ∀ w, fin.getMem w = s6.getMem w := fun w => by
    rw [hfin_eq, getMem_setPC']; simp only [MachineState.getMem, hs7_mem]
  have hfin_mem_out : ∀ w : Word,
      (∀ k < 4, w ≠ BitVec.ofNat 64 (Lptr + 8 * k)) →
      (∀ k < 4, w ≠ BitVec.ofNat 64 (Rptr + 8 * k)) →
      (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpA + 64 ≤ w.toNat) →
      w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
      w ≠ BitVec.ofNat 64 (scratchState + offSavedR) →
      fin.getMem w = s.getMem w := by
    intro w hL hR hAB hSL hSR
    rw [hfin_mem_s6 w, hs6_mem_s3 w hL hR]
    have hnotB : w.toNat < scratchState + offTmpB ∨ scratchState + offTmpB + 32 ≤ w.toNat := by
      unfold offTmpA at hAB; unfold offTmpB; omega
    have hnotA : ∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offTmpA + 8 * k) := by
      intro k hk heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpA; omega)] at ht
      omega
    rw [hs3_post.mem_pres w hnotB, hs2_eq, getMem_setPC', getMem_setReg', hs1_mem_out w hnotA hSL hSR]
  have hfin_reg : ∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
      reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 →
      reg ≠ .x17 → reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
      fin.getReg reg = s.getReg reg := by
    intro reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31
    rw [hfin_eq, getReg_setPC']
    have h7r : s7.getReg reg = s6.getReg reg := by
      simp only [hs7_def, bfeXTailPreInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h10, not_false_eq_true]
    have h6r : s6.getReg reg = s5.getReg reg := by
      rw [hs6_def]; simp only [getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, h6, h7, not_false_eq_true]
    have h5r : s5.getReg reg = s4.getReg reg := by
      rw [hs5_def]; simp only [getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, h6, h7, not_false_eq_true]
    have h4r : s4.getReg reg = s3.getReg reg := by
      simp only [hs4_def, bfePostMulInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h7, h10, h11, not_false_eq_true]
    rw [h7r, h6r, h5r, h4r,
        hs3_post.reg_pres reg h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
        hs2_eq, getReg_setPC', getReg_setReg_ne' _ _ h1,
        hs1_reg reg h6 h7 h10 h11 h12]
  have hfin_L : readDigest fin Lptr = ((⟨readDigest s Lptr⟩ : GF256) + bfTwiddle j x * ⟨readDigest s Rptr⟩).bits := by
    rw [readDigest_congr fin s6 _ (fun k _ => hfin_mem_s6 _)]
    have h65 : readDigest s6 Lptr = readDigest s5 Lptr := by
      apply readDigest_congr; intro k hk
      rw [hs6_def]; simp only [getMem_setPC', getMem_setReg', Nat.add_zero]
      exact setDigestWords_getMem_outside _ _ _ _ (fun l hl =>
        bv_ofNat_ne_of_ne (by unfold Lptr scratchC0; omega) (by unfold Rptr scratchC0; omega) (by unfold Lptr Rptr; omega))
    rw [h65, hs5_L]
  have hfin_R : readDigest fin Rptr =
      (((⟨readDigest s Lptr⟩ : GF256) + bfTwiddle j x * ⟨readDigest s Rptr⟩) + ⟨readDigest s Rptr⟩).bits := by
    rw [readDigest_congr fin s6 _ (fun k _ => hfin_mem_s6 _)]
    have hm : readDigest s6 Rptr =
        readDigest (setDigestWords s5 Rptr (readDigest s5 Lptr ^^^ readDigest s5 Rptr)) Rptr :=
      readDigest_congr _ _ _ (fun k _ => by rw [hs6_def]; simp only [getMem_setPC', getMem_setReg', Nat.add_zero])
    rw [hm, readDigest_setDigestWords_eq _ _ _ (by unfold Rptr scratchC0; omega), hs5_L, hs5_R]
    exact (GF256.add_bits _ _).symm
  have hfin_tw : HasTwiddles image fin := by
    refine ⟨by rw [hfin_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), htw.1], fun k hk => ?_⟩
    rw [hfin_mem_out _
      (fun l hl => bv_ofNat_ne_of_ne (by omega) (by unfold Lptr scratchC0; omega) (by unfold Lptr scratchC0 scratchState at *; omega))
      (fun l hl => bv_ofNat_ne_of_ne (by omega) (by unfold Rptr scratchC0; omega) (by unfold Rptr scratchC0 scratchState at *; omega))
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold scratchState offTmpA at *; omega)
      (bv_ofNat_ne_of_ne (by omega) (by unfold scratchState offSavedL; omega) (by unfold scratchState offSavedL at *; omega))
      (bv_ofNat_ne_of_ne (by omega) (by unfold scratchState offSavedR; omega) (by unfold scratchState offSavedR at *; omega))]
    exact htw.2 k hk
  refine ⟨fin, by rw [hfin_eq, setPC_pc'], by rw [hfin_eq, getReg_setPC', hs7_x10],
          hfin_L, hfin_R, hfin_tw, hfin_reg, hfin_mem_out, ?_⟩
  change execute image 3 s3 allowCoins = pure ⟨.unfinished, s4, 3, 0⟩ at hpm
  change execute image 2 s6 allowCoins = pure ⟨.unfinished, s7, 2, 0⟩ at hxt
  rw [show (6500 : Nat) = 27 + (1 + (gfMulStepCount + (3 + (16 + (16 + (2 + 1)))))) by
        unfold gfMulStepCount; omega,
      execute_compose_pure h27, execute_compose_pure hjal, ← hs2_def]
  simp only [instructionCycles, bfeJalGfMulInstr]
  rw [execute_compose_pure hs3_ex, execute_compose_pure hpm, execute_compose_pure hxor0,
      execute_compose_pure hxor1, execute_compose_pure hxt, hbne, ← hfin_def]
  simp only [pure_bind, Execution.charge, instructionCycles, bfeXBneInstr]

/-- Inner `x` loop for one butterfly block (`rem` remaining indices starting at `x`, `x + rem = half`). -/
private theorem execute_bfeX_loop (image : Image) (libBase j blk : Nat)
    (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (hdbA : dataBase image % 8 = 0) (hdbB : dataBase image + 480 ≤ MEMORY_BYTES)
    (hdbDisj : scratchState + 2048 ≤ dataBase image)
    (hj : j < 4) (hblk : blk < 2 ^ j) (y : Fin 16 → GF256) :
    let half := bfCodeLen (j + 1)
    let base := blk * bfCodeLen j
    ∀ (rem x : Nat) (_hpos : 0 < rem) (hsum : x + rem = half) (s : MachineState),
      HasTwiddles image s →
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 135)) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x23 = BitVec.ofNat 64 half →
      s.getReg .x20 = BitVec.ofNat 64 base →
      s.getReg .x10 = BitVec.ofNat 64 x →
      (∀ t (ht : t < x),
        readDigest s (scratchC0 + 32 * (base + t)) =
          (bfEncode j (sliceMsg j blk (by omega) hblk y) ⟨t, by have := bfCodeLen_succ j hj; omega⟩).bits ∧
        readDigest s (scratchC0 + 32 * (base + t + half)) =
          (bfEncode j (sliceMsg j blk (by omega) hblk y) ⟨t + half, by have := bfCodeLen_succ j hj; omega⟩).bits) →
      (∀ t (ht : x ≤ t) (ht2 : t < half),
        readDigest s (scratchC0 + 32 * (base + t)) =
          (bfEncode (j + 1) (sliceMsg (j + 1) (2 * blk) (by omega) (by rw [pow_succ']; omega) y) ⟨t, ht2⟩).bits ∧
        readDigest s (scratchC0 + 32 * (base + t + half)) =
          (bfEncode (j + 1) (sliceMsg (j + 1) (2 * blk + 1) (by omega) (by rw [pow_succ']; omega) y) ⟨t, ht2⟩).bits) →
      ∃ fin : MachineState,
        fin.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 201)) ∧
        (∀ off (hoff : off < bfCodeLen j),
          readDigest fin (scratchC0 + 32 * (base + off)) =
            (bfEncode j (sliceMsg j blk (by omega) hblk y) ⟨off, hoff⟩).bits) ∧
        HasTwiddles image fin ∧
        (∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
          reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 →
          reg ≠ .x17 → reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
          fin.getReg reg = s.getReg reg) ∧
        (∀ w : Word,
          (∀ off < bfCodeLen j, ∀ k < 4, w ≠ BitVec.ofNat 64 (scratchC0 + 32 * (base + off) + 8 * k)) →
          (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpA + 64 ≤ w.toNat) →
          w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
          w ≠ BitVec.ofNat 64 (scratchState + offSavedR) →
          fin.getMem w = s.getMem w) ∧
        execute image (rem * 6500) s allowCoins = pure ⟨.unfinished, fin, rem * 6500, 0⟩ := by
  dsimp only
  set half := bfCodeLen (j + 1)
  set base := blk * bfCodeLen j
  have h2h : bfCodeLen j = 2 * half := bfCodeLen_succ j hj
  have hbase_le : base + 2 * half ≤ 64 := by
    have hpow : 2 ^ j * bfCodeLen j = 64 := by
      unfold bfCodeLen
      have : 2 ^ j * (4 * 2 ^ (4 - j)) = 4 * (2 ^ j * 2 ^ (4 - j)) := by ring
      rw [this, ← pow_add, show j + (4 - j) = 4 by omega]; decide
    unfold base; nlinarith
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ r ih =>
    intro x _ hsum s htw hpc hx3 hx23 hx20 hx10 hdone htodo
    have hstep := execute_bfeButterfly_step image libBase j base x s allowCoins hlib
      hdbA hdbB hdbDisj hj hbase_le (by omega) htw hpc hx3 hx23 hx20 hx10
    rcases hstep with ⟨s1, hs1_pc, hs1_x10, hs1_L, hs1_R, hs1_tw, hs1_reg, hs1_mem, hs1_ex⟩
    -- Identify L' and R' with bfEncode j
    have hx_todo := htodo x (by omega) (by omega)
    have hL'_eq : readDigest s1 (scratchC0 + 32 * (base + x)) =
        (bfEncode j (sliceMsg j blk (by omega) hblk y) ⟨x, by rw [h2h]; omega⟩).bits := by
      rw [hs1_L, hx_todo.1, hx_todo.2]
      rw [bfEncode_step_lo hj (sliceMsg j blk (by omega) hblk y) ⟨x, by rw [h2h]; omega⟩ (by dsimp; omega)]
      rw [splitHalfL_sliceMsg, splitHalfR_sliceMsg]
    have hR'_eq : readDigest s1 (scratchC0 + 32 * (base + x + half)) =
        (bfEncode j (sliceMsg j blk (by omega) hblk y) ⟨x + half, by rw [h2h]; omega⟩).bits := by
      rw [hs1_R, hx_todo.1, hx_todo.2]
      rw [bfEncode_step_hi hj (sliceMsg j blk (by omega) hblk y) ⟨x + half, by rw [h2h]; omega⟩
            (by dsimp [half]; omega) (by dsimp [half]; omega)]
      simp only [half, Nat.add_sub_cancel, splitHalfL_sliceMsg, splitHalfR_sliceMsg]
    have hdone1 : ∀ t (ht : t < x + 1),
        readDigest s1 (scratchC0 + 32 * (base + t)) =
          (bfEncode j (sliceMsg j blk (by omega) hblk y) ⟨t, by omega⟩).bits ∧
        readDigest s1 (scratchC0 + 32 * (base + t + half)) =
          (bfEncode j (sliceMsg j blk (by omega) hblk y) ⟨t + half, by omega⟩).bits := by
      intro t ht
      by_cases htx : t = x
      · subst htx; exact ⟨hL'_eq, hR'_eq⟩
      · have hlt : t < x := by omega
        constructor
        · rw [readDigest_congr s1 s _ (fun k hk => hs1_mem _
            (fun l hl => bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega))
            (fun l hl => bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega))
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchC0; omega)]; unfold scratchC0 scratchState offTmpA; omega)
            (bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchState offSavedL; omega) (by unfold scratchC0 scratchState offSavedL; omega))
            (bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchState offSavedR; omega) (by unfold scratchC0 scratchState offSavedR; omega)))]
          exact (hdone t hlt).1
        · rw [readDigest_congr s1 s _ (fun k hk => hs1_mem _
            (fun l hl => bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega))
            (fun l hl => bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega))
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchC0; omega)]; unfold scratchC0 scratchState offTmpA; omega)
            (bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchState offSavedL; omega) (by unfold scratchC0 scratchState offSavedL; omega))
            (bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchState offSavedR; omega) (by unfold scratchC0 scratchState offSavedR; omega)))]
          exact (hdone t hlt).2
    cases r with
    | zero =>
      have hxh : x + 1 = half := by omega
      rw [if_pos hxh] at hs1_pc
      refine ⟨s1, hs1_pc, ?_, hs1_tw, hs1_reg, ?_, by simpa [Nat.one_mul] using hs1_ex⟩
      · intro off hoff
        by_cases hlo : off < half
        · exact (hdone1 off (by omega)).1
        · have heq : base + off = base + (off - half) + half := by omega
          have hidx : (⟨off, hoff⟩ : Fin (bfCodeLen j)) = ⟨(off - half) + half, by omega⟩ := by
            ext; dsimp; omega
          rw [heq, hidx]
          exact (hdone1 (off - half) (by omega)).2
      · intro w hw hAB hSL hSR
        exact hs1_mem w (fun k hk => hw x (by rw [h2h]; omega) k hk)
          (fun k hk => by simpa [Nat.add_assoc] using hw (x + half) (by rw [h2h]; omega) k hk) hAB hSL hSR
    | succ r' =>
      have hxh : x + 1 ≠ half := by omega
      rw [if_neg hxh] at hs1_pc
      have htodo1 : ∀ t (ht : x + 1 ≤ t) (ht2 : t < half),
          readDigest s1 (scratchC0 + 32 * (base + t)) =
            (bfEncode (j + 1) (sliceMsg (j + 1) (2 * blk) (by omega) (by rw [pow_succ']; omega) y) ⟨t, ht2⟩).bits ∧
          readDigest s1 (scratchC0 + 32 * (base + t + half)) =
            (bfEncode (j + 1) (sliceMsg (j + 1) (2 * blk + 1) (by omega) (by rw [pow_succ']; omega) y) ⟨t, ht2⟩).bits := by
        intro t ht ht2
        constructor
        · rw [readDigest_congr s1 s _ (fun k hk => hs1_mem _
            (fun l hl => bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega))
            (fun l hl => bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega))
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchC0; omega)]; unfold scratchC0 scratchState offTmpA; omega)
            (bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchState offSavedL; omega) (by unfold scratchC0 scratchState offSavedL; omega))
            (bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchState offSavedR; omega) (by unfold scratchC0 scratchState offSavedR; omega)))]
          exact (htodo t (by omega) ht2).1
        · rw [readDigest_congr s1 s _ (fun k hk => hs1_mem _
            (fun l hl => bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega))
            (fun l hl => bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega))
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchC0; omega)]; unfold scratchC0 scratchState offTmpA; omega)
            (bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchState offSavedL; omega) (by unfold scratchC0 scratchState offSavedL; omega))
            (bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchState offSavedR; omega) (by unfold scratchC0 scratchState offSavedR; omega)))]
          exact (htodo t (by omega) ht2).2
      have ih' := ih (x + 1) (by omega) (by omega) s1 hs1_tw hs1_pc
        (by rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
        (by rw [hs1_reg .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx23])
        (by rw [hs1_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx20])
        hs1_x10 hdone1 htodo1
      rcases ih' with ⟨fin, hfin_pc, hfin_c, hfin_tw, hfin_reg, hfin_mem, hfin_ex⟩
      refine ⟨fin, hfin_pc, hfin_c, hfin_tw, ?_, ?_, ?_⟩
      · intro reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31
        rw [hfin_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
            hs1_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31]
      · intro w hw hAB hSL hSR
        rw [hfin_mem w hw hAB hSL hSR,
            hs1_mem w (fun k hk => hw x (by rw [h2h]; omega) k hk)
              (fun k hk => by simpa [Nat.add_assoc] using hw (x + half) (by rw [h2h]; omega) k hk) hAB hSL hSR]
      · rw [show (r' + 2) * 6500 = 6500 + (r' + 1) * 6500 by omega,
            execute_compose_pure hs1_ex, hfin_ex]
        simp only [pure_bind, Execution.charge]

/-- Block loop for level `j < 4` (`rem` remaining blocks starting at `blk`, `blk + rem = 2^j`).
Each block takes `5 + half * 6500` steps. -/
private theorem execute_bfeBlk_loop (image : Image) (libBase j : Nat)
    (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (hdbA : dataBase image % 8 = 0) (hdbB : dataBase image + 480 ≤ MEMORY_BYTES)
    (hdbDisj : scratchState + 2048 ≤ dataBase image)
    (hj : j < 4) (y : Fin 16 → GF256) :
    let half := bfCodeLen (j + 1)
    let blkSteps := 5 + half * 6500
    ∀ (rem blk : Nat) (_hpos : 0 < rem) (hsum : blk + rem = 2 ^ j) (s : MachineState),
      HasTwiddles image s →
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 134)) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x23 = BitVec.ofNat 64 half →
      s.getReg .x20 = BitVec.ofNat 64 (blk * bfCodeLen j) →
      (∀ b (hb : b < blk), ∀ off (hoff : off < bfCodeLen j),
        readDigest s (scratchC0 + 32 * (b * bfCodeLen j + off)) =
          (bfEncode j (sliceMsg j b (by omega) (by omega) y) ⟨off, hoff⟩).bits) →
      (∀ b (hb1 : blk ≤ b) (hb2 : b < 2 ^ j), ∀ off (hoff : off < half),
        readDigest s (scratchC0 + 32 * (b * bfCodeLen j + off)) =
          (bfEncode (j + 1) (sliceMsg (j + 1) (2 * b) (by omega) (by rw [pow_succ']; omega) y) ⟨off, hoff⟩).bits ∧
        readDigest s (scratchC0 + 32 * (b * bfCodeLen j + off + half)) =
          (bfEncode (j + 1) (sliceMsg (j + 1) (2 * b + 1) (by omega) (by rw [pow_succ']; omega) y) ⟨off, hoff⟩).bits) →
      ∃ fin : MachineState,
        fin.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 205)) ∧
        (∀ b (hb : b < 2 ^ j), ∀ off (hoff : off < bfCodeLen j),
          readDigest fin (scratchC0 + 32 * (b * bfCodeLen j + off)) =
            (bfEncode j (sliceMsg j b (by omega) hb y) ⟨off, hoff⟩).bits) ∧
        HasTwiddles image fin ∧
        (∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
          reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 →
          reg ≠ .x17 → reg ≠ .x20 → reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
          fin.getReg reg = s.getReg reg) ∧
        (∀ w : Word,
          (w.toNat < scratchC0 ∨ scratchC0 + 2048 ≤ w.toNat) →
          (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpA + 64 ≤ w.toNat) →
          w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
          w ≠ BitVec.ofNat 64 (scratchState + offSavedR) →
          fin.getMem w = s.getMem w) ∧
        execute image (rem * blkSteps) s allowCoins = pure ⟨.unfinished, fin, rem * blkSteps, 0⟩ := by
  dsimp only
  set half := bfCodeLen (j + 1)
  set blkSteps := 5 + half * 6500
  have h2h : bfCodeLen j = 2 * half := bfCodeLen_succ j hj
  have hhalf_pos : 0 < half := by
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj4 with rfl | rfl | rfl | rfl <;> change 0 < bfCodeLen _ <;> decide
  have hpow64 : 2 ^ j * bfCodeLen j = 64 := by
    unfold bfCodeLen
    have : 2 ^ j * (4 * 2 ^ (4 - j)) = 4 * (2 ^ j * 2 ^ (4 - j)) := by ring
    rw [this, ← pow_add, show j + (4 - j) = 4 by omega]; decide
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hxinit_sl : HasSlice image (libBase + 134) [bfeXInitInstr] :=
    hasSlice_bfe hlib 47 _ (by decide) bfe_sl_xinit
  have hbt_sl : HasSlice image (libBase + 201) bfeBlkTailPreInstrs :=
    hasSlice_bfe hlib 114 _ (by decide) bfe_sl_blktailpre
  have hbbne_sl : HasSlice image (libBase + 204) [bfeBlkBneInstr] :=
    hasSlice_bfe hlib 117 _ (by decide) bfe_sl_blkbne
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ r ih =>
    intro blk _ hsum s htw hpc hx3 hx23 hx20 hdone htodo
    -- 1. xInit: ADDI x10 x0 0 (1 step)
    have hfetch_xi : fetch image s = some (.base bfeXInitInstr) :=
      fetch_of_hasSlice hxinit_sl s 0 (by decide) hpc
    have hxi := execute_step_base image s allowCoins bfeXInitInstr hfetch_xi rfl rfl
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = execInstrBr s bfeXInitInstr := ⟨_, rfl⟩
    have hs1_eq : s1 = (s.setReg .x10 0#64).setPC (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 135))) := by
      rw [hs1_def]; simp only [bfeXInitInstr, execInstrBr, getReg_x0',
        signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add, hpc, pc_add_four]
    have hs1_tw : HasTwiddles image s1 :=
      ⟨by rw [hs1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), htw.1],
       fun k hk => by rw [hs1_eq, getMem_setPC', getMem_setReg']; exact htw.2 k hk⟩
    -- 2. execute_bfeX_loop (half * 6500 steps)
    have hxl := execute_bfeX_loop image libBase j blk allowCoins hlib hdbA hdbB hdbDisj hj
      (by omega) y half 0 hhalf_pos (by omega) s1 hs1_tw
      (by rw [hs1_eq, setPC_pc'])
      (by rw [hs1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hx3])
      (by rw [hs1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hx23])
      (by rw [hs1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hx20])
      (by rw [hs1_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true])
      (fun _ ht => by omega)
      (fun t _ ht2 => by
        rw [readDigest_congr s1 s _ (fun _ _ => by rw [hs1_eq, getMem_setPC', getMem_setReg']),
            readDigest_congr s1 s _ (fun _ _ => by rw [hs1_eq, getMem_setPC', getMem_setReg'])]
        exact htodo blk (by omega) (by omega) t ht2)
    rcases hxl with ⟨s2, hs2_pc, hs2_c, hs2_tw, hs2_reg, hs2_mem, hs2_ex⟩
    -- 3. Block tail (3 linear + 1 BNE = 4 steps)
    have hbt := execute_linear_block image (libBase + 201) bfeBlkTailPreInstrs s2 allowCoins hbt_sl
      hs2_pc bfeBlkTailPre_lin (by
        intro k hk; have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by simp [bfeBlkTailPreInstrs] at hk; omega
        rcases hk3 with rfl | rfl | rfl <;> rfl)
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = bfeBlkTailPreInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
    rw [← hs3_def] at hbt
    have hs2_x23 : s2.getReg .x23 = BitVec.ofNat 64 half := by
      rw [hs2_reg .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hx23]
    have hs2_x20 : s2.getReg .x20 = BitVec.ofNat 64 (blk * bfCodeLen j) := by
      rw [hs2_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hx20]
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 204)) := by
      simp only [hs3_def, bfeBlkTailPreInstrs, List.foldl, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
    have hs3_x20 : s3.getReg .x20 = BitVec.ofNat 64 ((blk + 1) * bfCodeLen j) := by
      simp only [hs3_def, bfeBlkTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x23, hs2_x20]
      change BitVec.ofNat 64 (blk * bfCodeLen j) + (BitVec.ofNat 64 half <<< 1) = _
      rw [bv_ofNat_shl, ← BitVec.ofNat_add]; congr 1
      have : half * 2 ^ 1 = bfCodeLen j := by rw [h2h]; ring
      rw [this]; ring
    have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 64 := by
      simp only [hs3_def, bfeBlkTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true, signExtend12_ofNat_lt 64 (by omega), BitVec.zero_add]
    have hs3_mem : s3.mem = s2.mem := by
      simp only [hs3_def, bfeBlkTailPreInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
    have hfetch_bb : fetch image s3 = some (.base bfeBlkBneInstr) :=
      fetch_of_hasSlice hbbne_sl s3 0 (by decide) hs3_pc
    have hbb := execute_step_base image s3 allowCoins bfeBlkBneInstr hfetch_bb rfl rfl
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = execInstrBr s3 bfeBlkBneInstr := ⟨_, rfl⟩
    have hs4_eq : s4 = s3.setPC (BitVec.ofNat 64 (0x1000 + 4 *
        (if (blk + 1) * bfCodeLen j = 64 then libBase + 205 else libBase + 134))) := by
      rw [hs4_def]
      by_cases h64 : (blk + 1) * bfCodeLen j = 64
      · simp only [bfeBlkBneInstr, execInstrBr, hs3_x20, hs3_x6, h64, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, hs3_pc, pc_add_four]
      · have hne : BitVec.ofNat 64 ((blk + 1) * bfCodeLen j) ≠ BitVec.ofNat 64 64 := by
          have hle : (blk + 1) * bfCodeLen j ≤ 64 := by nlinarith
          exact bv_ofNat_ne_of_ne (by omega) (by decide) h64
        simp only [bfeBlkBneInstr, execInstrBr, hs3_x20, hs3_x6, bne_iff_ne, ne_eq, hne,
          not_false_eq_true, ↓reduceIte, h64, hs3_pc, se13_blkbne]
        rw [pc_sub_4k (libBase + 204) 70 (by omega)]
        congr 2
    have hs4_mem_s2 : ∀ w, s4.getMem w = s2.getMem w := fun w => by
      rw [hs4_eq, getMem_setPC']; simp only [MachineState.getMem, hs3_mem]
    have hs4_mem_out : ∀ w : Word,
        (∀ off < bfCodeLen j, ∀ k < 4, w ≠ BitVec.ofNat 64 (scratchC0 + 32 * (blk * bfCodeLen j + off) + 8 * k)) →
        (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpA + 64 ≤ w.toNat) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedR) →
        s4.getMem w = s.getMem w := by
      intro w hw hAB hSL hSR
      rw [hs4_mem_s2 w, hs2_mem w hw hAB hSL hSR, hs1_eq, getMem_setPC', getMem_setReg']
    have hs4_reg : ∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 →
        reg ≠ .x17 → reg ≠ .x20 → reg ≠ .x22 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        s4.getReg reg = s.getReg reg := by
      intro reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31
      rw [hs4_eq, getReg_setPC']
      have h3r : s3.getReg reg = s2.getReg reg := by
        simp only [hs3_def, bfeBlkTailPreInstrs, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_ne', ne_eq, h6, h20, not_false_eq_true]
      rw [h3r, hs2_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
          hs1_eq, getReg_setPC', getReg_setReg_ne' _ _ h10]
    have hs4_tw : HasTwiddles image s4 :=
      ⟨by rw [hs4_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), htw.1],
       fun k hk => by rw [hs4_mem_s2]; exact hs2_tw.2 k hk⟩
    have hs4_ex : execute image blkSteps s allowCoins = pure ⟨.unfinished, s4, blkSteps, 0⟩ := by
      change execute image 3 s2 allowCoins = pure ⟨.unfinished, s3, 3, 0⟩ at hbt
      rw [show blkSteps = 1 + (half * 6500 + (3 + 1)) by unfold blkSteps; omega,
          execute_compose_pure hxi, ← hs1_def]
      simp only [instructionCycles, bfeXInitInstr]
      rw [execute_compose_pure hs2_ex, execute_compose_pure hbt, hbb, ← hs4_def]
      simp only [pure_bind, Execution.charge, instructionCycles, bfeBlkBneInstr]
    have hdone1 : ∀ b (hb : b < blk + 1), ∀ off (hoff : off < bfCodeLen j),
        readDigest s4 (scratchC0 + 32 * (b * bfCodeLen j + off)) =
          (bfEncode j (sliceMsg j b (by omega) (by omega) y) ⟨off, hoff⟩).bits := by
      intro b hb off hoff
      by_cases hbb : b = blk
      · subst hbb
        rw [readDigest_congr s4 s2 _ (fun _ _ => hs4_mem_s2 _)]
        exact hs2_c off hoff
      · have hlt : b < blk := by omega
        have hdisj : ∀ off' < bfCodeLen j, ∀ k' < 4, ∀ k < 4,
            BitVec.ofNat 64 (scratchC0 + 32 * (b * bfCodeLen j + off) + 8 * k) ≠
            BitVec.ofNat 64 (scratchC0 + 32 * (blk * bfCodeLen j + off') + 8 * k') := by
          intro off' hoff' k' hk' k hk
          have hne_idx : b * bfCodeLen j + off ≠ blk * bfCodeLen j + off' := by nlinarith
          have hb_bound : b * bfCodeLen j + off < 64 := by nlinarith
          have hblk_bound : blk * bfCodeLen j + off' < 64 := by nlinarith
          exact bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega)
        rw [readDigest_congr s4 s _ (fun k hk => hs4_mem_out _
          (fun off' hoff' k' hk' => hdisj off' hoff' k' hk' k hk)
          (by have hb_bound : b * bfCodeLen j + off < 64 := by nlinarith
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchC0; omega)]
              unfold scratchC0 scratchState offTmpA; omega)
          (by have hb_bound : b * bfCodeLen j + off < 64 := by nlinarith
              exact bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchState offSavedL; omega) (by unfold scratchC0 scratchState offSavedL; omega))
          (by have hb_bound : b * bfCodeLen j + off < 64 := by nlinarith
              exact bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchState offSavedR; omega) (by unfold scratchC0 scratchState offSavedR; omega)))]
        exact hdone b hlt off hoff
    have hs4_mem_rng : ∀ w : Word,
        (w.toNat < scratchC0 ∨ scratchC0 + 2048 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpA + 64 ≤ w.toNat) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedR) →
        s4.getMem w = s.getMem w := by
      intro w hwC hAB hSL hSR
      apply hs4_mem_out w _ hAB hSL hSR
      intro off hoff k hk heq
      have hbd : blk * bfCodeLen j + off < 64 := by nlinarith
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchC0; omega)] at ht
      omega
    cases r with
    | zero =>
      have h64 : (blk + 1) * bfCodeLen j = 64 := by
        rw [show blk + 1 = 2 ^ j by omega]; exact hpow64
      rw [if_pos h64] at hs4_eq
      refine ⟨s4, by rw [hs4_eq, setPC_pc'], fun b hb off hoff => hdone1 b (by omega) off hoff,
              hs4_tw, hs4_reg, hs4_mem_rng, by simpa [Nat.one_mul] using hs4_ex⟩
    | succ r' =>
      have hne64 : (blk + 1) * bfCodeLen j ≠ 64 := by
        have hlt : blk + 1 < 2 ^ j := by omega
        have hpos_cl : 0 < bfCodeLen j := by omega
        nlinarith
      rw [if_neg hne64] at hs4_eq
      have htodo1 : ∀ b (hb1 : blk + 1 ≤ b) (hb2 : b < 2 ^ j), ∀ off (hoff : off < half),
          readDigest s4 (scratchC0 + 32 * (b * bfCodeLen j + off)) =
            (bfEncode (j + 1) (sliceMsg (j + 1) (2 * b) (by omega) (by rw [pow_succ']; omega) y) ⟨off, hoff⟩).bits ∧
          readDigest s4 (scratchC0 + 32 * (b * bfCodeLen j + off + half)) =
            (bfEncode (j + 1) (sliceMsg (j + 1) (2 * b + 1) (by omega) (by rw [pow_succ']; omega) y) ⟨off, hoff⟩).bits := by
        intro b hb1 hb2 off hoff
        have hdisj : ∀ (idx : Nat), b * bfCodeLen j ≤ idx → idx < (b + 1) * bfCodeLen j →
            readDigest s4 (scratchC0 + 32 * idx) = readDigest s (scratchC0 + 32 * idx) := by
          intro idx hi1 hi2
          have hb1_le : (b + 1) * bfCodeLen j ≤ 64 := by
            rw [← hpow64]; exact Nat.mul_le_mul_right _ hb2
          have hblk1_le : (blk + 1) * bfCodeLen j ≤ b * bfCodeLen j :=
            Nat.mul_le_mul_right _ hb1
          have hblk_step : (blk + 1) * bfCodeLen j = blk * bfCodeLen j + bfCodeLen j := by ring
          have hi64 : idx < 64 := by omega
          apply readDigest_congr; intro k hk
          apply hs4_mem_out _
          · intro off' hoff' k' hk'
            have hblk64 : blk * bfCodeLen j + off' < 64 := by omega
            have hne_i : idx ≠ blk * bfCodeLen j + off' := by omega
            exact bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchC0; omega) (by omega)
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchC0; omega)]
            unfold scratchC0 scratchState offTmpA; omega
          · exact bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchState offSavedL; omega) (by unfold scratchC0 scratchState offSavedL; omega)
          · exact bv_ofNat_ne_of_ne (by unfold scratchC0; omega) (by unfold scratchState offSavedR; omega) (by unfold scratchC0 scratchState offSavedR; omega)
        have hb_step : (b + 1) * bfCodeLen j = b * bfCodeLen j + bfCodeLen j := by ring
        constructor
        · rw [hdisj (b * bfCodeLen j + off) (by omega) (by rw [hb_step, h2h]; omega)]
          exact (htodo b (by omega) hb2 off hoff).1
        · rw [hdisj (b * bfCodeLen j + off + half) (by omega) (by rw [hb_step, h2h]; omega)]
          exact (htodo b (by omega) hb2 off hoff).2
      have ih' := ih (blk + 1) (by omega) (by omega) s4 hs4_tw
        (by rw [hs4_eq, setPC_pc'])
        (by rw [hs4_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
        (by rw [hs4_reg .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide), hx23])
        (by rw [hs4_eq, getReg_setPC', hs3_x20])
        hdone1 htodo1
      rcases ih' with ⟨fin, hfin_pc, hfin_c, hfin_tw, hfin_reg, hfin_mem, hfin_ex⟩
      refine ⟨fin, hfin_pc, hfin_c, hfin_tw, ?_, ?_, ?_⟩
      · intro reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31
        rw [hfin_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31,
            hs4_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31]
      · intro w hwC hAB hSL hSR
        rw [hfin_mem w hwC hAB hSL hSR, hs4_mem_rng w hwC hAB hSL hSR]
      · rw [show (r' + 2) * blkSteps = blkSteps + (r' + 1) * blkSteps by ring,
            execute_compose_pure hs4_ex, hfin_ex]
        simp only [pure_bind, Execution.charge]

/-- Execute one butterfly level `j ∈ {3, 2, 1, 0}` (`half = bfCodeLen (j + 1)`):
takes `4 + 2^j * (5 + half * 6500)` steps. -/
private theorem execute_bfeLvl_step (image : Image) (libBase j : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (hdbA : dataBase image % 8 = 0) (hdbB : dataBase image + 480 ≤ MEMORY_BYTES)
    (hdbDisj : scratchState + 2048 ≤ dataBase image)
    (hj : j < 4) (y : Fin 16 → GF256)
    (htw : HasTwiddles image s)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 133)))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (bfCodeLen (j + 1)))
    (hinv : ∀ b (hb : b < 2 ^ (j + 1)), ∀ off (hoff : off < bfCodeLen (j + 1)),
      readDigest s (scratchC0 + 32 * (b * bfCodeLen (j + 1) + off)) =
        (bfEncode (j + 1) (sliceMsg (j + 1) b (by omega) hb y) ⟨off, hoff⟩).bits) :
    let lvlSteps := 4 + 2 ^ j * (5 + bfCodeLen (j + 1) * 6500)
    ∃ fin : MachineState,
      fin.pc = BitVec.ofNat 64 (0x1000 + 4 * (if j = 0 then libBase + 208 else libBase + 133)) ∧
      fin.getReg .x23 = BitVec.ofNat 64 (2 * bfCodeLen (j + 1)) ∧
      (∀ b (hb : b < 2 ^ j), ∀ off (hoff : off < bfCodeLen j),
        readDigest fin (scratchC0 + 32 * (b * bfCodeLen j + off)) =
          (bfEncode j (sliceMsg j b (by omega) hb y) ⟨off, hoff⟩).bits) ∧
      HasTwiddles image fin ∧
      (∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 →
        reg ≠ .x17 → reg ≠ .x20 → reg ≠ .x22 → reg ≠ .x23 → reg ≠ .x28 → reg ≠ .x29 →
        reg ≠ .x30 → reg ≠ .x31 → fin.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (w.toNat < scratchC0 ∨ scratchC0 + 2048 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpA + 64 ≤ w.toNat) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedR) →
        fin.getMem w = s.getMem w) ∧
      execute image lvlSteps s allowCoins = pure ⟨.unfinished, fin, lvlSteps, 0⟩ := by
  dsimp only
  set half := bfCodeLen (j + 1)
  have h2h : bfCodeLen j = 2 * half := bfCodeLen_succ j hj
  have hbi_sl : HasSlice image (libBase + 133) [bfeBlkInitInstr] :=
    hasSlice_bfe hlib 46 _ (by decide) bfe_sl_blkinit
  have hlt_sl : HasSlice image (libBase + 205) bfeLvlTailPreInstrs :=
    hasSlice_bfe hlib 118 _ (by decide) bfe_sl_lvltailpre
  have hlb_sl : HasSlice image (libBase + 207) [bfeLvlBneInstr] :=
    hasSlice_bfe hlib 120 _ (by decide) bfe_sl_lvlbne
  -- 1. ADDI x20 x0 0 (1 step)
  have hfetch_bi : fetch image s = some (.base bfeBlkInitInstr) :=
    fetch_of_hasSlice hbi_sl s 0 (by decide) hpc
  have hbi := execute_step_base image s allowCoins bfeBlkInitInstr hfetch_bi rfl rfl
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = execInstrBr s bfeBlkInitInstr := ⟨_, rfl⟩
  have hs1_eq : s1 = (s.setReg .x20 0#64).setPC (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 134))) := by
    rw [hs1_def]; simp only [bfeBlkInitInstr, execInstrBr, getReg_x0',
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add, hpc, pc_add_four]
  have hs1_tw : HasTwiddles image s1 :=
    ⟨by rw [hs1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), htw.1],
     fun k hk => by rw [hs1_eq, getMem_setPC', getMem_setReg']; exact htw.2 k hk⟩
  -- 2. Block loop
  have hbl := execute_bfeBlk_loop image libBase j allowCoins hlib hdbA hdbB hdbDisj hj y
    (2 ^ j) 0 (Nat.pos_of_ne_zero (by positivity)) (by omega) s1 hs1_tw
    (by rw [hs1_eq, setPC_pc'])
    (by rw [hs1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hx3])
    (by rw [hs1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hx23])
    (by rw [hs1_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true, Nat.zero_mul])
    (fun _ hb => by omega)
    (fun b _ hb2 off hoff => by
      have heq0 : b * bfCodeLen j + off = (2 * b) * half + off := by rw [h2h]; ring
      have heq1 : b * bfCodeLen j + off + half = (2 * b + 1) * half + off := by rw [h2h]; ring
      constructor
      · rw [readDigest_congr s1 s _ (fun _ _ => by rw [hs1_eq, getMem_setPC', getMem_setReg']), heq0]
        exact hinv (2 * b) (by rw [pow_succ']; omega) off hoff
      · rw [readDigest_congr s1 s _ (fun _ _ => by rw [hs1_eq, getMem_setPC', getMem_setReg']), heq1]
        exact hinv (2 * b + 1) (by rw [pow_succ']; omega) off hoff)
  rcases hbl with ⟨s2, hs2_pc, hs2_c, hs2_tw, hs2_reg, hs2_mem, hs2_ex⟩
  -- 3. Level tail: SLLI x23 x23 1; ADDI x6 x0 64; BNE x23 x6 (-296) (3 steps)
  have hlt := execute_linear_block image (libBase + 205) bfeLvlTailPreInstrs s2 allowCoins hlt_sl
    hs2_pc bfeLvlTailPre_lin (by intro k hk; have : k = 0 ∨ k = 1 := by simp [bfeLvlTailPreInstrs] at hk; omega
                                 rcases this with rfl | rfl <;> rfl)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = bfeLvlTailPreInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
  rw [← hs3_def] at hlt
  have hs2_x23 : s2.getReg .x23 = BitVec.ofNat 64 half := by
    rw [hs2_reg .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide),
        hs1_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hx23]
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 207)) := by
    simp only [hs3_def, bfeLvlTailPreInstrs, List.foldl, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  have hs3_x23 : s3.getReg .x23 = BitVec.ofNat 64 (2 * half) := by
    simp only [hs3_def, bfeLvlTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x23]
    change BitVec.ofNat 64 half <<< 1 = _
    rw [bv_ofNat_shl]; congr 1; ring
  have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 64 := by
    simp only [hs3_def, bfeLvlTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true, signExtend12_ofNat_lt 64 (by omega), BitVec.zero_add]
  have hs3_mem : s3.mem = s2.mem := by
    simp only [hs3_def, bfeLvlTailPreInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hfetch_lb : fetch image s3 = some (.base bfeLvlBneInstr) :=
    fetch_of_hasSlice hlb_sl s3 0 (by decide) hs3_pc
  have hlb := execute_step_base image s3 allowCoins bfeLvlBneInstr hfetch_lb rfl rfl
  obtain ⟨fin, hfin_def⟩ : ∃ fin, fin = execInstrBr s3 bfeLvlBneInstr := ⟨_, rfl⟩
  have hfin_eq : fin = s3.setPC (BitVec.ofNat 64 (0x1000 + 4 * (if j = 0 then libBase + 208 else libBase + 133))) := by
    rw [hfin_def]
    by_cases hj0 : j = 0
    · subst hj0
      have h2h64 : 2 * half = 64 := by change 2 * bfCodeLen 1 = 64; decide
      simp only [bfeLvlBneInstr, execInstrBr, hs3_x23, hs3_x6, h2h64, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, hs3_pc, pc_add_four]
    · have hlt64 : 2 * half < 64 := by
        have hj3 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj3 with rfl | rfl | rfl <;> change 2 * bfCodeLen _ < 64 <;> decide
      have hne : BitVec.ofNat 64 (2 * half) ≠ BitVec.ofNat 64 64 :=
        bv_ofNat_ne_of_ne (by omega) (by decide) (by omega)
      simp only [bfeLvlBneInstr, execInstrBr, hs3_x23, hs3_x6, bne_iff_ne, ne_eq, hne,
        not_false_eq_true, ↓reduceIte, hj0, hs3_pc, se13_lvlbne]
      rw [pc_sub_4k (libBase + 207) 74 (by omega)]
      congr 2
  have hfin_mem_s2 : ∀ w, fin.getMem w = s2.getMem w := fun w => by
    rw [hfin_eq, getMem_setPC']; simp only [MachineState.getMem, hs3_mem]
  have hfin_reg : ∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 →
      reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 →
      reg ≠ .x17 → reg ≠ .x20 → reg ≠ .x22 → reg ≠ .x23 → reg ≠ .x28 → reg ≠ .x29 →
      reg ≠ .x30 → reg ≠ .x31 → fin.getReg reg = s.getReg reg := by
    intro reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h23 h28 h29 h30 h31
    rw [hfin_eq, getReg_setPC']
    have h3r : s3.getReg reg = s2.getReg reg := by
      simp only [hs3_def, bfeLvlTailPreInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h6, h23, not_false_eq_true]
    rw [h3r, hs2_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31,
        hs1_eq, getReg_setPC', getReg_setReg_ne' _ _ h20]
  refine ⟨fin, by rw [hfin_eq, setPC_pc'], by rw [hfin_eq, getReg_setPC', hs3_x23],
          fun b hb off hoff => by rw [readDigest_congr fin s2 _ (fun _ _ => hfin_mem_s2 _)]; exact hs2_c b hb off hoff,
          ⟨by rw [hfin_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), htw.1],
           fun k hk => by rw [hfin_mem_s2]; exact hs2_tw.2 k hk⟩,
          hfin_reg,
          fun w hwC hAB hSL hSR => by rw [hfin_mem_s2 w, hs2_mem w hwC hAB hSL hSR, hs1_eq, getMem_setPC', getMem_setReg'],
          ?_⟩
  change execute image 2 s2 allowCoins = pure ⟨.unfinished, s3, 2, 0⟩ at hlt
  rw [show 4 + 2 ^ j * (5 + half * 6500) = 1 + (2 ^ j * (5 + half * 6500) + (2 + 1)) by omega,
      execute_compose_pure hbi, ← hs1_def]
  simp only [instructionCycles, bfeBlkInitInstr]
  rw [execute_compose_pure hs2_ex, execute_compose_pure hlt, hlb, ← hfin_def]
  simp only [pure_bind, Execution.charge, instructionCycles, bfeLvlBneInstr]
  rfl

/-! ### Top-Level `bfEncode0Sub` Theorem (`832,694` steps, `0` oracle calls) -/

/-- Exact RV64IM execution of `bfEncode0Sub` (`libBase + 87..209`, `832,694` cycles, `0` calls):
encodes `y[0..15]` at `scratchY0` into `c0[0..63] = bfEncode 0 y` at `scratchC0`. -/
theorem execute_bfEncode0Sub (image : Image) (libBase retIdx : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (hdbA : dataBase image % 8 = 0) (hdbB : dataBase image + 480 ≤ MEMORY_BYTES)
    (hdbDisj : scratchState + 2048 ≤ dataBase image)
    (htw : HasTwiddles image state)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 87)))
    (hx1 : state.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx3 : state.getReg .x3 = BitVec.ofNat 64 scratchState)
    (y : Fin 16 → GF256)
    (hy : ∀ i (hi : i < 16), readDigest state (scratchY0 + 32 * i) = (y ⟨i, hi⟩).bits) :
    ∃ fin : MachineState,
      BfEncode0Post state retIdx y fin ∧
      HasTwiddles image fin ∧
      execute image bfEncode0StepCount state allowCoins =
        pure ⟨.unfinished, fin, bfEncode0StepCount, 0⟩ := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hentry_sl : HasSlice image (libBase + 87) bfeEntryInstrs :=
    hasSlice_bfe hlib 0 _ (by decide) bfe_sl_entry
  have hlvlinit_sl : HasSlice image (libBase + 132) [bfeLvlInitInstr] :=
    hasSlice_bfe hlib 45 _ (by decide) bfe_sl_lvlinit
  have hepild_sl : HasSlice image (libBase + 208) [bfeEpilogueLdInstr] :=
    hasSlice_bfe hlib 121 _ (by decide) bfe_sl_epild
  have hret_sl : HasSlice image (libBase + 209) [bfeRetInstr] :=
    hasSlice_bfe hlib 122 _ (by decide) bfe_sl_ret
  -- 1. Entry (8 steps)
  have h8 := execute_linear_block image (libBase + 87) bfeEntryInstrs state allowCoins hentry_sl hpc
    bfeEntry_lin (by
      intro k hk; have hk8 : k < 8 := by simpa [bfeEntryInstrs] using hk
      interval_cases k
      · exact memValid_sd state .x3 .x1 0x300 scratchState (by omega) hx3
          (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = bfeEntryInstrs.foldl execInstrBr state := ⟨_, rfl⟩
  rw [← hs1_def] at h8
  have hs1_li : (((((0#64 + signExtend12 0#12) <<< 11) + signExtend12 1#12) <<< 11) +
      signExtend12 0#12 : Word) = BitVec.ofNat 64 scratchC0 := by decide
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 95)) := by
    simp only [hs1_def, bfeEntryInstrs, List.foldl, execInstrBr, setPC_pc', setMem_pc', hpc, pc_add_four]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [hs1_def, bfeEntryInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]
  have hs1_x23 : s1.getReg .x23 = BitVec.ofNat 64 (scratchY0 + 32 * 0) := by
    simp only [hs1_def, bfeEntryInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0x200 (by omega), BitVec.zero_add]; rfl
  have hs1_x22 : s1.getReg .x22 = BitVec.ofNat 64 (scratchC0 + 128 * 0) := by
    simp only [hs1_def, bfeEntryInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true, hs1_li]
    rfl
  have hs1_reg : ∀ reg : Reg, reg ≠ .x20 → reg ≠ .x22 → reg ≠ .x23 → s1.getReg reg = state.getReg reg := by
    intro reg h20 h22 h23
    simp only [hs1_def, bfeEntryInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      getReg_setMem', ne_eq, h20, h22, h23, not_false_eq_true]
  have hs1_mem_out : ∀ w : Word, w ≠ BitVec.ofNat 64 (scratchState + offSavedRA) → s1.getMem w = state.getMem w := by
    intro w hw
    simp only [hs1_def, bfeEntryInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
      hx3, signExtend12_ofNat_lt 0x300 (by omega)]
    rw [← BitVec.ofNat_add]
    exact getMem_setMem_ne' _ _ _ _ (by simpa [offSavedRA] using hw)
  have hs1_savedRA : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedRA)) =
      BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
    simp only [hs1_def, bfeEntryInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
      hx3, signExtend12_ofNat_lt 0x300 (by omega)]
    rw [← BitVec.ofNat_add]; unfold offSavedRA; rw [getMem_setMem_eq', hx1]
  -- 2. Phase 1: bfeExp_loop (16 * 37 = 592 steps)
  have hexp := execute_bfeExp_loop image libBase allowCoins hlib y 16 0 (by omega) (by omega) s1
    hs1_pc hs1_x20 hs1_x23 hs1_x22
    (fun i hi => by
      rw [readDigest_congr s1 state _ (fun j hj => hs1_mem_out _
        (bv_ofNat_ne_of_ne (by unfold scratchY0; omega) (by unfold scratchState offSavedRA; omega)
          (by unfold scratchY0 scratchState offSavedRA; omega)))]
      exact hy i hi)
    (fun _ hi => by omega)
  rcases hexp with ⟨s2, hs2_pc, hs2_c, hs2_reg, hs2_mem, hs2_ex⟩
  -- 3. Level init: ADDI x23 x0 4 (1 step)
  have hfetch_li : fetch image s2 = some (.base bfeLvlInitInstr) :=
    fetch_of_hasSlice hlvlinit_sl s2 0 (by decide) hs2_pc
  have hli := execute_step_base image s2 allowCoins bfeLvlInitInstr hfetch_li rfl rfl
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = execInstrBr s2 bfeLvlInitInstr := ⟨_, rfl⟩
  have hs3_eq : s3 = (s2.setReg .x23 (BitVec.ofNat 64 4)).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 133))) := by
    rw [hs3_def]; simp only [bfeLvlInitInstr, execInstrBr, getReg_x0',
      signExtend12_ofNat_lt 4 (by omega), BitVec.zero_add, hs2_pc, pc_add_four]
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs3_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
        hs2_reg .x3 (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x3 (by decide) (by decide) (by decide), hx3]
  have hs3_tw : HasTwiddles image s3 := by
    refine ⟨by rw [hs3_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
      hs2_reg .x2 (by decide) (by decide) (by decide) (by decide),
      hs1_reg .x2 (by decide) (by decide) (by decide), htw.1], fun k hk => ?_⟩
    rw [hs3_eq, getMem_setPC', getMem_setReg',
        hs2_mem _ (fun idx hidx j hj => bv_ofNat_ne_of_ne (by omega) (by unfold scratchC0; omega)
          (by unfold scratchC0 scratchState at *; omega)),
        hs1_mem_out _ (bv_ofNat_ne_of_ne (by omega) (by unfold scratchState offSavedRA; omega)
          (by unfold scratchState offSavedRA at *; omega))]
    exact htw.2 k hk
  have hs3_inv : ∀ b (hb : b < 2 ^ (3 + 1)), ∀ off (hoff : off < bfCodeLen (3 + 1)),
      readDigest s3 (scratchC0 + 32 * (b * bfCodeLen (3 + 1) + off)) =
        (bfEncode (3 + 1) (sliceMsg (3 + 1) b (by omega) hb y) ⟨off, hoff⟩).bits := by
    intro b hb off hoff
    have hb16 : b < 16 := by simpa using hb
    have hoff4 : off < 4 := by change off < bfCodeLen 4 at hoff; exact hoff
    rw [readDigest_congr s3 s2 _ (fun _ _ => by rw [hs3_eq, getMem_setPC', getMem_setReg'])]
    have h4eq : bfCodeLen (3 + 1) = 4 := by decide
    have hbf4 : bfEncode (3 + 1) (sliceMsg (3 + 1) b (by omega) hb y) ⟨off, hoff⟩ = y ⟨b, hb16⟩ := by
      rw [bfEncode]; simp only [show ¬ (3 + 1 < 4) by decide, ↓reduceDIte]
      unfold sliceMsg; congr 1; ext; dsimp; change b * bfMsgLen 4 + 0 = b
      have : bfMsgLen 4 = 1 := by decide
      rw [this]; omega
    rw [hbf4, show b * bfCodeLen (3 + 1) + off = 4 * b + off by rw [h4eq]; omega]
    exact hs2_c b hb16 off hoff4
  -- 4. Four butterfly levels: j = 3, 2, 1, 0
  rcases execute_bfeLvl_step image libBase 3 s3 allowCoins hlib hdbA hdbB hdbDisj (by omega) y
    hs3_tw (by rw [hs3_eq, setPC_pc']) hs3_x3
    (by rw [hs3_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true]; rfl) hs3_inv with
    ⟨s4, hs4_pc, hs4_x23, hs4_c, hs4_tw, hs4_reg, hs4_mem, hs4_ex⟩
  have hs4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs4_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), hs3_x3]
  rcases execute_bfeLvl_step image libBase 2 s4 allowCoins hlib hdbA hdbB hdbDisj (by omega) y
    hs4_tw (by simpa using hs4_pc) hs4_x3 (by simpa [bfCodeLen] using hs4_x23) hs4_c with
    ⟨s5, hs5_pc, hs5_x23, hs5_c, hs5_tw, hs5_reg, hs5_mem, hs5_ex⟩
  have hs5_x3 : s5.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs5_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), hs4_x3]
  rcases execute_bfeLvl_step image libBase 1 s5 allowCoins hlib hdbA hdbB hdbDisj (by omega) y
    hs5_tw (by simpa using hs5_pc) hs5_x3 (by simpa [bfCodeLen] using hs5_x23) hs5_c with
    ⟨s6, hs6_pc, hs6_x23, hs6_c, hs6_tw, hs6_reg, hs6_mem, hs6_ex⟩
  have hs6_x3 : s6.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs6_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), hs5_x3]
  rcases execute_bfeLvl_step image libBase 0 s6 allowCoins hlib hdbA hdbB hdbDisj (by omega) y
    hs6_tw (by simpa using hs6_pc) hs6_x3 (by simpa [bfCodeLen] using hs6_x23) hs6_c with
    ⟨s7, hs7_pc, _, hs7_c, hs7_tw, hs7_reg, hs7_mem, hs7_ex⟩
  have hs7_pc' : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 208)) := by simpa using hs7_pc
  have hs7_x3 : s7.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs7_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), hs6_x3]
  have hs7_mem_s3 : ∀ w : Word,
      (w.toNat < scratchC0 ∨ scratchC0 + 2048 ≤ w.toNat) →
      (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpA + 64 ≤ w.toNat) →
      w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
      w ≠ BitVec.ofNat 64 (scratchState + offSavedR) →
      s7.getMem w = s3.getMem w := by
    intro w hwC hAB hSL hSR
    rw [hs7_mem w hwC hAB hSL hSR, hs6_mem w hwC hAB hSL hSR,
        hs5_mem w hwC hAB hSL hSR, hs4_mem w hwC hAB hSL hSR]
  have hs7_savedRA : s7.getMem (BitVec.ofNat 64 (scratchState + offSavedRA)) =
      BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
    rw [hs7_mem_s3 _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)]
          unfold scratchC0 scratchState offSavedRA; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)]
          unfold scratchState offTmpA offSavedRA; omega)
      (bv_ofNat_ne_of_ne (by unfold scratchState offSavedRA; omega) (by unfold scratchState offSavedL; omega) (by unfold offSavedRA offSavedL; omega))
      (bv_ofNat_ne_of_ne (by unfold scratchState offSavedRA; omega) (by unfold scratchState offSavedR; omega) (by unfold offSavedRA offSavedR; omega)),
      hs3_eq, getMem_setPC', getMem_setReg',
      hs2_mem _ (fun idx hidx j hj => bv_ofNat_ne_of_ne (by unfold scratchState offSavedRA; omega)
        (by unfold scratchC0; omega) (by unfold scratchC0 scratchState offSavedRA; omega)),
      hs1_savedRA]
  -- 5. Epilogue: LD x1 x3 0x300; JALR x0 x1 0 (2 steps)
  have hfetch_ld : fetch image s7 = some (.base bfeEpilogueLdInstr) :=
    fetch_of_hasSlice hepild_sl s7 0 (by decide) hs7_pc'
  have hld_mv : memoryArgumentsValid s7 bfeEpilogueLdInstr = true :=
    memValid_ld s7 .x1 .x3 0x300 scratchState (by omega) hs7_x3
      (by unfold scratchState; omega) (by unfold scratchState MEMORY_BYTES; omega)
  have hepild := execute_step_base image s7 allowCoins bfeEpilogueLdInstr hfetch_ld rfl hld_mv
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = execInstrBr s7 bfeEpilogueLdInstr := ⟨_, rfl⟩
  have hs8_eq : s8 = (s7.setReg .x1 (BitVec.ofNat 64 (0x1000 + 4 * retIdx))).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 209))) := by
    rw [hs8_def]
    simp only [bfeEpilogueLdInstr, execInstrBr, hs7_x3, signExtend12_ofNat_lt 0x300 (by omega),
      hs7_pc', pc_add_four]
    rw [← BitVec.ofNat_add]
    change (s7.setReg .x1 (s7.getMem (BitVec.ofNat 64 (scratchState + offSavedRA)))).setPC _ = _
    rw [hs7_savedRA]
  have hfetch_ret : fetch image s8 = some (.base bfeRetInstr) :=
    fetch_of_hasSlice hret_sl s8 0 (by decide) (by rw [hs8_eq, setPC_pc'])
  have hretStep := execute_step_base image s8 allowCoins bfeRetInstr hfetch_ret rfl rfl
  obtain ⟨fin, hfin_def⟩ : ∃ fin, fin = execInstrBr s8 bfeRetInstr := ⟨_, rfl⟩
  have hfin_eq : fin = s8.setPC (BitVec.ofNat 64 (0x1000 + 4 * retIdx)) := by
    have hs8_x1 : s8.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
      rw [hs8_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true]
    have hse0 : signExtend12 0#12 = 0#64 := by decide
    have heven : 0x1000 + 4 * retIdx = 2 * (0x800 + 2 * retIdx) := by omega
    have hmask : (BitVec.ofNat 64 (0x1000 + 4 * retIdx) + 0#64) &&& ~~~1#64 =
        BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
      rw [BitVec.add_zero, heven]
      exact bv_and_not_one_of_even (0x800 + 2 * retIdx) (by omega)
    have hsetx0 : s8.setReg .x0 (s8.pc + 4) = s8 := by cases s8; simp [MachineState.setReg]
    rw [hfin_def]; simp only [bfeRetInstr, execInstrBr, hse0, hs8_x1, hmask, hsetx0]
  have hfin_mem_s7 : ∀ w, fin.getMem w = s7.getMem w := fun w => by
    rw [hfin_eq, getMem_setPC', hs8_eq, getMem_setPC', getMem_setReg']
  refine ⟨fin, ⟨by rw [hfin_eq, setPC_pc'], ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro idx hidx
    rw [readDigest_congr fin s7 _ (fun _ _ => hfin_mem_s7 _)]
    have h0 := hs7_c 0 (by decide) idx hidx
    have hslice0 : sliceMsg 0 0 (by omega) (by decide) y = y := by
      funext i; unfold sliceMsg; exact congrArg y (Fin.ext (by dsimp; omega))
    rw [hslice0] at h0; simpa only [Nat.zero_mul, Nat.zero_add] using h0
  · intro reg h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h23 h28 h29 h30 h31
    by_cases h1 : reg = .x1
    · subst h1; rw [hfin_eq, getReg_setPC', hs8_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true, hx1]
    · rw [hfin_eq, getReg_setPC', hs8_eq, getReg_setPC', getReg_setReg_ne' _ _ h1,
          hs7_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h23 h28 h29 h30 h31,
          hs6_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h23 h28 h29 h30 h31,
          hs5_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h23 h28 h29 h30 h31,
          hs4_reg reg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h23 h28 h29 h30 h31,
          hs3_eq, getReg_setPC', getReg_setReg_ne' _ _ h23,
          hs2_reg reg h6 h20 h22 h23, hs1_reg reg h20 h22 h23]
  · intro w hnw
    have hwC : w.toNat < scratchC0 ∨ scratchC0 + 2048 ≤ w.toNat := by
      by_contra h; push_neg at h; exact hnw (.inl h)
    have hAB : w.toNat < scratchState + offTmpA ∨ scratchState + offTmpA + 64 ≤ w.toNat := by
      by_contra h; push_neg at h; exact hnw (.inr (.inl h))
    have hRA : w ≠ BitVec.ofNat 64 (scratchState + offSavedRA) := fun h => hnw (.inr (.inr (.inl h)))
    have hSL : w ≠ BitVec.ofNat 64 (scratchState + offSavedL) := fun h => hnw (.inr (.inr (.inr (.inl h))))
    have hSR : w ≠ BitVec.ofNat 64 (scratchState + offSavedR) := fun h => hnw (.inr (.inr (.inr (.inr h))))
    rw [hfin_mem_s7 w, hs7_mem_s3 w hwC hAB hSL hSR, hs3_eq, getMem_setPC', getMem_setReg',
        hs2_mem w (fun idx hidx j hj heq => by
          have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchC0; omega)] at ht; omega),
        hs1_mem_out w hRA]
  · exact ⟨by rw [hfin_eq, getReg_setPC', hs8_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs7_tw.1],
           fun k hk => by rw [hfin_mem_s7]; exact hs7_tw.2 k hk⟩
  · change execute image 8 state allowCoins = pure ⟨.unfinished, s1, 8, 0⟩ at h8
    have hsteps : bfEncode0StepCount =
        8 + (16 * 37 + (1 + ((4 + 2 ^ 3 * (5 + bfCodeLen (3 + 1) * 6500)) +
          ((4 + 2 ^ 2 * (5 + bfCodeLen (2 + 1) * 6500)) +
          ((4 + 2 ^ 1 * (5 + bfCodeLen (1 + 1) * 6500)) +
          ((4 + 2 ^ 0 * (5 + bfCodeLen (0 + 1) * 6500)) + (1 + 1))))))) := by
      unfold bfEncode0StepCount bfCodeLen; omega
    rw [hsteps, execute_compose_pure h8, execute_compose_pure hs2_ex, execute_compose_pure hli, ← hs3_def]
    simp only [instructionCycles, bfeLvlInitInstr]
    rw [execute_compose_pure hs4_ex, execute_compose_pure hs5_ex, execute_compose_pure hs6_ex,
        execute_compose_pure hs7_ex, execute_compose_pure hepild, ← hs8_def]
    simp only [instructionCycles, bfeEpilogueLdInstr]
    rw [hretStep, ← hfin_def]
    simp only [pure_bind, Execution.charge, instructionCycles, bfeRetInstr]

end CommitGolfCandidate.VcrSubEncode

