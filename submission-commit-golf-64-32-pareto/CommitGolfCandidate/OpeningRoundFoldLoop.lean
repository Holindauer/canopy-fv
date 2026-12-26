import CommitGolfCandidate.OpeningRoundHelpers
import CommitGolfCandidate.VcrSubFull

/-!
# Mode 1 Opening Round — Phase 3a: BaseFold Codeword Folding Loop (`idx 455 → 478`)

For round `j < 3`, runs the `bfCodeLen (j + 1)`-iteration `om1-fold-c` loop calling
`bfFoldPairSub` to compute `c_{j+1} = bfFold j hj c_j r_{j+1}` at `bfCodeAddr (j + 1)`
in `1 + (22 + bfFoldPairStepCount) * bfCodeLen (j + 1)` steps/cycles and `0` oracle calls.
-/

namespace CommitGolfCandidate.OpeningRoundFoldLoop

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubFull CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.OpeningChunks
open CommitGolfCandidate.Rv64Helpers CommitGolfCandidate.OpeningRoundHelpers

/-- Base address of codeword `c_j` in scratch RAM (`C0=2048, C1=6144, C2=8192, C3=9216`). -/
def bfCodeAddr : Nat → Nat
  | 0 => 2048
  | 1 => 6144
  | 2 => 8192
  | 3 => 9216
  | _ => 9728

/-- Base address of coset Merkle tree `MT_j` in scratch RAM (`MT0=4096, MT1=7168, MT2=8704, MT3=9472`). -/
def bfMtAddr : Nat → Nat
  | 0 => 4096
  | 1 => 7168
  | 2 => 8704
  | 3 => 9472
  | _ => 9856

/-- Step and cycle count of `om1-fold-c` (`idx 455 → 478`). -/
def om1FoldCodeSteps (j : Nat) : Nat := 1 + (22 + bfFoldPairStepCount) * bfCodeLen (j + 1)

private def foldCPreInstrs : List Instr :=
  [.LD .x14 .x3 0x340#12, .LD .x15 .x3 0x360#12, .SLLI .x6 .x23 0x05#6,
   .ADD .x10 .x14 .x6, .SLLI .x7 .x15 0x05#6, .ADD .x11 .x10 .x7,
   .LD .x6 .x3 0x320#12, .SLLI .x6 .x6 0x05#6, .ADDI .x6 .x6 0x040#12,
   .ADD .x12 .x3 .x6, .LD .x14 .x3 0x348#12, .SLLI .x6 .x23 0x05#6,
   .ADD .x13 .x14 .x6, .SLLI .x6 .x15 0x04#6, .ADDI .x7 .x0 0x200#12,
   .SUB .x20 .x7 .x6, .SLLI .x6 .x23 0x03#6, .ADD .x20 .x20 .x6]

private def foldCTailInstrs : List Instr :=
  [.ADDI .x23 .x23 0x001#12, .LD .x15 .x3 0x360#12]

private theorem se21_jal_bfp : signExtend21 0x000954#21 = BitVec.ofNat 64 (4 * 597) := by decide
private theorem se13_fcBack  : signExtend13 0x1fac#13 = -BitVec.ofNat 64 (4 * 21) := by decide
private theorem pc_fcBack :
    BitVec.ofNat 64 (0x1000 + 4 * 477) + -BitVec.ofNat 64 (4 * 21) =
      BitVec.ofNat 64 (0x1000 + 4 * 456) := by decide

/-- Registers preserved across `om1-fold-c` (`idx 455 → 478`). -/
def Om1FoldCodePresReg (r : Reg) : Prop :=
  r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧
  r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x20 ∧ r ≠ .x22 ∧
  r ≠ .x23 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

private theorem disjFromBfpScratch_low (addr : Nat) (hlt : addr + 32 ≤ scratchState) :
    DisjFromBfpScratch addr := by
  intro k hk h
  have hv : (BitVec.ofNat 64 (addr + 8 * k)).toNat = addr + 8 * k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState at hlt; omega)]
  rcases h with ⟨h1, _⟩ | h | h | h | h | ⟨h1, _⟩
  · rw [hv] at h1; omega
  · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this; omega
  · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this; omega
  · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this; omega
  · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this; omega
  · rw [hv] at h1; omega

private theorem disjFromBfpScratch_r (j : Nat) (hj : j < 4) :
    DisjFromBfpScratch (scratchState + offR1 + 32 * j) := by
  intro k hk h
  have hv : (BitVec.ofNat 64 (scratchState + offR1 + 32 * j + 8 * k)).toNat =
      scratchState + offR1 + 32 * j + 8 * k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offR1; omega)]
  rcases h with ⟨h1, _⟩ | h | h | h | h | ⟨h1, _⟩
  · rw [hv] at h1; simp only [scratchState, offR1, offTmpA] at h1; omega
  · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
    simp only [scratchState, offR1, offSavedRA] at this; omega
  · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
    simp only [scratchState, offR1, offSavedRA2] at this; omega
  · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
    simp only [scratchState, offR1, offSavedL] at this; omega
  · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
    simp only [scratchState, offR1, offSavedR] at this; omega
  · rw [hv] at h1; simp only [scratchState, offR1, offTmpE] at h1; omega

private theorem not_bfpScratch_saved (off : Nat)
    (hoff : off = offSavedRound ∨ off = offSavedCodeCur ∨ off = offSavedCodeNext ∨ off = offSavedHalfCode) :
    ¬ BfFoldPairScratch (BitVec.ofNat 64 (scratchState + off)) := by
  intro h
  have hlt : scratchState + off < 2 ^ 64 := by
    rcases hoff with rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedRound, offSavedCodeCur, offSavedCodeNext, offSavedHalfCode]; omega)
  have hv : (BitVec.ofNat 64 (scratchState + off)).toNat = scratchState + off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rcases h with ⟨h1, h2⟩ | h | h | h | h | ⟨h1, h2⟩
  · rw [hv] at h1 h2
    rcases hoff with rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offTmpA, offTmpC, offSavedRound, offSavedCodeCur, offSavedCodeNext, offSavedHalfCode] at h1 h2; omega)
  · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
    rcases hoff with rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedRA, offSavedRound, offSavedCodeCur, offSavedCodeNext, offSavedHalfCode] at this; omega)
  · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
    rcases hoff with rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedRA2, offSavedRound, offSavedCodeCur, offSavedCodeNext, offSavedHalfCode] at this; omega)
  · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
    rcases hoff with rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedL, offSavedRound, offSavedCodeCur, offSavedCodeNext, offSavedHalfCode] at this; omega)
  · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
    rcases hoff with rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedR, offSavedRound, offSavedCodeCur, offSavedCodeNext, offSavedHalfCode] at this; omega)
  · rw [hv] at h1 h2
    rcases hoff with rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offTmpE, offSavedRound, offSavedCodeCur, offSavedCodeNext, offSavedHalfCode] at h1 h2; omega)

private theorem fold_c_iter (j x : Nat) (hj : j < 3) (hx : x < bfCodeLen (j + 1))
    (c : Fin (bfCodeLen j) → GF256) (r : GF256) (s : MachineState)
    (htw : HasTwiddles (submission.image .opening) s)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 456))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 x)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j)
    (hcur : s.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeCur)) = BitVec.ofNat 64 (bfCodeAddr j))
    (hnext : s.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 (bfCodeAddr (j + 1)))
    (hhc : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 (bfCodeLen (j + 1)))
    (hr : readDigest s (scratchState + offR1 + 32 * j) = r.bits)
    (hc : ∀ i (hi : i < bfCodeLen j), readDigest s (bfCodeAddr j + 32 * i) = (c ⟨i, hi⟩).bits) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if x + 1 = bfCodeLen (j + 1) then 478 else 456)) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (x + 1) ∧
      HasTwiddles (submission.image .opening) s' ∧
      readDigest s' (bfCodeAddr (j + 1) + 32 * x) = (bfFold j (by omega) c r ⟨x, hx⟩).bits ∧
      (∀ reg : Reg, Om1FoldCodePresReg reg → s'.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (w.toNat < bfCodeAddr (j + 1) + 32 * x ∨ bfCodeAddr (j + 1) + 32 * x + 32 ≤ w.toNat) →
        ¬ BfFoldPairScratch w →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) (22 + bfFoldPairStepCount) s false =
        pure ⟨.unfinished, s', 22 + bfFoldPairStepCount, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hdb_eq : dataBase (submission.image .opening) = MEMORY_BYTES - 480 := by
    unfold dataBase; rw [show (submission.image .opening).data.length = 480 from twiddleData_length]; rfl
  have hhcLe : bfCodeLen (j + 1) ≤ 32 := by unfold bfCodeLen; interval_cases j <;> decide
  have hcurB : bfCodeAddr j + 64 * bfCodeLen (j + 1) ≤ scratchState := by
    unfold bfCodeAddr bfCodeLen scratchState; interval_cases j <;> decide
  have hnextB : bfCodeAddr (j + 1) + 32 * bfCodeLen (j + 1) ≤ scratchState := by
    unfold bfCodeAddr bfCodeLen scratchState; interval_cases j <;> decide
  have hcurA : bfCodeAddr j % 8 = 0 := by unfold bfCodeAddr; interval_cases j <;> decide
  have hnextA : bfCodeAddr (j + 1) % 8 = 0 := by unfold bfCodeAddr; interval_cases j <;> decide
  have hclEq : bfCodeLen j = 2 * bfCodeLen (j + 1) := by unfold bfCodeLen; interval_cases j <;> decide
  -- 1. [456..473]: prepare x10, x11, x12, x13, x20
  have hslPre : HasSlice (submission.image .opening) 456 foldCPreInstrs :=
    slice_of_chunk hasSlice_chunkRound2 1 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) 456 foldCPreInstrs s false hslPre hpc
    (by intro ins h; simp only [foldCPreInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [foldCPreInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, foldCPreInstrs,
            memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt 0x340 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x340 (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, foldCPreInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
            reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x360 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x360 (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl
        · rfl
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, foldCPreInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
            reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x320 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x320 (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, foldCPreInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
            reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x348 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x348 (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = foldCPreInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show foldCPreInstrs.length = 18 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 474) := by
    simp only [hs1_def, foldCPreInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, foldCPreInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
      reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x20 → s1.getReg reg = s.getReg reg := by
    intro reg h6 h7 h10 h11 h12 h13 h14 h15 h20
    simp only [hs1_def, foldCPreInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h7, h10, h11, h12, h13, h14, h15, h20, not_false_eq_true]
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 (bfCodeAddr j + 32 * x) := by
    simp only [hs1_def, foldCPreInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hx3, hx23, signExtend12_ofNat_lt 0x340 (by omega), add_ofNat_eq]
    rw [show scratchState + 0x340 = scratchState + offSavedCodeCur from rfl, hcur,
        show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega), add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (bfCodeAddr j + 32 * (x + bfCodeLen (j + 1))) := by
    simp only [hs1_def, foldCPreInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hx3, hx23, signExtend12_ofNat_lt 0x340 (by omega),
      signExtend12_ofNat_lt 0x360 (by omega), add_ofNat_eq]
    rw [show scratchState + 0x340 = scratchState + offSavedCodeCur from rfl, hcur,
        show scratchState + 0x360 = scratchState + offSavedHalfCode from rfl, hhc,
        show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega),
        bv_shl_k _ 5 (by omega), add_ofNat_eq, add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hs1_x12 : s1.getReg .x12 = BitVec.ofNat 64 (scratchState + offR1 + 32 * j) := by
    simp only [hs1_def, foldCPreInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hx3, signExtend12_ofNat_lt 0x320 (by omega),
      signExtend12_ofNat_lt 0x040 (by omega), add_ofNat_eq]
    rw [show scratchState + 0x320 = scratchState + offSavedRound from rfl, hround,
        show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega),
        add_ofNat_eq, add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by unfold offR1; omega)
  have hs1_x13 : s1.getReg .x13 = BitVec.ofNat 64 (bfCodeAddr (j + 1) + 32 * x) := by
    simp only [hs1_def, foldCPreInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hx3, hx23, signExtend12_ofNat_lt 0x348 (by omega), add_ofNat_eq]
    rw [show scratchState + 0x348 = scratchState + offSavedCodeNext from rfl, hnext,
        show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega), add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 ((512 - 16 * bfCodeLen (j + 1)) + 8 * x) := by
    simp only [hs1_def, foldCPreInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true, hx3, hx23,
      signExtend12_ofNat_lt 0x360 (by omega), signExtend12_ofNat_lt 0x200 (by omega),
      add_ofNat_eq, BitVec.zero_add]
    have hsub : BitVec.ofNat 64 0x200 - BitVec.ofNat 64 (bfCodeLen (j + 1) * 2 ^ 4) =
        BitVec.ofNat 64 (512 - 16 * bfCodeLen (j + 1)) := by
      interval_cases j <;> decide
    rw [show scratchState + 0x360 = scratchState + offSavedHalfCode from rfl, hhc,
        show (0x04#6 : BitVec 6) = BitVec.ofNat 6 4 from rfl, bv_shl_k _ 4 (by omega),
        show (0x03#6 : BitVec 6) = BitVec.ofNat 6 3 from rfl, bv_shl_k _ 3 (by omega),
        hsub, add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by omega)
  -- 2. [474]: JAL x1 -> 861 + 210 (bfFoldPairSub), ret = 475
  have hf_jal : fetch (submission.image .opening) s1 = some (.base (.JAL .x1 0x000954#21)) :=
    fetch_of_chunk hasSlice_chunkRound2 19 _ s1 (by decide) (by decide) hs1_pc
  have h2 := execute_step_base (submission.image .opening) s1 false (.JAL .x1 0x000954#21) hf_jal rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.JAL .x1 0x000954#21) := ⟨_, rfl⟩
  rw [← hs2_def] at h2
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (861 + 210)) := by
    rw [hs2_def]; simp only [execInstrBr, setPC_pc', hs1_pc, se21_jal_bfp, add_ofNat_eq]
  have hs2_x1 : s2.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 475) := by
    rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hs1_pc, pc_add_four]
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; simp only [execInstrBr, setPC_mem', setReg_mem', hs1_mem]
  have hs2_reg : ∀ reg : Reg, reg ≠ .x1 → s2.getReg reg = s1.getReg reg := by
    intro reg hr'; rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr']
  -- 3. bfFoldPairSub
  rcases execute_bfFoldPairSub (submission.image .opening) 861 j x
    (bfCodeAddr j + 32 * x) (bfCodeAddr j + 32 * (x + bfCodeLen (j + 1)))
    (scratchState + offR1 + 32 * j) (bfCodeAddr (j + 1) + 32 * x) 475 s2 false
    opening_hasVcrLibFull (by rw [hdb_eq, hMB]; omega) (by rw [hdb_eq, hMB]; omega)
    (by rw [hdb_eq, hMB]; unfold scratchState; omega) (by omega) hx
    ⟨by rw [hs2_reg .x2 (by decide), hs1_reg .x2 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)]; exact htw.1,
     fun k hk => by simp only [MachineState.getMem, hs2_mem]; exact htw.2 k hk⟩
    hs2_pc hs2_x1 (by omega)
    (by rw [hs2_reg .x3 (by decide), hs1_reg .x3 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
    (by rw [hs2_reg .x10 (by decide), hs1_x10])
    (by rw [hs2_reg .x11 (by decide), hs1_x11])
    (by rw [hs2_reg .x12 (by decide), hs1_x12])
    (by rw [hs2_reg .x13 (by decide), hs1_x13])
    (by rw [hs2_reg .x20 (by decide), hs1_x20])
    (by omega) (by unfold scratchState at hcurB; omega) (disjFromBfpScratch_low _ (by omega))
    (by omega) (by unfold scratchState at hcurB; omega) (disjFromBfpScratch_low _ (by omega))
    (by unfold scratchState offR1; omega) (by unfold scratchState offR1; omega) (disjFromBfpScratch_r j (by omega))
    (by omega) (by unfold scratchState at hnextB; omega) (disjFromBfpScratch_low _ (by omega))
    (by rw [hdb_eq, hMB]; unfold scratchState at hnextB; omega) with
    ⟨s3, hs3_pc, hs3_out, hs3_tw, hs3_reg, hs3_mem, hs3_ex⟩
  have hs3_out_eq : readDigest s3 (bfCodeAddr (j + 1) + 32 * x) = (bfFold j (by omega) c r ⟨x, hx⟩).bits := by
    have hL : readDigest s2 (bfCodeAddr j + 32 * x) = (c ⟨x, by omega⟩).bits := by
      rw [readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]; exact hc x (by omega)
    have hR : readDigest s2 (bfCodeAddr j + 32 * (x + bfCodeLen (j + 1))) = (c ⟨x + bfCodeLen (j + 1), by omega⟩).bits := by
      rw [readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]; exact hc (x + bfCodeLen (j + 1)) (by omega)
    have hrr : readDigest s2 (scratchState + offR1 + 32 * j) = r.bits := by
      rw [readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]; exact hr
    rw [hL, hR, hrr] at hs3_out
    exact hs3_out
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs3_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
      hs2_reg .x3 (by decide), hs1_reg .x3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
  have hs3_x23 : s3.getReg .x23 = BitVec.ofNat 64 x := by
    rw [hs3_reg .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
      hs2_reg .x23 (by decide), hs1_reg .x23 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hx23]
  have hs3_hc : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 (bfCodeLen (j + 1)) := by
    rw [hs3_mem _ (fun k hk heq => by
      have hv := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold scratchState offSavedHalfCode; omega),
          Nat.mod_eq_of_lt (by unfold scratchState at hnextB; omega)] at hv
      simp only [scratchState, offSavedHalfCode] at hv hnextB; omega)
      (not_bfpScratch_saved offSavedHalfCode (Or.inr (Or.inr (Or.inr rfl))))]
    simp only [MachineState.getMem, hs2_mem]; exact hhc
  -- 4. [475..476]: x23 += 1, x15 := savedHalfCode
  have hslTail : HasSlice (submission.image .opening) 475 foldCTailInstrs :=
    slice_of_chunk hasSlice_chunkRound2 20 (by decide) (by decide)
  have h4 := execute_linear_block (submission.image .opening) 475 foldCTailInstrs s3 false hslTail hs3_pc
    (by intro ins h; simp only [foldCTailInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl)
    (by intro k hk; simp only [foldCTailInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            foldCTailInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs3_x3,
            signExtend12_ofNat_lt 0x360 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x360 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega))
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = foldCTailInstrs.foldl execInstrBr s3 := ⟨_, rfl⟩
  rw [show foldCTailInstrs.length = 2 from rfl, ← hs4_def] at h4
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 477) := by
    simp only [hs4_def, foldCTailInstrs, List.foldl, execInstrBr, setPC_pc', hs3_pc, pc_add_four]
  have hs4_mem : s4.mem = s3.mem := by
    simp only [hs4_def, foldCTailInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs4_reg : ∀ reg : Reg, reg ≠ .x15 → reg ≠ .x23 → s4.getReg reg = s3.getReg reg := by
    intro reg h15 h23
    simp only [hs4_def, foldCTailInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h15, h23, not_false_eq_true]
  have hs4_x23 : s4.getReg .x23 = BitVec.ofNat 64 (x + 1) := by
    simp only [hs4_def, foldCTailInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs3_x23,
      signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
  have hs4_x15 : s4.getReg .x15 = BitVec.ofNat 64 (bfCodeLen (j + 1)) := by
    simp only [hs4_def, foldCTailInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hs3_x3, signExtend12_ofNat_lt 0x360 (by omega), add_ofNat_eq]
    exact hs3_hc
  -- 5. [477]: BNE x23 x15 -4*21 (456)
  have hf_bne : fetch (submission.image .opening) s4 = some (.base (.BNE .x23 .x15 0x1fac#13)) :=
    fetch_of_chunk hasSlice_chunkRound2 22 _ s4 (by decide) (by decide) hs4_pc
  have h5 := execute_step_base (submission.image .opening) s4 false (.BNE .x23 .x15 0x1fac#13) hf_bne rfl rfl
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = execInstrBr s4 (.BNE .x23 .x15 0x1fac#13) := ⟨_, rfl⟩
  rw [← hs5_def] at h5
  have hs5_mem : s5.mem = s3.mem := by
    rw [hs5_def, execInstrBr_br_mem _ _ (Or.inl ⟨.x23, .x15, 0x1fac#13, rfl⟩), hs4_mem]
  have hs5_reg : ∀ reg : Reg, s5.getReg reg = s4.getReg reg := by
    intro reg; rw [hs5_def, execInstrBr_br_getReg _ _ reg (Or.inl ⟨.x23, .x15, 0x1fac#13, rfl⟩)]
  refine ⟨s5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs5_def]; simp only [execInstrBr, hs4_x23, hs4_x15, hs4_pc, se13_fcBack]
    by_cases hdone : x + 1 = bfCodeLen (j + 1)
    · simp only [hdone, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, setPC_pc', pc_add_four]
    · have hne : (BitVec.ofNat 64 (x + 1) != BitVec.ofNat 64 (bfCodeLen (j + 1))) = true := by
        rw [bne_iff_ne]; intro heq; apply hdone
        have hv := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        exact hv
      simp only [hdone, ↓reduceIte, hne, setPC_pc', pc_fcBack]
  · rw [hs5_reg, hs4_x23]
  · exact ⟨by rw [hs5_reg, hs4_reg .x2 (by decide) (by decide)]; exact hs3_tw.1,
           fun k hk => by simp only [MachineState.getMem, hs5_mem]; exact hs3_tw.2 k hk⟩
  · rw [readDigest_congr s5 s3 _ (fun _ _ => by simp only [MachineState.getMem, hs5_mem]), hs3_out_eq]
  · intro reg hreg
    rcases hreg with ⟨h1', h5', h6', h7', h10', h11', h12', h13', h14', h15', h16', h17', h20', h22', h23', h28', h29', h30', h31'⟩
    rw [hs5_reg, hs4_reg reg h15' h23',
        hs3_reg reg h1' h5' h6' h7' h10' h11' h12' h13' h14' h15' h16' h17' h22' h28' h29' h30' h31',
        hs2_reg reg h1', hs1_reg reg h6' h7' h10' h11' h12' h13' h14' h15' h20']
  · intro w hOut hScr
    have h53 : s5.getMem w = s3.getMem w := by simp only [MachineState.getMem, hs5_mem]
    rw [h53, hs3_mem w (fun k hk heq => by
      have hv := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState at hnextB; omega)] at hv
      omega) hScr]
    simp only [MachineState.getMem, hs2_mem]
  · rw [show 22 + bfFoldPairStepCount = 18 + (1 + (bfFoldPairStepCount + (2 + 1))) by omega,
        execute_compose_pure h1, execute_compose_pure h2, execute_compose_pure hs3_ex,
        execute_compose_pure h4, h5]
    simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

private theorem execute_fold_c_loop (j : Nat) (hj : j < 3)
    (c : Fin (bfCodeLen j) → GF256) (r : GF256) :
    ∀ (rem : Nat) (_hrem : rem < bfCodeLen (j + 1)) (s : MachineState),
      HasTwiddles (submission.image .opening) s →
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 456) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x23 = BitVec.ofNat 64 (bfCodeLen (j + 1) - 1 - rem) →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeCur)) = BitVec.ofNat 64 (bfCodeAddr j) →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 (bfCodeAddr (j + 1)) →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 (bfCodeLen (j + 1)) →
      readDigest s (scratchState + offR1 + 32 * j) = r.bits →
      (∀ i (hi : i < bfCodeLen j), readDigest s (bfCodeAddr j + 32 * i) = (c ⟨i, hi⟩).bits) →
      (∀ i (hi : i < bfCodeLen (j + 1) - 1 - rem),
        readDigest s (bfCodeAddr (j + 1) + 32 * i) = (bfFold j (by omega) c r ⟨i, by omega⟩).bits) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 478) ∧
        HasTwiddles (submission.image .opening) s' ∧
        (∀ i (hi : i < bfCodeLen (j + 1)),
          readDigest s' (bfCodeAddr (j + 1) + 32 * i) = (bfFold j (by omega) c r ⟨i, hi⟩).bits) ∧
        (∀ reg : Reg, Om1FoldCodePresReg reg → s'.getReg reg = s.getReg reg) ∧
        (∀ w : Word,
          (w.toNat < bfCodeAddr (j + 1) ∨ bfCodeAddr (j + 1) + 32 * bfCodeLen (j + 1) ≤ w.toNat) →
          ¬ BfFoldPairScratch w →
          s'.getMem w = s.getMem w) ∧
        execute (submission.image .opening) ((22 + bfFoldPairStepCount) * (rem + 1)) s false =
          pure ⟨.unfinished, s', (22 + bfFoldPairStepCount) * (rem + 1), 0⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro hrem s htw hpc hx3 hx23 hround hcur hnext hhc hr hc hprev
    have hx : bfCodeLen (j + 1) - 1 - 0 < bfCodeLen (j + 1) := by omega
    rcases fold_c_iter j (bfCodeLen (j + 1) - 1 - 0) hj hx c r s
      htw hpc hx3 hx23 hround hcur hnext hhc hr hc with
      ⟨s', hpc', _, htw', hout', hreg', hmem', hex'⟩
    have hdone : bfCodeLen (j + 1) - 1 - 0 + 1 = bfCodeLen (j + 1) := by omega
    rw [hdone] at hpc'; simp only [↓reduceIte] at hpc'
    have hnextB : bfCodeAddr (j + 1) + 32 * bfCodeLen (j + 1) ≤ scratchState := by
      unfold bfCodeAddr bfCodeLen scratchState; interval_cases j <;> decide
    refine ⟨s', hpc', htw', ?_, hreg', ?_, by simpa only [Nat.zero_add, Nat.mul_one] using hex'⟩
    · intro i hi
      by_cases heq : i = bfCodeLen (j + 1) - 1 - 0
      · subst heq; exact hout'
      · rw [readDigest_congr s' s _ (fun k hk => hmem' _
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState at hnextB; omega)]; left; omega)
          (disjFromBfpScratch_low (bfCodeAddr (j + 1) + 32 * i) (by omega) k hk))]
        exact hprev i (by omega)
    · intro w hw hScr; exact hmem' w (by rcases hw with h | h; left; omega; right; omega) hScr
  | succ rem' ih =>
    intro hrem s htw hpc hx3 hx23 hround hcur hnext hhc hr hc hprev
    set idx := bfCodeLen (j + 1) - 1 - (rem' + 1)
    have hx : idx < bfCodeLen (j + 1) := by omega
    have hne : idx + 1 ≠ bfCodeLen (j + 1) := by omega
    have hnxt : idx + 1 = bfCodeLen (j + 1) - 1 - rem' := by omega
    have hcurDisj : bfCodeAddr j + 32 * bfCodeLen j ≤ bfCodeAddr (j + 1) := by
      unfold bfCodeAddr bfCodeLen; interval_cases j <;> decide
    have hnextB : bfCodeAddr (j + 1) + 32 * bfCodeLen (j + 1) ≤ scratchState := by
      unfold bfCodeAddr bfCodeLen scratchState; interval_cases j <;> decide
    rcases fold_c_iter j idx hj hx c r s htw hpc hx3 hx23 hround hcur hnext hhc hr hc with
      ⟨s1, hpc1, hx23_1, htw1, hout1, hreg1, hmem1, hex1⟩
    simp only [hne, ↓reduceIte] at hpc1; rw [hnxt] at hx23_1
    have hs1_pres_saved : ∀ off, (off = offSavedRound ∨ off = offSavedCodeCur ∨ off = offSavedCodeNext ∨ off = offSavedHalfCode) →
        s1.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getMem (BitVec.ofNat 64 (scratchState + off)) := by
      intro off hoff
      apply hmem1 _ _ (not_bfpScratch_saved off hoff)
      have hlt : scratchState + off < 2 ^ 64 := by
        rcases hoff with rfl | rfl | rfl | rfl <;>
          (simp only [scratchState, offSavedRound, offSavedCodeCur, offSavedCodeNext, offSavedHalfCode]; omega)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; right; omega
    rcases ih (by omega) s1 htw1 hpc1
      (by rw [hreg1 .x3 (by unfold Om1FoldCodePresReg; decide), hx3]) hx23_1
      (by rw [hs1_pres_saved offSavedRound (Or.inl rfl), hround])
      (by rw [hs1_pres_saved offSavedCodeCur (Or.inr (Or.inl rfl)), hcur])
      (by rw [hs1_pres_saved offSavedCodeNext (Or.inr (Or.inr (Or.inl rfl))), hnext])
      (by rw [hs1_pres_saved offSavedHalfCode (Or.inr (Or.inr (Or.inr rfl))), hhc])
      (by rw [readDigest_congr s1 s _ (fun k hk => hmem1 _
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offR1; omega)]; right; simp only [scratchState, offR1] at hnextB ⊢; omega)
            (disjFromBfpScratch_r j (by omega) k hk)), hr])
      (fun i hi => by
        rw [readDigest_congr s1 s _ (fun k hk => hmem1 _
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState at hnextB; omega)]; left; omega)
          (disjFromBfpScratch_low (bfCodeAddr j + 32 * i) (by omega) k hk))]
        exact hc i hi)
      (fun i hi => by
        by_cases heq : i = idx
        · subst heq; exact hout1
        · rw [readDigest_congr s1 s _ (fun k hk => hmem1 _
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState at hnextB; omega)]; left; omega)
            (disjFromBfpScratch_low (bfCodeAddr (j + 1) + 32 * i) (by omega) k hk))]
          exact hprev i (by omega)) with
      ⟨s2, hpc2, htw2, hout2, hreg2, hmem2, hex2⟩
    refine ⟨s2, hpc2, htw2, hout2, ?_, ?_, ?_⟩
    · intro reg hreg; rw [hreg2 reg hreg, hreg1 reg hreg]
    · intro w hw hScr
      rw [hmem2 w hw hScr, hmem1 w (by rcases hw with h | h; left; omega; right; omega) hScr]
    · rw [show (22 + bfFoldPairStepCount) * (rem' + 1 + 1) =
            (22 + bfFoldPairStepCount) + (22 + bfFoldPairStepCount) * (rem' + 1) by ring,
          execute_compose_pure hex1, hex2]
      simp only [pure_bind, Execution.charge]

/-- Execute `om1-fold-c` (`idx 455 → 478`) for round `j < 3`. -/
theorem execute_om1_fold_code (j : Nat) (hj : j < 3)
    (c : Fin (bfCodeLen j) → GF256) (r : GF256) (s : MachineState)
    (htw : HasTwiddles (submission.image .opening) s)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 455))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j)
    (hcur : s.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeCur)) = BitVec.ofNat 64 (bfCodeAddr j))
    (hnext : s.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 (bfCodeAddr (j + 1)))
    (hhc : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 (bfCodeLen (j + 1)))
    (hr : readDigest s (scratchState + offR1 + 32 * j) = r.bits)
    (hc : ∀ i (hi : i < bfCodeLen j), readDigest s (bfCodeAddr j + 32 * i) = (c ⟨i, hi⟩).bits) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 478) ∧
      HasTwiddles (submission.image .opening) s' ∧
      (∀ i (hi : i < bfCodeLen (j + 1)),
        readDigest s' (bfCodeAddr (j + 1) + 32 * i) = (bfFold j (by omega) c r ⟨i, hi⟩).bits) ∧
      (∀ reg : Reg, Om1FoldCodePresReg reg → s'.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (w.toNat < bfCodeAddr (j + 1) ∨ bfCodeAddr (j + 1) + 32 * bfCodeLen (j + 1) ≤ w.toNat) →
        ¬ BfFoldPairScratch w →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) (om1FoldCodeSteps j) s false =
        pure ⟨.unfinished, s', om1FoldCodeSteps j, 0⟩ := by
  have hhcPos : 0 < bfCodeLen (j + 1) := by unfold bfCodeLen; interval_cases j <;> decide
  have hf_z23 : fetch (submission.image .opening) s = some (.base (.ADDI .x23 .x0 0x000#12)) :=
    fetch_of_chunk hasSlice_chunkRound2 0 _ s (by decide) (by decide) hpc
  have h1 := execute_step_base (submission.image .opening) s false (.ADDI .x23 .x0 0x000#12) hf_z23 rfl rfl
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = execInstrBr s (.ADDI .x23 .x0 0x000#12) := ⟨_, rfl⟩
  rw [← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 456) := by
    rw [hs1_def]; simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ reg : Reg, reg ≠ .x23 → s1.getReg reg = s.getReg reg := by
    intro reg hr'; rw [hs1_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr']
  have hs1_x23 : s1.getReg .x23 = BitVec.ofNat 64 (bfCodeLen (j + 1) - 1 - (bfCodeLen (j + 1) - 1)) := by
    rw [Nat.sub_self, hs1_def]
    simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq,
      not_false_eq_true, signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]
  rcases execute_fold_c_loop j hj c r (bfCodeLen (j + 1) - 1) (by omega) s1
    ⟨by rw [hs1_reg .x2 (by decide)]; exact htw.1,
     fun k hk => by simp only [MachineState.getMem, hs1_mem]; exact htw.2 k hk⟩
    hs1_pc (by rw [hs1_reg .x3 (by decide), hx3]) hs1_x23
    (by simp only [MachineState.getMem, hs1_mem]; exact hround)
    (by simp only [MachineState.getMem, hs1_mem]; exact hcur)
    (by simp only [MachineState.getMem, hs1_mem]; exact hnext)
    (by simp only [MachineState.getMem, hs1_mem]; exact hhc)
    (by rw [readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem]), hr])
    (fun i hi => by rw [readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem])]; exact hc i hi)
    (fun i hi => by omega) with
    ⟨s2, hpc2, htw2, hout2, hreg2, hmem2, hex2⟩
  refine ⟨s2, hpc2, htw2, hout2, ?_, ?_, ?_⟩
  · intro reg hreg
    rw [hreg2 reg hreg, hs1_reg reg hreg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · intro w hw hScr; rw [hmem2 w hw hScr]; simp only [MachineState.getMem, hs1_mem]
  · have hsteps : om1FoldCodeSteps j = 1 + (22 + bfFoldPairStepCount) * (bfCodeLen (j + 1) - 1 + 1) := by
      unfold om1FoldCodeSteps; rw [Nat.sub_add_cancel hhcPos]
    rw [hsteps, execute_compose_pure h1, hex2]
    simp only [pure_bind, Execution.charge, instructionCycles, ← hsteps]

end CommitGolfCandidate.OpeningRoundFoldLoop
