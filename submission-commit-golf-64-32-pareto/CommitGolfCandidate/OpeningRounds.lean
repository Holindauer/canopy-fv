import CommitGolfCandidate.OpeningRoundSC
import CommitGolfCandidate.OpeningRoundEmitFold
import CommitGolfCandidate.OpeningRoundFoldLoop
import CommitGolfCandidate.OpeningRoundTreeAdv

/-!
# Mode 1 Opening — 4-Round Sumcheck + BaseFold Loop (`idx 255 → 583`)

Composes the four round phases (`OpeningRoundSC`, `OpeningRoundEmitFold`,
`OpeningRoundFoldLoop`, `OpeningRoundTreeAdv`) across rounds `j = 0, 1, 2, 3`.
-/

namespace CommitGolfCandidate.OpeningRounds

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubCoset CommitGolfCandidate.VcrSubFull
open CommitGolfCandidate.CanopySumcheck CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.OpeningRoundSC CommitGolfCandidate.OpeningRoundEmitFold
open CommitGolfCandidate.OpeningRoundFoldLoop CommitGolfCandidate.OpeningRoundTreeAdv

/-- Registers preserved across the entire 4-round loop (excluding `x25`, which advances by `384`). -/
def Om1RoundsPresReg (r : Reg) : Prop :=
  r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧
  r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x20 ∧ r ≠ .x22 ∧
  r ≠ .x23 ∧ r ≠ .x25 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

/-- Step count for one full non-final round `j < 3` (`idx 255 → 255`). -/
def om1RoundSteps (j : Nat) : Nat :=
  om1ScStepCount j + om1EmitFoldSteps j + om1FoldCodeSteps j + om1TreeAdvSteps j

/-- Cycle count for one full non-final round `j < 3` (`idx 255 → 255`). -/
def om1RoundCycles (j : Nat) : Nat :=
  om1ScStepCount j + om1EmitFoldCycles j + om1FoldCodeSteps j + om1TreeAdvCycles j

/-- Oracle call count for one full non-final round `j < 3`. -/
def om1RoundCalls (j : Nat) : Nat := 2 + om1TreeAdvCalls j

/-- Step count for final round `j = 3` (`idx 255 → 583`). -/
def om1FinalRoundSteps : Nat := om1ScStepCount 3 + om1EmitFoldSteps 3 + 40

/-- Cycle count for final round `j = 3` (`idx 255 → 583`). -/
def om1FinalRoundCycles : Nat :=
  om1ScStepCount 3 + om1EmitFoldCycles 3 + (39 + COMPRESSION_CYCLES)

/-- Oracle call count for final round `j = 3` (`2` for `c30, c32` + `1` for `zeta'`). -/
def om1FinalRoundCalls : Nat := 3

/-- Total steps across all 4 rounds (`idx 255 → 583`). -/
def om1AllRoundsSteps : Nat :=
  om1RoundSteps 0 + om1RoundSteps 1 + om1RoundSteps 2 + om1FinalRoundSteps

/-- Total cycles across all 4 rounds (`idx 255 → 583`). -/
def om1AllRoundsCycles : Nat :=
  om1RoundCycles 0 + om1RoundCycles 1 + om1RoundCycles 2 + om1FinalRoundCycles

/-- Total compression oracle calls across all 4 rounds (`idx 255 → 583`). -/
def om1AllRoundsCalls : Nat :=
  om1RoundCalls 0 + om1RoundCalls 1 + om1RoundCalls 2 + om1FinalRoundCalls

private theorem not_scScratch_of_out (w : Word)
    (hw : w.toNat < scratchState ∨ scratchState + 0x480 ≤ w.toNat ∨ w.toNat = scratchState + offSavedProofBase) :
    ¬ Om1ScScratch w := by
  intro h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (simp only [scratchState, offTmpA, offTmpD, offTmpE, offSavedProofBase] at h1 h2 hw; omega)

private theorem not_fvScratch_of_out (w : Word)
    (hw : w.toNat < scratchState ∨ scratchState + 0x480 ≤ w.toNat ∨ w.toNat = scratchState + offSavedProofBase) :
    ¬ FoldVecScratch w := by
  intro h
  rcases h with ⟨h1, h2⟩ | h | h | h | h
  · simp only [scratchState, offTmpA, offTmpB, offSavedProofBase] at h1 h2 hw; omega
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
    simp only [scratchState, offSavedRA, offSavedProofBase] at this hw; omega
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
    simp only [scratchState, offSavedRA2, offSavedProofBase] at this hw; omega
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
    simp only [scratchState, offSavedL, offSavedProofBase] at this hw; omega
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
    simp only [scratchState, offSavedR, offSavedProofBase] at this hw; omega

private theorem not_bfpScratch_of_out (w : Word)
    (hw : w.toNat < scratchState ∨ scratchState + 0x480 ≤ w.toNat ∨ w.toNat = scratchState + offSavedProofBase) :
    ¬ BfFoldPairScratch w := by
  intro h
  rcases h with ⟨h1, h2⟩ | h | h | h | h | ⟨h1, h2⟩
  · simp only [scratchState, offTmpA, offTmpC, offSavedProofBase] at h1 h2 hw; omega
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
    simp only [scratchState, offSavedRA, offSavedProofBase] at this hw; omega
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
    simp only [scratchState, offSavedRA2, offSavedProofBase] at this hw; omega
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
    simp only [scratchState, offSavedL, offSavedProofBase] at this hw; omega
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
    simp only [scratchState, offSavedR, offSavedProofBase] at this hw; omega
  · simp only [scratchState, offTmpE, offSavedProofBase] at h1 h2 hw; omega

private theorem not_rsWord_of_out (w : Word)
    (hw : w.toNat < scratchState ∨ scratchState + 0x480 ≤ w.toNat ∨ w.toNat = scratchState + offSavedProofBase) :
    ¬ IsRoundStateWord w := by
  intro ⟨h1, h2⟩; simp only [scratchState, offSavedProofBase] at h1 h2 hw; omega

private theorem not_scScratch_saved (off : Nat)
    (hoff : off = offTR ∨ off = offSavedRound ∨ off = offSavedCodeCur ∨ off = offSavedCodeNext ∨
            off = offSavedMTNext ∨ off = offSavedHalfMsg ∨ off = offSavedHalfCode)
    (k : Nat) (hk : k < 4) :
    ¬ Om1ScScratch (BitVec.ofNat 64 (scratchState + off + 8 * k)) := by
  intro h
  have hlt : scratchState + off + 8 * k < 2 ^ 64 := by
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offTR, offSavedRound, offSavedCodeCur, offSavedCodeNext,
        offSavedMTNext, offSavedHalfMsg, offSavedHalfCode]; omega)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1 h2
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offTR, offTmpA, offTmpD, offTmpE, offSavedRound,
        offSavedCodeCur, offSavedCodeNext, offSavedMTNext, offSavedHalfMsg, offSavedHalfCode] at h1 h2; omega)

private theorem not_fvScratch_rs (off : Nat)
    (hoff : off = offSavedRound ∨ off = offSavedCodeCur ∨ off = offSavedCodeNext ∨
            off = offSavedMTNext ∨ off = offSavedHalfMsg ∨ off = offSavedHalfCode) :
    ¬ FoldVecScratch (BitVec.ofNat 64 (scratchState + off)) := by
  intro h
  have hlt : scratchState + off < 2 ^ 64 := by
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedRound, offSavedCodeCur, offSavedCodeNext,
        offSavedMTNext, offSavedHalfMsg, offSavedHalfCode]; omega)
  rcases h with ⟨h1, h2⟩ | h | h | h | h
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1 h2
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offTmpA, offTmpB, offSavedRound, offSavedCodeCur, offSavedCodeNext,
        offSavedMTNext, offSavedHalfMsg, offSavedHalfCode] at h1 h2; omega)
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedRA, offSavedRound, offSavedCodeCur, offSavedCodeNext,
        offSavedMTNext, offSavedHalfMsg, offSavedHalfCode] at this; omega)
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedRA2, offSavedRound, offSavedCodeCur, offSavedCodeNext,
        offSavedMTNext, offSavedHalfMsg, offSavedHalfCode] at this; omega)
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedL, offSavedRound, offSavedCodeCur, offSavedCodeNext,
        offSavedMTNext, offSavedHalfMsg, offSavedHalfCode] at this; omega)
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedR, offSavedRound, offSavedCodeCur, offSavedCodeNext,
        offSavedMTNext, offSavedHalfMsg, offSavedHalfCode] at this; omega)

private theorem not_bfpScratch_tr (k : Nat) (hk : k < 4) :
    ¬ BfFoldPairScratch (BitVec.ofNat 64 (scratchState + offTR + 8 * k)) := by
  intro h
  have hlt : scratchState + offTR + 8 * k < 2 ^ 64 := by unfold scratchState offTR; omega
  rcases h with ⟨h1, h2⟩ | h | h | h | h | ⟨h1, h2⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1 h2
    simp only [scratchState, offTR, offTmpA, offTmpC] at h1 h2; omega
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
    simp only [scratchState, offTR, offSavedRA] at this; omega
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
    simp only [scratchState, offTR, offSavedRA2] at this; omega
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
    simp only [scratchState, offTR, offSavedL] at this; omega
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
    simp only [scratchState, offTR, offSavedR] at this; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1 h2
    simp only [scratchState, offTR, offTmpE] at h1 h2; omega

private theorem not_bfpScratch_rs (off : Nat)
    (hoff : off = offSavedRound ∨ off = offSavedCodeCur ∨ off = offSavedCodeNext ∨
            off = offSavedMTNext ∨ off = offSavedHalfMsg ∨ off = offSavedHalfCode) :
    ¬ BfFoldPairScratch (BitVec.ofNat 64 (scratchState + off)) := by
  intro h
  have hlt : scratchState + off < 2 ^ 64 := by
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedRound, offSavedCodeCur, offSavedCodeNext,
        offSavedMTNext, offSavedHalfMsg, offSavedHalfCode]; omega)
  rcases h with ⟨h1, h2⟩ | h | h | h | h | ⟨h1, h2⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1 h2
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offTmpA, offTmpC, offSavedRound, offSavedCodeCur,
        offSavedCodeNext, offSavedMTNext, offSavedHalfMsg, offSavedHalfCode] at h1 h2; omega)
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedRA, offSavedRound, offSavedCodeCur,
        offSavedCodeNext, offSavedMTNext, offSavedHalfMsg, offSavedHalfCode] at this; omega)
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedRA2, offSavedRound, offSavedCodeCur,
        offSavedCodeNext, offSavedMTNext, offSavedHalfMsg, offSavedHalfCode] at this; omega)
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedL, offSavedRound, offSavedCodeCur,
        offSavedCodeNext, offSavedMTNext, offSavedHalfMsg, offSavedHalfCode] at this; omega)
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offSavedR, offSavedRound, offSavedCodeCur,
        offSavedCodeNext, offSavedMTNext, offSavedHalfMsg, offSavedHalfCode] at this; omega)
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1 h2
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [scratchState, offTmpE, offSavedRound, offSavedCodeCur,
        offSavedCodeNext, offSavedMTNext, offSavedHalfMsg, offSavedHalfCode] at h1 h2; omega)

private theorem hasTwiddles_of_mem_eq {s s' : MachineState}
    (htw : HasTwiddles (submission.image .opening) s)
    (hx2 : s'.getReg .x2 = s.getReg .x2)
    (hmem : ∀ w : Word, MEMORY_BYTES - 480 ≤ w.toNat → s'.getMem w = s.getMem w) :
    HasTwiddles (submission.image .opening) s' := by
  have hdb : dataBase (submission.image .opening) = MEMORY_BYTES - 480 := by
    unfold dataBase
    have hlen : (submission.image .opening).data.length = 480 := twiddleData_length
    rw [hlen]; rfl
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  refine ⟨hx2.trans htw.1, fun k hk => ?_⟩
  rw [hmem _ (by rw [hdb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  exact htw.2 k hk

private theorem bf_round_bounds (j : Nat) (hj : j < 3) :
    bfMsgLen (j + 1) ≤ 8 ∧
    bfMsgLen j ≤ 16 ∧
    scratchW0 + 512 ≤ bfCodeAddr j ∧
    bfCodeAddr j + 32 * bfCodeLen j ≤ bfCodeAddr (j + 1) ∧
    bfCodeAddr (j + 1) + 32 * bfCodeLen (j + 1) ≤ bfMtAddr (j + 1) ∧
    bfMtAddr (j + 1) + 64 * bfCodeLen (j + 2) ≤ scratchState ∧
    bfCodeAddr (j + 1) ≤ bfMtAddr (j + 1) + 32 := by
  unfold bfMsgLen bfCodeAddr bfCodeLen bfMtAddr scratchW0 scratchState
  interval_cases j <;> decide

/-- Single non-final round `j < 3` (`idx 255 → 255`). -/
theorem execute_om1_round_step {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (j pPtr : Nat) (hj : j < 3)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 2048 ≤ pPtr) (hpHi : pPtr + 96 ≤ MEMORY_BYTES - 480)
    (tr : Digest) (y W : Fin (bfMsgLen j) → GF256) (c : Fin (bfCodeLen j) → GF256) (s : MachineState)
    (htw : HasTwiddles (submission.image .opening) s)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 255))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j)
    (hcur : s.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeCur)) = BitVec.ofNat 64 (bfCodeAddr j))
    (hnext : s.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 (bfCodeAddr (j + 1)))
    (hmt : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMTNext)) = BitVec.ofNat 64 (bfMtAddr (j + 1)))
    (hhm : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 1)))
    (hhc : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 (bfCodeLen (j + 1)))
    (htr : readDigest s (scratchState + offTR) = tr)
    (hy : ∀ k (hk : k < bfMsgLen j), readDigest s (scratchY0 + 32 * k) = (y ⟨k, hk⟩).bits)
    (hW : ∀ k (hk : k < bfMsgLen j), readDigest s (scratchW0 + 32 * k) = (W ⟨k, hk⟩).bits)
    (hc : ∀ i (hi : i < bfCodeLen j), readDigest s (bfCodeAddr j + 32 * i) = (c ⟨i, hi⟩).bits) :
    let c0 := (scCoeff0 j (by omega) y W).bits
    let c2 := (scCoeff2 j (by omega) y W).bits
    let rD := combine compress (combine compress tr c0) c2
    let r : GF256 := ⟨rD⟩
    let c1 := bfFold j (by omega) c r
    let rt1 := cosetTreeRoot compress (j + 1) (by omega) c1
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 255) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 96) ∧
      HasTwiddles (submission.image .opening) s' ∧
      readDigest s' pPtr = c0 ∧
      readDigest s' (pPtr + 32) = c2 ∧
      readDigest s' (pPtr + 64) = rt1 ∧
      readDigest s' (scratchState + offTR) = combine compress rD rt1 ∧
      (∀ k (hk : k < bfMsgLen (j + 1)), readDigest s' (scratchY0 + 32 * k) = (bfFoldMsg j (by omega) y r ⟨k, hk⟩).bits) ∧
      (∀ k (hk : k < bfMsgLen (j + 1)), readDigest s' (scratchW0 + 32 * k) = (bfFoldMsg j (by omega) W r ⟨k, hk⟩).bits) ∧
      (∀ i (hi : i < bfCodeLen (j + 1)), readDigest s' (bfCodeAddr (j + 1) + 32 * i) = (c1 ⟨i, hi⟩).bits) ∧
      (∀ u, 1 ≤ u → u < 2 * bfCodeLen (j + 2) →
        readDigest s' (bfMtAddr (j + 1) + 32 * u) = cosetNode compress (j + 1) (by omega) c1 u) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 (j + 1) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeCur)) = BitVec.ofNat 64 (bfCodeAddr (j + 1)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 (bfCodeAddr (j + 2)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedMTNext)) = BitVec.ofNat 64 (bfMtAddr (j + 2)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 2)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 (bfCodeLen (j + 2)) ∧
      (∀ reg : Reg, Om1RoundsPresReg reg → s'.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchY0 ∨ scratchW0 + 512 ≤ w.toNat) →
        (w.toNat < bfCodeAddr (j + 1) ∨ bfMtAddr (j + 1) + 64 * bfCodeLen (j + 2) ≤ w.toNat) →
        (w.toNat < scratchState ∨ scratchState + 0x480 ≤ w.toNat ∨ w.toNat = scratchState + offSavedProofBase) →
        (w.toNat < pPtr ∨ pPtr + 96 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) (om1RoundSteps j) s false) =
        pure ⟨.unfinished, s', om1RoundCycles j, om1RoundCalls j⟩ := by
  intro c0 c2 rD r c1 rt1
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  obtain ⟨hml1, hml0, hcl0_lo, hcl0_hi, hcl1_hi, hmt1_hi, hmt1_lo⟩ := bf_round_bounds j hj
  -- Phase 1: SC [255 → 350]
  rcases execute_om1_sc j (by omega) y W s hpc hx3 hhm hy hW with
    ⟨s1, h1_pc, h1_c0, h1_c2, h1_reg, h1_mem, h1_ex⟩
  have h1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h1_reg .x3 (by unfold Om1ScPresReg; decide), hx3]
  have h1_x21 : s1.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [h1_reg .x21 (by unfold Om1ScPresReg; decide), hx21]
  have h1_x25 : s1.getReg .x25 = BitVec.ofNat 64 pPtr := by
    rw [h1_reg .x25 (by unfold Om1ScPresReg; decide), hx25]
  have h1_saved : ∀ off, (off = offSavedRound ∨ off = offSavedCodeCur ∨ off = offSavedCodeNext ∨
      off = offSavedMTNext ∨ off = offSavedHalfMsg ∨ off = offSavedHalfCode) →
      s1.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getMem (BitVec.ofNat 64 (scratchState + off)) := by
    intro off hoff
    have h := h1_mem _ (not_scScratch_saved off (Or.inr hoff) 0 (by omega))
    simpa only [Nat.mul_zero, Nat.add_zero] using h
  -- Phase 2: Emit + Fold [350 → 455]
  rcases execute_om1_emit_fold impl compress hcomp j pPtr (by omega) hpA hpLo (by omega)
    tr c0 c2 y W s1 h1_pc h1_x3 h1_x21 h1_x25
    (by rw [h1_saved _ (Or.inl rfl), hround])
    (by rw [h1_saved _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hhm])
    (by rw [readDigest_congr s1 s _ (fun k hk => h1_mem _ (not_scScratch_saved offTR (Or.inl rfl) k hk)), htr])
    h1_c0 h1_c2
    (fun k hk => by
      rw [readDigest_congr s1 s _ (fun m hm => h1_mem _ (not_scScratch_of_out _ (Or.inl (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; unfold scratchY0 scratchState; omega))))]
      exact hy k hk)
    (fun k hk => by
      rw [readDigest_congr s1 s _ (fun m hm => h1_mem _ (not_scScratch_of_out _ (Or.inl (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; unfold scratchW0 scratchState; omega))))]
      exact hW k hk) with
    ⟨s2, h2_pc, h2_x25, h2_c0, h2_c2, h2_tr, h2_r, h2_y, h2_W, h2_reg, h2_mem, h2_ex⟩
  have hjne3 : j ≠ 3 := by omega
  simp only [hjne3, ↓reduceIte] at h2_pc
  have h2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h2_reg .x3 (by unfold Om1EmitFoldPresReg; decide), h1_x3]
  have h2_x21 : s2.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [h2_reg .x21 (by unfold Om1EmitFoldPresReg; decide), h1_x21]
  have h2_saved : ∀ off, (off = offSavedRound ∨ off = offSavedCodeCur ∨ off = offSavedCodeNext ∨
      off = offSavedMTNext ∨ off = offSavedHalfMsg ∨ off = offSavedHalfCode) →
      s2.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getMem (BitVec.ofNat 64 (scratchState + off)) := by
    intro off hoff
    have hoffLo : 0x320 ≤ off ∧ off < 2048 := by
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [offSavedRound, offSavedCodeCur, offSavedCodeNext, offSavedMTNext, offSavedHalfMsg, offSavedHalfCode]; omega)
    have hlt64 : scratchState + off < 2 ^ 64 := by unfold scratchState; omega
    have htn : (BitVec.ofNat 64 (scratchState + off)).toNat = scratchState + off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    rw [h2_mem _
      (Or.inr (by rw [htn]; unfold scratchCompress scratchState; omega))
      (Or.inr (by rw [htn]; unfold scratchY0 scratchState; omega))
      (Or.inr (by rw [htn]; unfold scratchW0 scratchState; omega))
      (Or.inr (by rw [htn]; unfold scratchState offTR; omega))
      (Or.inr (by rw [htn]; unfold scratchState offR1; omega))
      (Or.inl (by rw [htn]; omega))
      (not_fvScratch_rs off hoff), h1_saved off hoff]
  have h2_tw : HasTwiddles (submission.image .opening) s2 :=
    hasTwiddles_of_mem_eq htw
      (by rw [h2_reg .x2 (by unfold Om1EmitFoldPresReg; decide), h1_reg .x2 (by unfold Om1ScPresReg; decide)])
      (fun w hw => by
        rw [h2_mem w (Or.inr (by unfold scratchCompress; omega))
          (Or.inr (by unfold scratchY0; omega)) (Or.inr (by unfold scratchW0; omega))
          (Or.inr (by unfold scratchState offTR; omega)) (Or.inr (by unfold scratchState offR1; omega))
          (Or.inr (by omega)) (not_fvScratch_of_out w (Or.inr (Or.inl (by unfold scratchState; omega)))),
          h1_mem w (not_scScratch_of_out w (Or.inr (Or.inl (by unfold scratchState; omega))))])
  -- Phase 3a: Fold code [455 → 478]
  rcases execute_om1_fold_code j hj c r s2 h2_tw h2_pc h2_x3
    (by rw [h2_saved _ (Or.inl rfl), hround])
    (by rw [h2_saved _ (Or.inr (Or.inl rfl)), hcur])
    (by rw [h2_saved _ (Or.inr (Or.inr (Or.inl rfl))), hnext])
    (by rw [h2_saved _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), hhc])
    h2_r
    (fun i hi => by
      rw [readDigest_congr s2 s _ (fun k hk => by
        have hlt64 : bfCodeAddr j + 32 * i + 8 * k < 2 ^ 64 := by unfold scratchState at hmt1_hi; omega
        have htn : (BitVec.ofNat 64 (bfCodeAddr j + 32 * i + 8 * k)).toNat = bfCodeAddr j + 32 * i + 8 * k := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
        have hloS : bfCodeAddr j + 32 * i + 8 * k < scratchState := by omega
        rw [h2_mem _
          (Or.inr (by rw [htn]; unfold scratchCompress scratchW0 at *; omega))
          (Or.inr (by rw [htn]; unfold scratchY0 scratchW0 at *; omega))
          (Or.inr (by rw [htn]; omega))
          (Or.inl (by rw [htn]; omega))
          (Or.inl (by rw [htn]; omega))
          (Or.inl (by rw [htn]; omega))
          (not_fvScratch_of_out _ (Or.inl (by rw [htn]; exact hloS))),
          h1_mem _ (not_scScratch_of_out _ (Or.inl (by rw [htn]; exact hloS)))])]
      exact hc i hi) with
    ⟨s3, h3_pc, h3_tw, h3_c1, h3_reg, h3_mem, h3_ex⟩
  have h3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h3_reg .x3 (by unfold Om1FoldCodePresReg; decide), h2_x3]
  have h3_x21 : s3.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [h3_reg .x21 (by unfold Om1FoldCodePresReg; decide), h2_x21]
  have h3_x25 : s3.getReg .x25 = BitVec.ofNat 64 (pPtr + 64) := by
    rw [h3_reg .x25 (by unfold Om1FoldCodePresReg; decide), h2_x25]
  have h3_saved : ∀ off, (off = offSavedRound ∨ off = offSavedCodeCur ∨ off = offSavedCodeNext ∨
      off = offSavedMTNext ∨ off = offSavedHalfMsg ∨ off = offSavedHalfCode) →
      s3.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getMem (BitVec.ofNat 64 (scratchState + off)) := by
    intro off hoff
    have hlt64 : scratchState + off < 2 ^ 64 := by
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [scratchState, offSavedRound, offSavedCodeCur, offSavedCodeNext, offSavedMTNext, offSavedHalfMsg, offSavedHalfCode]; omega)
    have h32 := h3_mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega))
      (not_bfpScratch_rs off hoff)
    rw [h32, h2_saved off hoff]
  -- Phase 3b: Coset tree + emit rt_{j+1} + advance [478 → 255]
  rcases execute_om1_tree_adv impl compress hcomp j (pPtr + 64) hj (by omega)
    (Nat.le_trans hpLo (Nat.le_add_right _ _)) (by omega)
    rD c1 s3 h3_pc h3_x3 h3_x21 h3_x25
    (by rw [h3_saved _ (Or.inl rfl), hround])
    (by rw [h3_saved _ (Or.inr (Or.inr (Or.inl rfl))), hnext])
    (by rw [h3_saved _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hmt])
    (by rw [h3_saved _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hhm])
    (by rw [h3_saved _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), hhc])
    (by rw [readDigest_congr s3 s2 _ (fun k hk => h3_mem _
          (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)]
                      exact Nat.le_trans (Nat.le_trans hcl1_hi (Nat.le_trans (Nat.le_add_right _ _) hmt1_hi))
                        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
          (not_bfpScratch_tr k hk)), h2_tr])
    h3_c1 with
    ⟨s4, h4_pc, h4_x25, h4_mt1, h4_rt1, h4_tr, h4_r, h4_cc, h4_cn, h4_mn, h4_hm, h4_hc, h4_reg, h4_mem, h4_ex⟩
  have h4_tw : HasTwiddles (submission.image .opening) s4 :=
    hasTwiddles_of_mem_eq h3_tw
      (h4_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (fun w hw => h4_mem w
        (Or.inr (by unfold scratchCompress; omega))
        (Or.inr (by unfold scratchState at hmt1_hi; omega))
        (Or.inr (by unfold scratchState offTR; omega))
        (Or.inr (by omega))
        (not_rsWord_of_out w (Or.inr (Or.inl (by unfold scratchState; omega)))))
  have hPgeC : scratchCompress + 64 ≤ pPtr := by simp only [scratchCompress, scratchState] at hpLo ⊢; omega
  have hPgeTR : scratchState + offTR + 32 ≤ pPtr := by simp only [scratchState, offTR] at hpLo ⊢; omega
  have hPgeS : scratchState + 0x480 ≤ pPtr := by simp only [scratchState] at hpLo ⊢; omega
  refine ⟨s4, h4_pc, ?_, h4_tw, ?_, ?_, h4_rt1, h4_tr, ?_, ?_, ?_, h4_mt1, h4_r, h4_cc, h4_cn, h4_mn, h4_hm, h4_hc, ?_, ?_, ?_⟩
  · rw [h4_x25]
  · rw [readDigest_congr s4 s2 _ (fun k hk => by
      have hlt64 : pPtr + 8 * k < 2 ^ 64 := by omega
      have htn : (BitVec.ofNat 64 (pPtr + 8 * k)).toNat = pPtr + 8 * k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      rw [h4_mem _ (Or.inr (by rw [htn]; exact Nat.le_trans hPgeC (Nat.le_add_right _ _)))
        (Or.inr (by rw [htn]; omega))
        (Or.inr (by rw [htn]; exact Nat.le_trans hPgeTR (Nat.le_add_right _ _)))
        (Or.inl (by rw [htn]; omega))
        (not_rsWord_of_out _ (Or.inr (Or.inl (by rw [htn]; exact Nat.le_trans hPgeS (Nat.le_add_right _ _))))),
        h3_mem _ (Or.inr (by rw [htn]; omega))
          (not_bfpScratch_of_out _ (Or.inr (Or.inl (by rw [htn]; exact Nat.le_trans hPgeS (Nat.le_add_right _ _)))))]), h2_c0]
  · rw [readDigest_congr s4 s2 _ (fun k hk => by
      have hlt64 : pPtr + 32 + 8 * k < 2 ^ 64 := by omega
      have htn : (BitVec.ofNat 64 (pPtr + 32 + 8 * k)).toNat = pPtr + 32 + 8 * k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      rw [h4_mem _ (Or.inr (by rw [htn]; exact Nat.le_trans hPgeC (by omega)))
        (Or.inr (by rw [htn]; omega))
        (Or.inr (by rw [htn]; exact Nat.le_trans hPgeTR (by omega)))
        (Or.inl (by rw [htn]; omega))
        (not_rsWord_of_out _ (Or.inr (Or.inl (by rw [htn]; exact Nat.le_trans hPgeS (by omega))))),
        h3_mem _ (Or.inr (by rw [htn]; omega))
          (not_bfpScratch_of_out _ (Or.inr (Or.inl (by rw [htn]; exact Nat.le_trans hPgeS (by omega)))))]), h2_c2]
  · intro k hk
    rw [readDigest_congr s4 s2 _ (fun m hm => by
      have hlt64 : scratchY0 + 32 * k + 8 * m < 2 ^ 64 := by unfold scratchY0; omega
      have htn : (BitVec.ofNat 64 (scratchY0 + 32 * k + 8 * m)).toNat = scratchY0 + 32 * k + 8 * m := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      have hlo : scratchY0 + 32 * k + 8 * m < scratchW0 + 512 := by unfold scratchY0 scratchW0; omega
      rw [h4_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchY0; omega))
        (Or.inl (by rw [htn]; omega)) (Or.inl (by rw [htn]; unfold scratchY0 scratchState offTR; omega))
        (Or.inl (by rw [htn]; omega)) (not_rsWord_of_out _ (Or.inl (by rw [htn]; unfold scratchY0 scratchState; omega))),
        h3_mem _ (Or.inl (by rw [htn]; omega)) (not_bfpScratch_of_out _ (Or.inl (by rw [htn]; unfold scratchY0 scratchState; omega)))]), h2_y k hk]
  · intro k hk
    rw [readDigest_congr s4 s2 _ (fun m hm => by
      have hlt64 : scratchW0 + 32 * k + 8 * m < 2 ^ 64 := by unfold scratchW0; omega
      have htn : (BitVec.ofNat 64 (scratchW0 + 32 * k + 8 * m)).toNat = scratchW0 + 32 * k + 8 * m := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      have hkm : 32 * k + 8 * m < 512 := by omega
      have hlo : scratchW0 + 32 * k + 8 * m < scratchW0 + 512 := by rw [Nat.add_assoc]; exact Nat.add_lt_add_left hkm scratchW0
      rw [h4_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchW0; omega))
        (Or.inl (by rw [htn]; omega))
        (Or.inl (by rw [htn]; exact Nat.lt_of_lt_of_le hlo (by show scratchW0 + 512 ≤ scratchState + offTR; decide)))
        (Or.inl (by rw [htn]; exact Nat.lt_of_lt_of_le hlo (Nat.le_trans (by show scratchW0 + 512 ≤ scratchState + 2048; decide) (Nat.le_trans hpLo (Nat.le_add_right _ _)))))
        (not_rsWord_of_out _ (Or.inl (by rw [htn]; unfold scratchW0 scratchState; omega))),
        h3_mem _ (Or.inl (by rw [htn]; omega)) (not_bfpScratch_of_out _ (Or.inl (by rw [htn]; unfold scratchW0 scratchState; omega)))]), h2_W k hk]
  · intro i hi
    rw [readDigest_congr s4 s3 _ (fun k hk => by
      have hlt64 : bfCodeAddr (j + 1) + 32 * i + 8 * k < 2 ^ 64 := by unfold scratchState at hmt1_hi; omega
      have htn : (BitVec.ofNat 64 (bfCodeAddr (j + 1) + 32 * i + 8 * k)).toNat = bfCodeAddr (j + 1) + 32 * i + 8 * k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      have hltS : bfCodeAddr (j + 1) + 32 * i + 8 * k < scratchState := by omega
      have hgeC : scratchCompress + 64 ≤ bfCodeAddr (j + 1) + 32 * i + 8 * k :=
        Nat.le_trans (by simp only [scratchCompress, scratchW0]; omega)
          (Nat.le_trans hcl0_lo (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hcl0_hi (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
      exact h4_mem _ (Or.inr (by rw [htn]; exact hgeC))
        (Or.inl (by rw [htn]; omega))
        (Or.inl (by rw [htn]; exact Nat.lt_of_lt_of_le hltS (Nat.le_add_right _ _)))
        (Or.inl (by rw [htn]; exact Nat.lt_of_lt_of_le hltS (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hpLo (Nat.le_add_right _ _)))))
        (not_rsWord_of_out _ (Or.inl (by rw [htn]; exact hltS)))), h3_c1 i hi]
  · intro reg hreg
    rcases hreg with ⟨h1', h5', h6', h7', h10', h11', h12', h13', h14', h15', h16', h17', h20', h22', h23', h25', h28', h29', h30', h31'⟩
    rw [h4_reg reg h1' h5' h6' h7' h10' h11' h12' h13' h14' h15' h16' h20' h22' h23' h25' h29',
        h3_reg reg ⟨h1', h5', h6', h7', h10', h11', h12', h13', h14', h15', h16', h17', h20', h22', h23', h28', h29', h30', h31'⟩,
        h2_reg reg ⟨h1', h5', h6', h7', h10', h11', h12', h13', h14', h15', h16', h17', h20', h22', h25', h28', h29', h30', h31'⟩,
        h1_reg reg ⟨h1', h5', h6', h7', h10', h11', h12', h13', h14', h15', h16', h17', h20', h22', h28', h29', h30', h31'⟩]
  · intro w hC hYW hCMT hS hP
    have hTR : w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat := by
      rcases hS with h | h | h
      · exact Or.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
      · exact Or.inr (Nat.le_trans (by simp only [scratchState, offTR]; omega) h)
      · exact Or.inr (by simp only [scratchState, offTR, offSavedProofBase] at *; omega)
    have hR1 : w.toNat < scratchState + offR1 + 32 * j ∨ scratchState + offR1 + 32 * j + 32 ≤ w.toNat := by
      rcases hS with h | h | h
      · exact Or.inl (Nat.lt_of_lt_of_le h (by simp only [scratchState, offR1]; omega))
      · exact Or.inr (Nat.le_trans (by simp only [scratchState, offR1]; omega) h)
      · exact Or.inr (by simp only [scratchState, offR1, offSavedProofBase] at *; omega)
    rw [h4_mem w hC (by rcases hCMT with h | h; left; omega; right; exact h)
          hTR (by rcases hP with h | h; left; omega; right; omega) (not_rsWord_of_out w hS),
        h3_mem w (by rcases hCMT with h | h; left; exact h; right; omega) (not_bfpScratch_of_out w hS),
        h2_mem w hC (by rcases hYW with h | h; left; exact h; right; exact Nat.le_trans (by simp only [scratchY0, scratchW0]; omega) h)
          (by rcases hYW with h | h; left; exact Nat.lt_of_lt_of_le h (by simp only [scratchY0, scratchW0]; omega); right; exact Nat.le_trans (by omega) h)
          hTR hR1 (by rcases hP with h | h; left; exact h; right; omega) (not_fvScratch_of_out w hS),
        h1_mem w (not_scScratch_of_out w hS)]
  · rw [show om1RoundSteps j = om1ScStepCount j + (om1EmitFoldSteps j + (om1FoldCodeSteps j + om1TreeAdvSteps j)) by
          unfold om1RoundSteps; omega,
        execute_compose_pure h1_ex, simulateQ_bind, execute_add, simulateQ_bind, h2_ex, pure_bind]
    simp only [resume, ↓reduceIte]
    rw [simulateQ_bind, execute_compose_pure h3_ex, simulateQ_bind, h4_ex]
    simp only [pure_bind, simulateQ_pure, Execution.charge]
    congr 1; congr 1
    · unfold om1RoundCycles; omega
    · unfold om1RoundCalls; omega

/-- Final round `j = 3` (`idx 255 → 583`). -/
theorem execute_om1_round_final {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (pPtr : Nat)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 2048 ≤ pPtr) (hpHi : pPtr + 96 ≤ MEMORY_BYTES)
    (tr : Digest) (y W : Fin (bfMsgLen 3) → GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 255))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 3)
    (hhm : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen 4))
    (htr : readDigest s (scratchState + offTR) = tr)
    (hy : ∀ k (hk : k < bfMsgLen 3), readDigest s (scratchY0 + 32 * k) = (y ⟨k, hk⟩).bits)
    (hW : ∀ k (hk : k < bfMsgLen 3), readDigest s (scratchW0 + 32 * k) = (W ⟨k, hk⟩).bits) :
    let c0 := (scCoeff0 3 (by omega) y W).bits
    let c2 := (scCoeff2 3 (by omega) y W).bits
    let rD := combine compress (combine compress tr c0) c2
    let y4 := bfFoldMsg 3 (by omega) y ⟨rD⟩
    let zeta' := (y4 ⟨0, by unfold bfMsgLen; decide⟩).bits
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 583) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 96) ∧
      readDigest s' pPtr = c0 ∧
      readDigest s' (pPtr + 32) = c2 ∧
      readDigest s' (pPtr + 64) = zeta' ∧
      readDigest s' (scratchState + offTR) = combine compress rD zeta' ∧
      (∀ reg : Reg, Om1RoundsPresReg reg → s'.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchY0 ∨ scratchW0 + 512 ≤ w.toNat) →
        (w.toNat < scratchState ∨ scratchState + 0x480 ≤ w.toNat ∨ w.toNat = scratchState + offSavedProofBase) →
        (w.toNat < pPtr ∨ pPtr + 96 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) om1FinalRoundSteps s false) =
        pure ⟨.unfinished, s', om1FinalRoundCycles, om1FinalRoundCalls⟩ := by
  intro c0 c2 rD y4 zeta'
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  rcases execute_om1_sc 3 (by omega) y W s hpc hx3 hhm hy hW with
    ⟨s1, h1_pc, h1_c0, h1_c2, h1_reg, h1_mem, h1_ex⟩
  have h1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [h1_reg .x3 (by unfold Om1ScPresReg; decide), hx3]
  have h1_x21 : s1.getReg .x21 = BitVec.ofNat 64 scratchCompress := by rw [h1_reg .x21 (by unfold Om1ScPresReg; decide), hx21]
  have h1_x25 : s1.getReg .x25 = BitVec.ofNat 64 pPtr := by rw [h1_reg .x25 (by unfold Om1ScPresReg; decide), hx25]
  rcases execute_om1_emit_fold impl compress hcomp 3 pPtr (by omega) hpA hpLo (by omega)
    tr c0 c2 y W s1 h1_pc h1_x3 h1_x21 h1_x25
    (by rw [show scratchState + offSavedRound = scratchState + offSavedRound + 8 * 0 by omega,
            h1_mem _ (not_scScratch_saved offSavedRound (Or.inr (Or.inl rfl)) 0 (by omega))]; exact hround)
    (by rw [show scratchState + offSavedHalfMsg = scratchState + offSavedHalfMsg + 8 * 0 by omega,
            h1_mem _ (not_scScratch_saved offSavedHalfMsg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) 0 (by omega))]; exact hhm)
    (by rw [readDigest_congr s1 s _ (fun k hk => h1_mem _ (not_scScratch_saved offTR (Or.inl rfl) k hk)), htr])
    h1_c0 h1_c2
    (fun k hk => by
      rw [readDigest_congr s1 s _ (fun m hm => h1_mem _ (not_scScratch_of_out _ (Or.inl (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0 bfMsgLen at *; omega)]; unfold scratchY0 scratchState bfMsgLen at *; omega))))]
      exact hy k hk)
    (fun k hk => by
      rw [readDigest_congr s1 s _ (fun m hm => h1_mem _ (not_scScratch_of_out _ (Or.inl (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0 bfMsgLen at *; omega)]; unfold scratchW0 scratchState bfMsgLen at *; omega))))]
      exact hW k hk) with
    ⟨s2, h2_pc, h2_x25, h2_c0, h2_c2, h2_tr, _, h2_y, _, h2_reg, h2_mem, h2_ex⟩
  simp only [↓reduceIte] at h2_pc
  rcases execute_om1_round_last impl compress hcomp (pPtr + 64) (by omega) (by omega) (by omega)
    rD zeta' s2 h2_pc
    (by rw [h2_reg .x3 (by unfold Om1EmitFoldPresReg; decide), h1_x3])
    (by rw [h2_reg .x21 (by unfold Om1EmitFoldPresReg; decide), h1_x21])
    h2_x25 h2_tr (by simpa only [Nat.mul_zero, Nat.add_zero] using h2_y 0 (by unfold bfMsgLen; decide)) with
    ⟨s3, h3_pc, h3_x25, h3_zeta, h3_tr, h3_reg, h3_mem, h3_ex⟩
  refine ⟨s3, h3_pc, ?_, ?_, ?_, h3_zeta, h3_tr, ?_, ?_, ?_⟩
  · rw [h3_x25]
  · rw [readDigest_congr s3 s2 _ (fun k hk => by
      have hlt64 : pPtr + 8 * k < 2 ^ 64 := by omega
      have htn : (BitVec.ofNat 64 (pPtr + 8 * k)).toNat = pPtr + 8 * k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      exact h3_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchState at *; omega))
        (Or.inr (by rw [htn]; unfold scratchState offTR at *; omega)) (Or.inl (by rw [htn]; omega))), h2_c0]
  · rw [readDigest_congr s3 s2 _ (fun k hk => by
      have hlt64 : pPtr + 32 + 8 * k < 2 ^ 64 := by omega
      have htn : (BitVec.ofNat 64 (pPtr + 32 + 8 * k)).toNat = pPtr + 32 + 8 * k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      exact h3_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchState at *; omega))
        (Or.inr (by rw [htn]; unfold scratchState offTR at *; omega)) (Or.inl (by rw [htn]; omega))), h2_c2]
  · intro reg hreg
    rcases hreg with ⟨h1', h5', h6', h7', h10', h11', h12', h13', h14', h15', h16', h17', h20', h22', _, h25', h28', h29', h30', h31'⟩
    rw [h3_reg reg h5' h6' h10' h11' h12' h13' h22' h25',
        h2_reg reg ⟨h1', h5', h6', h7', h10', h11', h12', h13', h14', h15', h16', h17', h20', h22', h25', h28', h29', h30', h31'⟩,
        h1_reg reg ⟨h1', h5', h6', h7', h10', h11', h12', h13', h14', h15', h16', h17', h20', h22', h28', h29', h30', h31'⟩]
  · intro w hC hYW hS hP
    have hTR : w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat := by
      rcases hS with h | h | h
      · exact Or.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
      · exact Or.inr (Nat.le_trans (by simp only [scratchState, offTR]; omega) h)
      · exact Or.inr (by simp only [scratchState, offTR, offSavedProofBase] at *; omega)
    have hR1 : w.toNat < scratchState + offR1 + 32 * 3 ∨ scratchState + offR1 + 32 * 3 + 32 ≤ w.toNat := by
      rcases hS with h | h | h
      · exact Or.inl (Nat.lt_of_lt_of_le h (by simp only [scratchState, offR1]; omega))
      · exact Or.inr (Nat.le_trans (by simp only [scratchState, offR1]; omega) h)
      · exact Or.inr (by simp only [scratchState, offR1, offSavedProofBase] at *; omega)
    rw [h3_mem w hC hTR (by rcases hP with h | h; left; omega; right; omega),
        h2_mem w hC (by rcases hYW with h | h; left; exact h; right; exact Nat.le_trans (by simp only [scratchY0, scratchW0, bfMsgLen]; omega) h)
          (by rcases hYW with h | h
              · exact Or.inl (Nat.lt_of_lt_of_le h (by simp only [scratchY0, scratchW0]; omega))
              · exact Or.inr (Nat.le_trans (Nat.add_le_add_left (by simp only [bfMsgLen]; decide) scratchW0) h))
          hTR hR1 (by rcases hP with h | h; left; exact h; right; omega) (not_fvScratch_of_out w hS),
        h1_mem w (not_scScratch_of_out w hS)]
  · rw [show om1FinalRoundSteps = om1ScStepCount 3 + (om1EmitFoldSteps 3 + 40) by unfold om1FinalRoundSteps; omega,
        execute_compose_pure h1_ex, simulateQ_bind, execute_add, simulateQ_bind, h2_ex, pure_bind]
    simp only [resume, ↓reduceIte]
    rw [simulateQ_bind, h3_ex]
    simp only [pure_bind, simulateQ_pure, Execution.charge]
    have hc : om1ScStepCount 3 + (om1EmitFoldCycles 3 + (39 + COMPRESSION_CYCLES)) = om1FinalRoundCycles := by
      unfold om1FinalRoundCycles; omega
    rw [hc]; rfl

/-- Full 4-round Mode 1 sumcheck + BaseFold execution (`idx 255 → 583`).
Produces all 12 emitted digests (`c00..zeta'`), `trFinal` at `scratchState + offTR`,
and all 4 codewords `c0..c3` and coset Merkle trees `MT0..MT3` in scratch RAM. -/
theorem execute_om1_rounds {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (pPtr : Nat)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 2048 ≤ pPtr) (hpHi : pPtr + 384 ≤ MEMORY_BYTES - 480)
    (gamma : Digest) (y0 W0 : Fin 16 → GF256) (c0 : Fin 64 → GF256) (s : MachineState)
    (htw : HasTwiddles (submission.image .opening) s)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 255))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 0)
    (hcur : s.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeCur)) = BitVec.ofNat 64 2048)
    (hnext : s.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 6144)
    (hmt : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMTNext)) = BitVec.ofNat 64 7168)
    (hhm : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 8)
    (hhc : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 32)
    (htr : readDigest s (scratchState + offTR) = gamma)
    (hy0 : ∀ k (hk : k < 16), readDigest s (scratchY0 + 32 * k) = (y0 ⟨k, hk⟩).bits)
    (hW0 : ∀ k (hk : k < 16), readDigest s (scratchW0 + 32 * k) = (W0 ⟨k, hk⟩).bits)
    (hc0 : ∀ i (hi : i < 64), readDigest s (scratchC0 + 32 * i) = (c0 ⟨i, hi⟩).bits)
    (hmt0 : ∀ u, 1 ≤ u → u < 64 → readDigest s (scratchMT0 + 32 * u) = cosetNode compress 0 (by omega) c0 u) :
    let c00 := gfToDigest (scCoeff0 0 (by omega) y0 W0)
    let c02 := gfToDigest (scCoeff2 0 (by omega) y0 W0)
    let r1 := combine compress (combine compress gamma c00) c02
    let y1 := bfFoldMsg 0 (by omega) y0 (digestToGF r1)
    let W1 := bfFoldMsg 0 (by omega) W0 (digestToGF r1)
    let c1 : Fin 32 → GF256 := bfFold 0 (by omega) c0 (digestToGF r1)
    let rt1 := cosetTreeRoot compress 1 (by omega) c1
    let st1 := combine compress r1 rt1
    let c10 := gfToDigest (scCoeff0 1 (by omega) y1 W1)
    let c12 := gfToDigest (scCoeff2 1 (by omega) y1 W1)
    let r2 := combine compress (combine compress st1 c10) c12
    let y2 := bfFoldMsg 1 (by omega) y1 (digestToGF r2)
    let W2 := bfFoldMsg 1 (by omega) W1 (digestToGF r2)
    let c2 : Fin 16 → GF256 := bfFold 1 (by omega) c1 (digestToGF r2)
    let rt2 := cosetTreeRoot compress 2 (by omega) c2
    let st2 := combine compress r2 rt2
    let c20 := gfToDigest (scCoeff0 2 (by omega) y2 W2)
    let c22 := gfToDigest (scCoeff2 2 (by omega) y2 W2)
    let r3 := combine compress (combine compress st2 c20) c22
    let y3 := bfFoldMsg 2 (by omega) y2 (digestToGF r3)
    let W3 := bfFoldMsg 2 (by omega) W2 (digestToGF r3)
    let c3 : Fin 8 → GF256 := bfFold 2 (by omega) c2 (digestToGF r3)
    let rt3 := cosetTreeRoot compress 3 (by omega) c3
    let st3 := combine compress r3 rt3
    let c30 := gfToDigest (scCoeff0 3 (by omega) y3 W3)
    let c32 := gfToDigest (scCoeff2 3 (by omega) y3 W3)
    let r4 := combine compress (combine compress st3 c30) c32
    let y4 := bfFoldMsg 3 (by omega) y3 (digestToGF r4)
    let zeta' := gfToDigest (y4 ⟨0, by unfold bfMsgLen; decide⟩)
    let trFinal := combine compress r4 zeta'
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 583) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 384) ∧
      readDigest s' pPtr = c00 ∧
      readDigest s' (pPtr + 32) = c02 ∧
      readDigest s' (pPtr + 64) = rt1 ∧
      readDigest s' (pPtr + 96) = c10 ∧
      readDigest s' (pPtr + 128) = c12 ∧
      readDigest s' (pPtr + 160) = rt2 ∧
      readDigest s' (pPtr + 192) = c20 ∧
      readDigest s' (pPtr + 224) = c22 ∧
      readDigest s' (pPtr + 256) = rt3 ∧
      readDigest s' (pPtr + 288) = c30 ∧
      readDigest s' (pPtr + 320) = c32 ∧
      readDigest s' (pPtr + 352) = zeta' ∧
      readDigest s' (scratchState + offTR) = trFinal ∧
      (∀ i (hi : i < 64), readDigest s' (bfCodeAddr 0 + 32 * i) = (c0 ⟨i, hi⟩).bits) ∧
      (∀ u, 1 ≤ u → u < 64 → readDigest s' (bfMtAddr 0 + 32 * u) = cosetNode compress 0 (by omega) c0 u) ∧
      (∀ i (hi : i < 32), readDigest s' (bfCodeAddr 1 + 32 * i) = (c1 ⟨i, hi⟩).bits) ∧
      (∀ u, 1 ≤ u → u < 32 → readDigest s' (bfMtAddr 1 + 32 * u) = cosetNode compress 1 (by omega) c1 u) ∧
      (∀ i (hi : i < 16), readDigest s' (bfCodeAddr 2 + 32 * i) = (c2 ⟨i, hi⟩).bits) ∧
      (∀ u, 1 ≤ u → u < 16 → readDigest s' (bfMtAddr 2 + 32 * u) = cosetNode compress 2 (by omega) c2 u) ∧
      (∀ i (hi : i < 8), readDigest s' (bfCodeAddr 3 + 32 * i) = (c3 ⟨i, hi⟩).bits) ∧
      (∀ u, 1 ≤ u → u < 8 → readDigest s' (bfMtAddr 3 + 32 * u) = cosetNode compress 3 (by omega) c3 u) ∧
      (∀ reg : Reg, Om1RoundsPresReg reg → s'.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchState + 0x480 ≤ w.toNat ∨ w.toNat = scratchState + offSavedProofBase) →
        (w.toNat < pPtr ∨ pPtr + 384 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) om1AllRoundsSteps s false) =
        pure ⟨.unfinished, s', om1AllRoundsCycles, om1AllRoundsCalls⟩ := by
  intro c00 c02 r1 y1 W1 c1 rt1 st1 c10 c12 r2 y2 W2 c2 rt2 st2 c20 c22 r3 y3 W3 c3 rt3 st3 c30 c32 r4 y4 zeta' trFinal
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- Round 0
  rcases execute_om1_round_step impl compress hcomp 0 pPtr (by omega) hpA hpLo (by omega)
    gamma y0 W0 c0 s htw hpc hx3 hx21 hx25 hround hcur hnext hmt hhm hhc htr hy0 hW0 hc0 with
    ⟨s1, h1_pc, h1_x25, h1_tw, h1_c00, h1_c02, h1_rt1, h1_tr, h1_y1, h1_W1, h1_c1, h1_mt1,
     h1_r, h1_cc, h1_cn, h1_mn, h1_hm, h1_hc, h1_reg, h1_mem, h1_ex⟩
  -- Round 1
  rcases execute_om1_round_step impl compress hcomp 1 (pPtr + 96) (by omega) (by omega) (by omega) (by omega)
    st1 y1 W1 c1 s1 h1_tw h1_pc
    (by rw [h1_reg .x3 (by unfold Om1RoundsPresReg; decide), hx3])
    (by rw [h1_reg .x21 (by unfold Om1RoundsPresReg; decide), hx21])
    h1_x25 h1_r h1_cc h1_cn h1_mn h1_hm h1_hc h1_tr h1_y1 h1_W1 h1_c1 with
    ⟨s2, h2_pc, h2_x25, h2_tw, h2_c10, h2_c12, h2_rt2, h2_tr, h2_y2, h2_W2, h2_c2, h2_mt2,
     h2_r, h2_cc, h2_cn, h2_mn, h2_hm, h2_hc, h2_reg, h2_mem, h2_ex⟩
  -- Round 2
  rcases execute_om1_round_step impl compress hcomp 2 (pPtr + 192) (by omega) (by omega) (by omega) (by omega)
    st2 y2 W2 c2 s2 h2_tw h2_pc
    (by rw [h2_reg .x3 (by unfold Om1RoundsPresReg; decide), h1_reg .x3 (by unfold Om1RoundsPresReg; decide), hx3])
    (by rw [h2_reg .x21 (by unfold Om1RoundsPresReg; decide), h1_reg .x21 (by unfold Om1RoundsPresReg; decide), hx21])
    (by rw [h2_x25])
    h2_r h2_cc h2_cn h2_mn h2_hm h2_hc h2_tr h2_y2 h2_W2 h2_c2 with
    ⟨s3, h3_pc, h3_x25, _, h3_c20, h3_c22, h3_rt3, h3_tr, h3_y3, h3_W3, h3_c3, h3_mt3,
     h3_r, _, _, _, h3_hm, _, h3_reg, h3_mem, h3_ex⟩
  -- Round 3 (final)
  rcases execute_om1_round_final impl compress hcomp (pPtr + 288) (by omega) (by omega) (by omega)
    st3 y3 W3 s3 h3_pc
    (by rw [h3_reg .x3 (by unfold Om1RoundsPresReg; decide), h2_reg .x3 (by unfold Om1RoundsPresReg; decide),
            h1_reg .x3 (by unfold Om1RoundsPresReg; decide), hx3])
    (by rw [h3_reg .x21 (by unfold Om1RoundsPresReg; decide), h2_reg .x21 (by unfold Om1RoundsPresReg; decide),
            h1_reg .x21 (by unfold Om1RoundsPresReg; decide), hx21])
    (by rw [h3_x25])
    h3_r h3_hm h3_tr h3_y3 h3_W3 with
    ⟨s4, h4_pc, h4_x25, h4_c30, h4_c32, h4_zeta, h4_tr, h4_reg, h4_mem, h4_ex⟩
  have hPgeC : scratchCompress + 64 ≤ pPtr := by simp only [scratchCompress, scratchState] at hpLo ⊢; omega
  have hPgeW : scratchW0 + 512 ≤ pPtr := by simp only [scratchW0, scratchState] at hpLo ⊢; omega
  have hPgeS : scratchState + 0x480 ≤ pPtr := by simp only [scratchState] at hpLo ⊢; omega
  -- Helper: preserving emitted digests from earlier rounds
  have hpres_p : ∀ (off : Nat), off < 288 → s4.getMem (BitVec.ofNat 64 (pPtr + off)) = s3.getMem (BitVec.ofNat 64 (pPtr + off)) := by
    intro off hoff
    have htn : (BitVec.ofNat 64 (pPtr + off)).toNat = pPtr + off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact h4_mem _ (Or.inr (by rw [htn]; exact Nat.le_trans hPgeC (Nat.le_add_right _ _)))
      (Or.inr (by rw [htn]; exact Nat.le_trans hPgeW (Nat.le_add_right _ _)))
      (Or.inr (Or.inl (by rw [htn]; exact Nat.le_trans hPgeS (Nat.le_add_right _ _))))
      (Or.inl (by rw [htn]; omega))
  have hpres_p32 : ∀ (off : Nat), off < 192 → s3.getMem (BitVec.ofNat 64 (pPtr + off)) = s2.getMem (BitVec.ofNat 64 (pPtr + off)) := by
    intro off hoff
    have htn : (BitVec.ofNat 64 (pPtr + off)).toNat = pPtr + off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmt3 : bfMtAddr 3 + 64 * bfCodeLen 4 ≤ pPtr := by simp only [bfMtAddr, bfCodeLen, scratchState] at hpLo ⊢; omega
    exact h3_mem _ (Or.inr (by rw [htn]; exact Nat.le_trans hPgeC (Nat.le_add_right _ _)))
      (Or.inr (by rw [htn]; exact Nat.le_trans hPgeW (Nat.le_add_right _ _)))
      (Or.inr (by rw [htn]; exact Nat.le_trans hmt3 (Nat.le_add_right _ _)))
      (Or.inr (Or.inl (by rw [htn]; exact Nat.le_trans hPgeS (Nat.le_add_right _ _))))
      (Or.inl (by rw [htn]; omega))
  have hpres_p21 : ∀ (off : Nat), off < 96 → s2.getMem (BitVec.ofNat 64 (pPtr + off)) = s1.getMem (BitVec.ofNat 64 (pPtr + off)) := by
    intro off hoff
    have htn : (BitVec.ofNat 64 (pPtr + off)).toNat = pPtr + off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmt2 : bfMtAddr 2 + 64 * bfCodeLen 3 ≤ pPtr := by simp only [bfMtAddr, bfCodeLen, scratchState] at hpLo ⊢; omega
    exact h2_mem _ (Or.inr (by rw [htn]; exact Nat.le_trans hPgeC (Nat.le_add_right _ _)))
      (Or.inr (by rw [htn]; exact Nat.le_trans hPgeW (Nat.le_add_right _ _)))
      (Or.inr (by rw [htn]; exact Nat.le_trans hmt2 (Nat.le_add_right _ _)))
      (Or.inr (Or.inl (by rw [htn]; exact Nat.le_trans hPgeS (Nat.le_add_right _ _))))
      (Or.inl (by rw [htn]; omega))
  -- Helper: preserving low scratch regions `[2048, hi)` below `bfCodeAddr (j+1)`
  have hpres_lo4 : ∀ a, scratchW0 + 512 ≤ a → a < scratchState → s4.getMem (BitVec.ofNat 64 a) = s3.getMem (BitVec.ofNat 64 a) := by
    intro a h1 h2
    have htn : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState at h2; omega)]
    exact h4_mem _ (Or.inr (by rw [htn]; simp only [scratchCompress, scratchW0] at h1 ⊢; omega))
      (Or.inr (by rw [htn]; exact h1)) (Or.inl (by rw [htn]; exact h2))
      (Or.inl (by rw [htn]; exact Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hpLo (Nat.le_add_right _ _)))))
  have hpres_lo3 : ∀ a, scratchW0 + 512 ≤ a → a < bfCodeAddr 3 → s3.getMem (BitVec.ofNat 64 a) = s2.getMem (BitVec.ofNat 64 a) := by
    intro a h1 h2
    have h2' : a < scratchState := by simp only [bfCodeAddr, scratchState] at h2 ⊢; omega
    have htn : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState at h2'; omega)]
    exact h3_mem _ (Or.inr (by rw [htn]; simp only [scratchCompress, scratchW0] at h1 ⊢; omega))
      (Or.inr (by rw [htn]; exact h1)) (Or.inl (by rw [htn]; exact h2))
      (Or.inl (by rw [htn]; exact h2'))
      (Or.inl (by rw [htn]; exact Nat.lt_of_lt_of_le h2' (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hpLo (Nat.le_add_right _ _)))))
  have hpres_lo2 : ∀ a, scratchW0 + 512 ≤ a → a < bfCodeAddr 2 → s2.getMem (BitVec.ofNat 64 a) = s1.getMem (BitVec.ofNat 64 a) := by
    intro a h1 h2
    have h2' : a < scratchState := by simp only [bfCodeAddr, scratchState] at h2 ⊢; omega
    have htn : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState at h2'; omega)]
    exact h2_mem _ (Or.inr (by rw [htn]; simp only [scratchCompress, scratchW0] at h1 ⊢; omega))
      (Or.inr (by rw [htn]; exact h1)) (Or.inl (by rw [htn]; exact h2))
      (Or.inl (by rw [htn]; exact h2'))
      (Or.inl (by rw [htn]; exact Nat.lt_of_lt_of_le h2' (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hpLo (Nat.le_add_right _ _)))))
  have hpres_lo1 : ∀ a, scratchW0 + 512 ≤ a → a < bfCodeAddr 1 → s1.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a h1 h2
    have h2' : a < scratchState := by simp only [bfCodeAddr, scratchState] at h2 ⊢; omega
    have htn : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState at h2'; omega)]
    exact h1_mem _ (Or.inr (by rw [htn]; simp only [scratchCompress, scratchW0] at h1 ⊢; omega))
      (Or.inr (by rw [htn]; exact h1)) (Or.inl (by rw [htn]; exact h2))
      (Or.inl (by rw [htn]; exact h2'))
      (Or.inl (by rw [htn]; exact Nat.lt_of_lt_of_le h2' (Nat.le_trans (Nat.le_add_right _ _) hpLo)))
  refine ⟨s4, h4_pc, h4_x25, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h4_tr,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readDigest_congr s4 s1 _ (fun k hk => by rw [hpres_p (8 * k) (by omega), hpres_p32 (8 * k) (by omega), hpres_p21 (8 * k) (by omega)]), h1_c00]; rfl
  · rw [readDigest_congr s4 s1 _ (fun k hk => by rw [Nat.add_assoc, hpres_p (32 + 8 * k) (by omega), hpres_p32 (32 + 8 * k) (by omega), hpres_p21 (32 + 8 * k) (by omega)]), h1_c02]; rfl
  · rw [readDigest_congr s4 s1 _ (fun k hk => by rw [Nat.add_assoc, hpres_p (64 + 8 * k) (by omega), hpres_p32 (64 + 8 * k) (by omega), hpres_p21 (64 + 8 * k) (by omega)]), h1_rt1]; rfl
  · rw [readDigest_congr s4 s2 _ (fun k hk => by rw [Nat.add_assoc, hpres_p (96 + 8 * k) (by omega), hpres_p32 (96 + 8 * k) (by omega)]), h2_c10]; rfl
  · rw [readDigest_congr s4 s2 _ (fun k hk => by rw [Nat.add_assoc, hpres_p (128 + 8 * k) (by omega), hpres_p32 (128 + 8 * k) (by omega)]),
        show pPtr + 128 = pPtr + 96 + 32 by omega, h2_c12]; rfl
  · rw [readDigest_congr s4 s2 _ (fun k hk => by rw [Nat.add_assoc, hpres_p (160 + 8 * k) (by omega), hpres_p32 (160 + 8 * k) (by omega)]),
        show pPtr + 160 = pPtr + 96 + 64 by omega, h2_rt2]; rfl
  · rw [readDigest_congr s4 s3 _ (fun k hk => by rw [Nat.add_assoc, hpres_p (192 + 8 * k) (by omega)]), h3_c20]; rfl
  · rw [readDigest_congr s4 s3 _ (fun k hk => by rw [Nat.add_assoc, hpres_p (224 + 8 * k) (by omega)]),
        show pPtr + 224 = pPtr + 192 + 32 by omega, h3_c22]; rfl
  · rw [readDigest_congr s4 s3 _ (fun k hk => by rw [Nat.add_assoc, hpres_p (256 + 8 * k) (by omega)]),
        show pPtr + 256 = pPtr + 192 + 64 by omega, h3_rt3]; rfl
  · exact h4_c30
  · rw [show pPtr + 320 = pPtr + 288 + 32 by omega]; exact h4_c32
  · rw [show pPtr + 352 = pPtr + 288 + 64 by omega]; exact h4_zeta
  · intro i hi
    rw [readDigest_congr s4 s _ (fun k hk => by
      rw [hpres_lo4 _ (by simp only [scratchW0, bfCodeAddr]; omega) (by simp only [bfCodeAddr, scratchState]; omega),
          hpres_lo3 _ (by simp only [scratchW0, bfCodeAddr]; omega) (by simp only [bfCodeAddr]; omega),
          hpres_lo2 _ (by simp only [scratchW0, bfCodeAddr]; omega) (by simp only [bfCodeAddr]; omega),
          hpres_lo1 _ (by simp only [scratchW0, bfCodeAddr]; omega) (by simp only [bfCodeAddr]; omega)])]
    exact hc0 i hi
  · intro u hu1 hu2
    rw [readDigest_congr s4 s _ (fun k hk => by
      rw [hpres_lo4 _ (by simp only [scratchW0, bfMtAddr]; omega) (by simp only [bfMtAddr, scratchState]; omega),
          hpres_lo3 _ (by simp only [scratchW0, bfMtAddr]; omega) (by simp only [bfMtAddr, bfCodeAddr]; omega),
          hpres_lo2 _ (by simp only [scratchW0, bfMtAddr]; omega) (by simp only [bfMtAddr, bfCodeAddr]; omega),
          hpres_lo1 _ (by simp only [scratchW0, bfMtAddr]; omega) (by simp only [bfMtAddr, bfCodeAddr]; omega)])]
    exact hmt0 u hu1 hu2
  · intro i hi
    rw [readDigest_congr s4 s1 _ (fun k hk => by
      rw [hpres_lo4 _ (by simp only [scratchW0, bfCodeAddr]; omega) (by simp only [bfCodeAddr, scratchState]; omega),
          hpres_lo3 _ (by simp only [scratchW0, bfCodeAddr]; omega) (by simp only [bfCodeAddr]; omega),
          hpres_lo2 _ (by simp only [scratchW0, bfCodeAddr]; omega) (by simp only [bfCodeAddr]; omega)]), h1_c1 i hi]; rfl
  · intro u hu1 hu2
    rw [readDigest_congr s4 s1 _ (fun k hk => by
      rw [hpres_lo4 _ (by simp only [scratchW0, bfMtAddr]; omega) (by simp only [bfMtAddr, scratchState]; omega),
          hpres_lo3 _ (by simp only [scratchW0, bfMtAddr]; omega) (by simp only [bfMtAddr, bfCodeAddr]; omega),
          hpres_lo2 _ (by simp only [scratchW0, bfMtAddr]; omega) (by simp only [bfMtAddr, bfCodeAddr]; omega)]), h1_mt1 u hu1 hu2]; rfl
  · intro i hi
    rw [readDigest_congr s4 s2 _ (fun k hk => by
      rw [hpres_lo4 _ (by simp only [scratchW0, bfCodeAddr]; omega) (by simp only [bfCodeAddr, scratchState]; omega),
          hpres_lo3 _ (by simp only [scratchW0, bfCodeAddr]; omega) (by simp only [bfCodeAddr]; omega)]), h2_c2 i hi]; rfl
  · intro u hu1 hu2
    rw [readDigest_congr s4 s2 _ (fun k hk => by
      rw [hpres_lo4 _ (by simp only [scratchW0, bfMtAddr]; omega) (by simp only [bfMtAddr, scratchState]; omega),
          hpres_lo3 _ (by simp only [scratchW0, bfMtAddr]; omega) (by simp only [bfMtAddr, bfCodeAddr]; omega)]), h2_mt2 u hu1 hu2]; rfl
  · intro i hi
    rw [readDigest_congr s4 s3 _ (fun k hk =>
      hpres_lo4 _ (by simp only [scratchW0, bfCodeAddr]; omega) (by simp only [bfCodeAddr, scratchState]; omega)), h3_c3 i hi]; rfl
  · intro u hu1 hu2
    rw [readDigest_congr s4 s3 _ (fun k hk =>
      hpres_lo4 _ (by simp only [scratchW0, bfMtAddr]; omega) (by simp only [bfMtAddr, scratchState]; omega)), h3_mt3 u hu1 hu2]; rfl
  · intro reg hreg; rw [h4_reg reg hreg, h3_reg reg hreg, h2_reg reg hreg, h1_reg reg hreg]
  · intro w hS hP
    have hS' : w.toNat < scratchState ∨ scratchState + 0x480 ≤ w.toNat ∨ w.toNat = scratchState + offSavedProofBase := by
      rcases hS with h | h | h
      · left; simp only [scratchCompress, scratchState] at *; omega
      · right; left; exact h
      · right; right; exact h
    have hC : w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat := by
      rcases hS with h | h | h
      · left; exact h
      · right; simp only [scratchCompress, scratchState] at *; omega
      · right; simp only [scratchCompress, scratchState, offSavedProofBase] at *; omega
    have hYW : w.toNat < scratchY0 ∨ scratchW0 + 512 ≤ w.toNat := by
      rcases hS with h | h | h
      · left; simp only [scratchCompress, scratchY0] at *; omega
      · right; simp only [scratchW0, scratchState] at *; omega
      · right; simp only [scratchW0, scratchState, offSavedProofBase] at *; omega
    have hCMT : ∀ j, j < 3 → w.toNat < bfCodeAddr (j + 1) ∨ bfMtAddr (j + 1) + 64 * bfCodeLen (j + 2) ≤ w.toNat := by
      intro j hj
      have hlo : scratchCompress ≤ bfCodeAddr (j + 1) := by unfold scratchCompress bfCodeAddr; interval_cases j <;> decide
      have hhi : bfMtAddr (j + 1) + 64 * bfCodeLen (j + 2) ≤ scratchState := by unfold bfMtAddr bfCodeLen scratchState; interval_cases j <;> decide
      rcases hS with h | h | h
      · left; omega
      · right; omega
      · right; omega
    rw [h4_mem w hC hYW hS' (by rcases hP with h | h; left; omega; right; omega),
        h3_mem w hC hYW (hCMT 2 (by omega)) hS' (by rcases hP with h | h; left; omega; right; omega),
        h2_mem w hC hYW (hCMT 1 (by omega)) hS' (by rcases hP with h | h; left; omega; right; omega),
        h1_mem w hC hYW (hCMT 0 (by omega)) hS' (by rcases hP with h | h; left; exact h; right; omega)]
  · rw [show om1AllRoundsSteps = om1RoundSteps 0 + (om1RoundSteps 1 + (om1RoundSteps 2 + om1FinalRoundSteps)) by
          unfold om1AllRoundsSteps; omega,
        execute_add, simulateQ_bind, h1_ex, pure_bind]
    simp only [resume, ↓reduceIte]
    rw [simulateQ_bind, execute_add, simulateQ_bind, h2_ex, pure_bind]
    simp only [resume, ↓reduceIte]
    rw [simulateQ_bind, execute_add, simulateQ_bind, h3_ex, pure_bind]
    simp only [resume, ↓reduceIte]
    rw [simulateQ_bind, h4_ex]
    simp only [pure_bind, simulateQ_pure, Execution.charge]
    have hc : om1RoundCycles 0 + (om1RoundCycles 1 + (om1RoundCycles 2 + om1FinalRoundCycles)) = om1AllRoundsCycles := by
      unfold om1AllRoundsCycles; omega
    have ho : om1RoundCalls 0 + (om1RoundCalls 1 + (om1RoundCalls 2 + om1FinalRoundCalls)) = om1AllRoundsCalls := by
      unfold om1AllRoundsCalls; omega
    rw [hc, ho]

end CommitGolfCandidate.OpeningRounds
