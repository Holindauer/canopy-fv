import CommitGolfCandidate.OpeningRoundHelpers
import CommitGolfCandidate.VcrSubFull

/-!
# Mode 1 Opening Round — Phase 2: Emit `c0, c2`, Fiat–Shamir Absorb, Fold `y, W`, Branch (`idx 350 → 455 / 543`)

For round `j < 4`:
1. Emits `c0` (`tmpD`) and absorbs it into `tr`; emits `c2` (`tmpE`) and absorbs it into `tr`
   yielding `r_{j+1} = ⟨tr'⟩`, and saves `r_{j+1}` to `scratchState + offR1 + 32 * j`.
2. Calls `foldVecSub` on `y` (`scratchY0`) and `W` (`scratchW0`) with `halfLen = bfMsgLen (j + 1)`
   and challenge `r_{j+1}`.
3. Branches to `idx 543` (`om1-round-last`) when `j = 3`, or falls through to `idx 455` when `j < 3`.
-/

namespace CommitGolfCandidate.OpeningRoundEmitFold

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubFull
open CommitGolfCandidate.CanopySumcheck CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.OpeningChunks
open CommitGolfCandidate.Rv64Helpers CommitGolfCandidate.OpeningRoundHelpers

/-- Step count for Phase 2 (`idx 350 → 455 / 543`). -/
def om1EmitFoldSteps (j : Nat) : Nat := 105 + 2 * foldVecStepCount (bfMsgLen (j + 1))

/-- Cycle count for Phase 2 (`idx 350 → 455 / 543`). -/
def om1EmitFoldCycles (j : Nat) : Nat :=
  103 + 2 * COMPRESSION_CYCLES + 2 * foldVecStepCount (bfMsgLen (j + 1))

private theorem hasSlice_append_chunks {img : Image} {idx : Nat} {a b : List Instr}
    (ha : HasSlice img idx a) (hb : HasSlice img (idx + a.length) b) :
    HasSlice img idx (a ++ b) := by
  refine ⟨by rw [List.length_append]; have := hb.1; omega, ha.2.1, ?_⟩
  intro k hk
  rw [List.length_append] at hk
  by_cases hlt : k < a.length
  · rw [List.getElem?_append_left hlt]; exact ha.2.2 k hlt
  · have hge : a.length ≤ k := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge]
    have hidx : idx + k = idx + a.length + (k - a.length) := by omega
    rw [hidx]; exact hb.2.2 (k - a.length) (by omega)

private theorem hasSlice_emitC0_copy :
    HasSlice (submission.image .opening) 350 (copyDigestInstrs .x3 .x25 offTmpD 0) := by
  have ha : HasSlice (submission.image .opening) 350 (chunkRound0.drop 95) :=
    slice_of_chunk hasSlice_chunkRound0 95 (by decide) (by decide)
  have hb : HasSlice (submission.image .opening) 355 (chunkRound1.take 3) :=
    slice_of_chunk hasSlice_chunkRound1 0 (by decide) (by decide)
  have hab := hasSlice_append_chunks ha (by simpa only [show (chunkRound0.drop 95).length = 5 by decide] using hb)
  have heq : chunkRound0.drop 95 ++ chunkRound1.take 3 = copyDigestInstrs .x3 .x25 offTmpD 0 := by decide
  rwa [heq] at hab

private def saveRAddrInstrs : List Instr :=
  [.LD .x6 .x3 0x320#12, .SLLI .x6 .x6 0x05#6, .ADDI .x6 .x6 0x040#12, .ADD .x22 .x3 .x6]

private def foldYCallInstrs : List Instr :=
  [.ADDI .x14 .x0 0x200#12, .LD .x15 .x3 0x358#12, .ADDI .x16 .x22 0x000#12]

private def foldWCallInstrs : List Instr :=
  [.LD .x6 .x3 0x320#12, .SLLI .x6 .x6 0x05#6, .ADDI .x6 .x6 0x040#12, .ADD .x22 .x3 .x6,
   .ADDI .x14 .x0 0x400#12, .LD .x15 .x3 0x358#12, .ADDI .x16 .x22 0x000#12]

private def roundCheckInstrs : List Instr :=
  [.LD .x6 .x3 0x320#12, .ADDI .x7 .x0 0x003#12]

private theorem se21_jal_fv1 : signExtend21 0x000b28#21 = BitVec.ofNat 64 (4 * 714) := by decide
private theorem se21_jal_fv2 : signExtend21 0x000b08#21 = BitVec.ofNat 64 (4 * 706) := by decide
private theorem se13_last    : signExtend13 0x0164#13   = BitVec.ofNat 64 (4 * 89)  := by decide

/-- Registers preserved across Phase 2 (`idx 350 → 455 / 543`), excluding `x25` which advances by 64. -/
def Om1EmitFoldPresReg (r : Reg) : Prop :=
  r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧
  r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x20 ∧ r ≠ .x22 ∧
  r ≠ .x25 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

/-- Part A (`idx 350 → 440`, `90` steps, `88 + 2 * COMPRESSION_CYCLES` cycles, `2` oracle calls):
emits `c0, c2`, absorbs both into `tr`, and saves `r_{j+1}` at `scratchState + offR1 + 32 * j`. -/
private theorem emit_absorb_save {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (j pPtr : Nat) (hj : j < 4)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 2048 ≤ pPtr) (hpHi : pPtr + 64 ≤ MEMORY_BYTES)
    (tr c0 c2 : Digest) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 350))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j)
    (htr : readDigest s (scratchState + offTR) = tr)
    (hc0 : readDigest s (scratchState + offTmpD) = c0)
    (hc2 : readDigest s (scratchState + offTmpE) = c2) :
    let tr1 := combine compress tr c0
    let tr2 := combine compress tr1 c2
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 440) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 64) ∧
      s'.getReg .x22 = BitVec.ofNat 64 (scratchState + offR1 + 32 * j) ∧
      readDigest s' pPtr = c0 ∧
      readDigest s' (pPtr + 32) = c2 ∧
      readDigest s' (scratchState + offTR) = tr2 ∧
      readDigest s' (scratchState + offR1 + 32 * j) = tr2 ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x22 → r ≠ .x25 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offR1 + 32 * j ∨ scratchState + offR1 + 32 * j + 32 ≤ w.toNat) →
        (w.toNat < pPtr ∨ pPtr + 64 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) 90 s false) =
        pure ⟨.unfinished, s', 88 + 2 * COMPRESSION_CYCLES, 2⟩ := by
  intro tr1 tr2
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 1. [350..358]: emit c0 (tmpD)
  have hf_inc1 : fetch (submission.image .opening) (s.setPC (BitVec.ofNat 64 (0x1000 + 4 * (350 + 8)))) =
      some (.base (.ADDI .x25 .x25 0x020#12)) :=
    fetch_of_chunk hasSlice_chunkRound1 3 _ _ (by decide) (by decide) (by simp only [setPC_pc'])
  rcases execute_emitDigest_post (submission.image .opening) 350 .x3 offTmpD scratchState pPtr s
    hasSlice_emitC0_copy hf_inc1 hpc hx3 hx25 (by decide) (by unfold offTmpD; omega)
    (by unfold offTmpD; omega) (by unfold scratchState offTmpD; omega) hpA
    (by unfold scratchState offTmpD; omega) (by omega)
    (Or.inl (by unfold scratchState offTmpD at *; omega)) with
    ⟨s1, hs1_pc, hs1_x25, hs1_c0, hs1_reg, hs1_mem, hs1_ex⟩
  rw [hc0] at hs1_c0
  -- 2. [359..388]: fsAbsorb tmpD
  have hslFs1 : HasSlice (submission.image .opening) 359 (VcrMacrosExtra.fsAbsorbInstrs .x3 offTmpD) :=
    slice_of_chunk hasSlice_chunkRound1 4 (by decide) (by decide)
  rcases execute_fsAbsorb_sim impl compress hcomp (submission.image .opening) 359 .x3 offTmpD scratchState tr c0 s1
    hslFs1 hs1_pc (by rw [hs1_reg .x3 (by decide) (by decide), hx3])
    (by rw [hs1_reg .x21 (by decide) (by decide), hx21])
    (by rw [hs1_reg .x3 (by decide) (by decide), hx3]) (by decide)
    (by unfold offTmpD; omega) (by unfold offTmpD; omega)
    (by unfold scratchState offTmpD; omega) (by unfold scratchState offTmpD; omega)
    (Or.inr (by unfold scratchCompress scratchState offTmpD; omega))
    (by rw [readDigest_congr s1 s _ (fun k hk => hs1_mem _ (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)]; left; unfold scratchState offTR at *; omega))]; exact htr)
    (by rw [readDigest_congr s1 s _ (fun k hk => hs1_mem _ (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpD; omega)]; left; unfold scratchState offTmpD at *; omega))]; exact hc0) with
    ⟨s2, hs2_pc, hs2_tr, hs2_reg, hs2_mem, hs2_ex⟩
  -- 3. [389..397]: emit c2 (tmpE)
  have hslCp2 : HasSlice (submission.image .opening) 389 (copyDigestInstrs .x3 .x25 offTmpE 0) :=
    slice_of_chunk hasSlice_chunkRound1 34 (by decide) (by decide)
  have hf_inc2 : fetch (submission.image .opening) (s2.setPC (BitVec.ofNat 64 (0x1000 + 4 * (389 + 8)))) =
      some (.base (.ADDI .x25 .x25 0x020#12)) :=
    fetch_of_chunk hasSlice_chunkRound1 42 _ _ (by decide) (by decide) (by simp only [setPC_pc'])
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x3 (by decide) (by decide), hx3]
  have hs2_x25 : s2.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) := by
    rw [hs2_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_x25]
  have hs2_tmpE : readDigest s2 (scratchState + offTmpE) = c2 := by
    rw [readDigest_congr s2 s _ (fun k hk => by
      rw [hs2_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpE; omega)]; right; unfold scratchCompress scratchState offTmpE; omega)
                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpE; omega)]; right; unfold scratchState offTR offTmpE; omega)]
      exact hs1_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpE; omega)]; left; unfold scratchState offTmpE at *; omega))]
    exact hc2
  rcases execute_emitDigest_post (submission.image .opening) 389 .x3 offTmpE scratchState (pPtr + 32) s2
    hslCp2 hf_inc2 hs2_pc hs2_x3 hs2_x25 (by decide) (by unfold offTmpE; omega)
    (by unfold offTmpE; omega) (by unfold scratchState offTmpE; omega) (by omega)
    (by unfold scratchState offTmpE; omega) (by omega)
    (Or.inl (by unfold scratchState offTmpE at *; omega)) with
    ⟨s3, hs3_pc, hs3_x25, hs3_c2, hs3_reg, hs3_mem, hs3_ex⟩
  rw [hs2_tmpE] at hs3_c2
  -- 4. [398..427]: fsAbsorb tmpE
  have hslFs2 : HasSlice (submission.image .opening) 398 (VcrMacrosExtra.fsAbsorbInstrs .x3 offTmpE) :=
    slice_of_chunk hasSlice_chunkRound1 43 (by decide) (by decide)
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs3_reg .x3 (by decide) (by decide), hs2_x3]
  have hs3_x21 : s3.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs3_reg .x21 (by decide) (by decide),
        hs2_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x21 (by decide) (by decide), hx21]
  rcases execute_fsAbsorb_sim impl compress hcomp (submission.image .opening) 398 .x3 offTmpE scratchState tr1 c2 s3
    hslFs2 hs3_pc hs3_x3 hs3_x21 hs3_x3 (by decide)
    (by unfold offTmpE; omega) (by unfold offTmpE; omega)
    (by unfold scratchState offTmpE; omega) (by unfold scratchState offTmpE; omega)
    (Or.inr (by unfold scratchCompress scratchState offTmpE; omega))
    (by rw [readDigest_congr s3 s2 _ (fun k hk => hs3_mem _ (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)]; left; unfold scratchState offTR at *; omega))]; exact hs2_tr)
    (by rw [readDigest_congr s3 s2 _ (fun k hk => hs3_mem _ (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpE; omega)]; left; unfold scratchState offTmpE at *; omega))]; exact hs2_tmpE) with
    ⟨s4, hs4_pc, hs4_tr, hs4_reg, hs4_mem, hs4_ex⟩
  -- 5. [428..431]: x22 := scratchState + offR1 + 32 * j
  have hs4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs4_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x3]
  have hs4_round : s4.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j := by
    rw [hs4_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRound; omega)]; right; unfold scratchCompress scratchState offSavedRound; omega)
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRound; omega)]; right; unfold scratchState offTR offSavedRound; omega),
        hs3_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRound; omega)]; left; unfold scratchState offSavedRound at *; omega),
        hs2_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRound; omega)]; right; unfold scratchCompress scratchState offSavedRound; omega)
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRound; omega)]; right; unfold scratchState offTR offSavedRound; omega),
        hs1_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRound; omega)]; left; unfold scratchState offSavedRound at *; omega)]
    exact hround
  have hslRaddr : HasSlice (submission.image .opening) 428 saveRAddrInstrs :=
    slice_of_chunk hasSlice_chunkRound1 73 (by decide) (by decide)
  have h5 := execute_linear_block (submission.image .opening) 428 saveRAddrInstrs s4 false hslRaddr hs4_pc
    (by intro ins h; simp only [saveRAddrInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [saveRAddrInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, saveRAddrInstrs,
            memoryArgumentsValid, memAccess, hs4_x3, signExtend12_ofNat_lt 0x320 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x320 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl
        · rfl)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = saveRAddrInstrs.foldl execInstrBr s4 := ⟨_, rfl⟩
  rw [show saveRAddrInstrs.length = 4 from rfl, ← hs5_def] at h5
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 432) := by
    simp only [hs5_def, saveRAddrInstrs, List.foldl, execInstrBr, setPC_pc', hs4_pc, pc_add_four]
  have hs5_mem : s5.mem = s4.mem := by
    simp only [hs5_def, saveRAddrInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs5_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x22 → s5.getReg r = s4.getReg r := by
    intro r h6 h22
    simp only [hs5_def, saveRAddrInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h22, not_false_eq_true]
  have hs5_x22 : s5.getReg .x22 = BitVec.ofNat 64 (scratchState + offR1 + 32 * j) := by
    simp only [hs5_def, saveRAddrInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hs4_x3, signExtend12_ofNat_lt 0x320 (by omega),
      signExtend12_ofNat_lt 0x040 (by omega), add_ofNat_eq]
    rw [show scratchState + 0x320 = scratchState + offSavedRound from rfl, hs4_round,
        show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega),
        add_ofNat_eq, add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by unfold offR1; omega)
  -- 6. [432..439]: copyDigest offTR -> x22 (offR1 + 32 * j)
  have hslCpR : HasSlice (submission.image .opening) 432 (copyDigestInstrs .x3 .x22 offTR 0) :=
    slice_of_chunk hasSlice_chunkRound1 77 (by decide) (by decide)
  rcases execute_copyDigest_post (submission.image .opening) 432 .x3 .x22 offTR 0 scratchState
    (scratchState + offR1 + 32 * j) s5 hslCpR hs5_pc
    (by rw [hs5_reg .x3 (by decide) (by decide), hs4_x3]) hs5_x22 (by decide) (by decide)
    (by unfold offTR; omega) (by omega)
    (by unfold scratchState offTR; omega) (by unfold scratchState offR1; omega)
    (by unfold offTR; omega) (by omega)
    (by unfold scratchState offTR; omega) (by unfold scratchState offR1; omega)
    (Or.inr (Or.inl (by unfold scratchState offR1 offTR; omega))) with
    ⟨s6, hs6_pc, hs6_r, hs6_reg, hs6_mem, hs6_ex⟩
  simp only [Nat.add_zero] at hs6_r hs6_mem
  have hs5_tr : readDigest s5 (scratchState + offTR) = tr2 := by
    rw [readDigest_congr s5 s4 _ (fun _ _ => by simp only [MachineState.getMem, hs5_mem]), hs4_tr]
  rw [hs5_tr] at hs6_r
  refine ⟨s6, hs6_pc, ?_, ?_, ?_, ?_, ?_, hs6_r, ?_, ?_, ?_⟩
  · rw [hs6_reg .x25 (by decide), hs5_reg .x25 (by decide) (by decide),
        hs4_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x25]
  · rw [hs6_reg .x22 (by decide), hs5_x22]
  · rw [readDigest_congr s6 s1 _ (fun k hk => by
      rw [hs6_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; unfold scratchState offR1 at *; omega)]
      have h54 : s5.getMem (BitVec.ofNat 64 (pPtr + 8 * k)) = s4.getMem (BitVec.ofNat 64 (pPtr + 8 * k)) := by
        simp only [MachineState.getMem, hs5_mem]
      rw [h54, hs4_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; unfold scratchCompress scratchState at *; omega)
                         (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; unfold scratchState offTR at *; omega),
          hs3_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; left; omega),
          hs2_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; unfold scratchCompress scratchState at *; omega)
                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; unfold scratchState offTR at *; omega)]), hs1_c0]
  · rw [readDigest_congr s6 s3 _ (fun k hk => by
      rw [hs6_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; unfold scratchState offR1 at *; omega)]
      have h54 : s5.getMem (BitVec.ofNat 64 (pPtr + 32 + 8 * k)) = s4.getMem (BitVec.ofNat 64 (pPtr + 32 + 8 * k)) := by
        simp only [MachineState.getMem, hs5_mem]
      rw [h54, hs4_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; unfold scratchCompress scratchState at *; omega)
                         (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; unfold scratchState offTR at *; omega)]), hs3_c2]
  · rw [readDigest_congr s6 s5 _ (fun k hk => hs6_mem _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)]; right; unfold scratchState offR1 offTR; omega)), hs5_tr]
  · intro r h5' h6' h10' h11' h12' h13' h22' h25'
    rw [hs6_reg r h6', hs5_reg r h6' h22', hs4_reg r h5' h6' h10' h11' h12' h13',
        hs3_reg r h6' h25', hs2_reg r h5' h6' h10' h11' h12' h13', hs1_reg r h6' h25']
  · intro w hC hTR hR hP
    rw [hs6_mem w hR]
    have h54 : s5.getMem w = s4.getMem w := by simp only [MachineState.getMem, hs5_mem]
    rw [h54, hs4_mem w hC hTR,
        hs3_mem w (by rcases hP with h | h; left; omega; right; exact h),
        hs2_mem w hC hTR,
        hs1_mem w (by rcases hP with h | h; left; exact h; right; omega)]
  · rw [show (90 : Nat) = 9 + (30 + (9 + (30 + (4 + 8)))) from rfl,
        execute_compose_pure hs1_ex, simulateQ_bind, execute_add, simulateQ_bind, hs2_ex, pure_bind]
    simp only [resume, ↓reduceIte]
    rw [simulateQ_bind, execute_compose_pure hs3_ex, simulateQ_bind, execute_add, simulateQ_bind, hs4_ex, pure_bind]
    simp only [resume, ↓reduceIte]
    rw [simulateQ_bind, execute_compose_pure h5, hs6_ex]
    simp only [pure_bind, simulateQ_pure, Execution.charge, Nat.add_zero]
    congr 1

/-- Part B (`idx 440 → 455 / 543`, `15 + 2 * foldVecStepCount (bfMsgLen (j + 1))` steps/cycles,
`0` oracle calls): folds `y` and `W` via `foldVecSub`, then branches to `543` iff `j = 3`. -/
private theorem fold_yW_branch (j : Nat) (hj : j < 4)
    (y W : Fin (bfMsgLen j) → GF256) (r : GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 440))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (scratchState + offR1 + 32 * j))
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j)
    (hhm : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 1)))
    (hr : readDigest s (scratchState + offR1 + 32 * j) = r.bits)
    (hy : ∀ k (hk : k < bfMsgLen j), readDigest s (scratchY0 + 32 * k) = (y ⟨k, hk⟩).bits)
    (hW : ∀ k (hk : k < bfMsgLen j), readDigest s (scratchW0 + 32 * k) = (W ⟨k, hk⟩).bits) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if j = 3 then 543 else 455)) ∧
      (∀ k (hk : k < bfMsgLen (j + 1)), readDigest s' (scratchY0 + 32 * k) = (bfFoldMsg j hj y r ⟨k, hk⟩).bits) ∧
      (∀ k (hk : k < bfMsgLen (j + 1)), readDigest s' (scratchW0 + 32 * k) = (bfFoldMsg j hj W r ⟨k, hk⟩).bits) ∧
      (∀ reg : Reg, Om1EmitFoldPresReg reg → reg ≠ .x25 → s'.getReg reg = s.getReg reg) ∧
      (∀ reg : Reg, reg = .x25 → s'.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (w.toNat < scratchY0 ∨ scratchY0 + 32 * bfMsgLen (j + 1) ≤ w.toNat) →
        (w.toNat < scratchW0 ∨ scratchW0 + 32 * bfMsgLen (j + 1) ≤ w.toNat) →
        ¬ FoldVecScratch w →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) (15 + 2 * foldVecStepCount (bfMsgLen (j + 1))) s false =
        pure ⟨.unfinished, s', 15 + 2 * foldVecStepCount (bfMsgLen (j + 1)), 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hhmPos : 0 < bfMsgLen (j + 1) := by unfold bfMsgLen; interval_cases j <;> decide
  have hhmLe : bfMsgLen (j + 1) ≤ 8 := by unfold bfMsgLen; interval_cases j <;> decide
  have hmlEq : bfMsgLen j = 2 * bfMsgLen (j + 1) := by unfold bfMsgLen; interval_cases j <;> decide
  have hnotFvR : ∀ k < 4, ¬ FoldVecScratch (BitVec.ofNat 64 (scratchState + offR1 + 32 * j + 8 * k)) := by
    intro k hk h
    have hv : (BitVec.ofNat 64 (scratchState + offR1 + 32 * j + 8 * k)).toNat = scratchState + offR1 + 32 * j + 8 * k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offR1; omega)]
    rcases h with ⟨h1, _⟩ | h | h | h | h
    · rw [hv] at h1; simp only [scratchState, offR1, offTmpA] at h1; omega
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
      simp only [scratchState, offR1, offSavedRA] at this; omega
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
      simp only [scratchState, offR1, offSavedRA2] at this; omega
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
      simp only [scratchState, offR1, offSavedL] at this; omega
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
      simp only [scratchState, offR1, offSavedR] at this; omega
  have hnotFvLow : ∀ (base : Nat) (k : Nat), base + 8 * k < scratchState →
      ¬ FoldVecScratch (BitVec.ofNat 64 (base + 8 * k)) := by
    intro base k hlt h
    have hv : (BitVec.ofNat 64 (base + 8 * k)).toNat = base + 8 * k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState at hlt; omega)]
    rcases h with ⟨h1, _⟩ | h | h | h | h
    · rw [hv] at h1; omega
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this; omega
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this; omega
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this; omega
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this; omega
  have hnotFvState : ∀ (off : Nat), off = offSavedRound ∨ off = offSavedHalfMsg →
      ¬ FoldVecScratch (BitVec.ofNat 64 (scratchState + off)) := by
    intro off hoff h
    have hlt64 : scratchState + off < 2 ^ 64 := by
      rcases hoff with rfl | rfl <;> (simp only [scratchState, offSavedRound, offSavedHalfMsg]; omega)
    have hv : (BitVec.ofNat 64 (scratchState + off)).toNat = scratchState + off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    rcases h with ⟨h1, h2⟩ | h | h | h | h
    · rw [hv] at h1 h2
      rcases hoff with rfl | rfl <;> (simp only [scratchState, offTmpA, offTmpB, offSavedRound, offSavedHalfMsg] at h1 h2; omega)
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
      rcases hoff with rfl | rfl <;> (simp only [scratchState, offSavedRA, offSavedRound, offSavedHalfMsg] at this; omega)
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
      rcases hoff with rfl | rfl <;> (simp only [scratchState, offSavedRA2, offSavedRound, offSavedHalfMsg] at this; omega)
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
      rcases hoff with rfl | rfl <;> (simp only [scratchState, offSavedL, offSavedRound, offSavedHalfMsg] at this; omega)
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
      rcases hoff with rfl | rfl <;> (simp only [scratchState, offSavedR, offSavedRound, offSavedHalfMsg] at this; omega)
  -- 1. [440..442]: args for foldVec(y)
  have hslFY : HasSlice (submission.image .opening) 440 foldYCallInstrs :=
    slice_of_chunk hasSlice_chunkRound1 85 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) 440 foldYCallInstrs s false hslFY hpc
    (by intro ins h; simp only [foldYCallInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [foldYCallInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            foldYCallInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
            signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x358 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = foldYCallInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show foldYCallInstrs.length = 3 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 443) := by
    simp only [hs1_def, foldYCallInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, foldYCallInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ reg : Reg, reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → s1.getReg reg = s.getReg reg := by
    intro reg h14 h15 h16
    simp only [hs1_def, foldYCallInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h14, h15, h16, not_false_eq_true]
  have hs1_x14 : s1.getReg .x14 = BitVec.ofNat 64 scratchY0 := by
    simp only [hs1_def, foldYCallInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0x200 (by omega), BitVec.zero_add]; rfl
  have hs1_x15 : s1.getReg .x15 = BitVec.ofNat 64 (bfMsgLen (j + 1)) := by
    simp only [hs1_def, foldYCallInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hx3, signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
    exact hhm
  have hs1_x16 : s1.getReg .x16 = BitVec.ofNat 64 (scratchState + offR1 + 32 * j) := by
    simp only [hs1_def, foldYCallInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx22,
      signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq, Nat.add_zero]
  -- 2. [443]: JAL x1 -> 861 + 296 (foldVecSub), ret = 444
  have hf_jal1 : fetch (submission.image .opening) s1 = some (.base (.JAL .x1 0x000b28#21)) :=
    fetch_of_chunk hasSlice_chunkRound1 88 _ s1 (by decide) (by decide) hs1_pc
  have h2 := execute_step_base (submission.image .opening) s1 false (.JAL .x1 0x000b28#21) hf_jal1 rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.JAL .x1 0x000b28#21) := ⟨_, rfl⟩
  rw [← hs2_def] at h2
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (861 + 296)) := by
    rw [hs2_def]; simp only [execInstrBr, setPC_pc', hs1_pc, se21_jal_fv1, add_ofNat_eq]
  have hs2_x1 : s2.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 444) := by
    rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hs1_pc, pc_add_four]
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; simp only [execInstrBr, setPC_mem', setReg_mem', hs1_mem]
  have hs2_reg : ∀ reg : Reg, reg ≠ .x1 → s2.getReg reg = s1.getReg reg := by
    intro reg hr'; rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr']
  -- 3. foldVecSub(y)
  rcases execute_foldVecSub (submission.image .opening) 861 scratchY0 (bfMsgLen (j + 1))
    (scratchState + offR1 + 32 * j) 444 s2 false opening_hasVcrLibFull hhmPos
    (by unfold scratchY0; omega) (by unfold scratchY0; omega)
    (fun k hk => hnotFvLow scratchY0 k (by unfold scratchY0 scratchState; omega))
    (by unfold scratchState offR1; omega) (by unfold scratchState offR1; omega)
    hnotFvR (Or.inr (by unfold scratchY0 scratchState offR1; omega))
    hs2_pc hs2_x1 (by omega)
    (by rw [hs2_reg .x3 (by decide), hs1_reg .x3 (by decide) (by decide) (by decide), hx3])
    (by rw [hs2_reg .x14 (by decide), hs1_x14])
    (by rw [hs2_reg .x15 (by decide), hs1_x15])
    (by rw [hs2_reg .x16 (by decide), hs1_x16]) with
    ⟨s3, hs3_pc, hs3_y, hs3_reg, hs3_mem, hs3_ex⟩
  have hs3_y_eq : ∀ k (hk : k < bfMsgLen (j + 1)),
      readDigest s3 (scratchY0 + 32 * k) = (bfFoldMsg j hj y r ⟨k, hk⟩).bits := by
    intro k hk
    have hL : readDigest s2 (scratchY0 + 32 * k) = (y ⟨k, by omega⟩).bits := by
      rw [readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]; exact hy k (by omega)
    have hR : readDigest s2 (scratchY0 + 32 * (k + bfMsgLen (j + 1))) = (y ⟨k + bfMsgLen (j + 1), by omega⟩).bits := by
      rw [readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]; exact hy (k + bfMsgLen (j + 1)) (by omega)
    have hrr : readDigest s2 (scratchState + offR1 + 32 * j) = r.bits := by
      rw [readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]; exact hr
    have h := hs3_y k hk
    dsimp only at h
    rw [hL, hR, hrr] at h
    exact h
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs3_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
      hs2_reg .x3 (by decide), hs1_reg .x3 (by decide) (by decide) (by decide), hx3]
  have hs3_round : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j := by
    rw [hs3_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRound; omega)]; right; unfold scratchY0 scratchState offSavedRound; omega)
                  (hnotFvState offSavedRound (Or.inl rfl))]
    simp only [MachineState.getMem, hs2_mem]; exact hround
  have hs3_hm : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 1)) := by
    rw [hs3_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedHalfMsg; omega)]; right; unfold scratchY0 scratchState offSavedHalfMsg; omega)
                  (hnotFvState offSavedHalfMsg (Or.inr rfl))]
    simp only [MachineState.getMem, hs2_mem]; exact hhm
  -- 4. [444..450]: args for foldVec(W)
  have hslFW : HasSlice (submission.image .opening) 444 foldWCallInstrs :=
    slice_of_chunk hasSlice_chunkRound1 89 (by decide) (by decide)
  have h4 := execute_linear_block (submission.image .opening) 444 foldWCallInstrs s3 false hslFW hs3_pc
    (by intro ins h; simp only [foldWCallInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [foldWCallInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, foldWCallInstrs,
            memoryArgumentsValid, memAccess, hs3_x3, signExtend12_ofNat_lt 0x320 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x320 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl
        · rfl
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            foldWCallInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs3_x3,
            signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x358 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = foldWCallInstrs.foldl execInstrBr s3 := ⟨_, rfl⟩
  rw [show foldWCallInstrs.length = 7 from rfl, ← hs4_def] at h4
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 451) := by
    simp only [hs4_def, foldWCallInstrs, List.foldl, execInstrBr, setPC_pc', hs3_pc, pc_add_four]
  have hs4_mem : s4.mem = s3.mem := by
    simp only [hs4_def, foldWCallInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs4_reg : ∀ reg : Reg, reg ≠ .x6 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x22 →
      s4.getReg reg = s3.getReg reg := by
    intro reg h6 h14 h15 h16 h22
    simp only [hs4_def, foldWCallInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h14, h15, h16, h22, not_false_eq_true]
  have hs4_x14 : s4.getReg .x14 = BitVec.ofNat 64 scratchW0 := by
    simp only [hs4_def, foldWCallInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0x400 (by omega), BitVec.zero_add]; rfl
  have hs4_x15 : s4.getReg .x15 = BitVec.ofNat 64 (bfMsgLen (j + 1)) := by
    simp only [hs4_def, foldWCallInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hs3_x3, signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
    exact hs3_hm
  have hs4_x16 : s4.getReg .x16 = BitVec.ofNat 64 (scratchState + offR1 + 32 * j) := by
    simp only [hs4_def, foldWCallInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hs3_x3, signExtend12_ofNat_lt 0x320 (by omega),
      signExtend12_ofNat_lt 0x040 (by omega), signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq]
    rw [show scratchState + 0x320 = scratchState + offSavedRound from rfl, hs3_round,
        show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega),
        add_ofNat_eq, add_ofNat_eq, add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by unfold offR1; omega)
  -- 5. [451]: JAL x1 -> 861 + 296 (foldVecSub), ret = 452
  have hf_jal2 : fetch (submission.image .opening) s4 = some (.base (.JAL .x1 0x000b08#21)) :=
    fetch_of_chunk hasSlice_chunkRound1 96 _ s4 (by decide) (by decide) hs4_pc
  have h5 := execute_step_base (submission.image .opening) s4 false (.JAL .x1 0x000b08#21) hf_jal2 rfl rfl
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = execInstrBr s4 (.JAL .x1 0x000b08#21) := ⟨_, rfl⟩
  rw [← hs5_def] at h5
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * (861 + 296)) := by
    rw [hs5_def]; simp only [execInstrBr, setPC_pc', hs4_pc, se21_jal_fv2, add_ofNat_eq]
  have hs5_x1 : s5.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 452) := by
    rw [hs5_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hs4_pc, pc_add_four]
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_def]; simp only [execInstrBr, setPC_mem', setReg_mem', hs4_mem]
  have hs5_reg : ∀ reg : Reg, reg ≠ .x1 → s5.getReg reg = s4.getReg reg := by
    intro reg hr'; rw [hs5_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr']
  -- 6. foldVecSub(W)
  rcases execute_foldVecSub (submission.image .opening) 861 scratchW0 (bfMsgLen (j + 1))
    (scratchState + offR1 + 32 * j) 452 s5 false opening_hasVcrLibFull hhmPos
    (by unfold scratchW0; omega) (by unfold scratchW0; omega)
    (fun k hk => hnotFvLow scratchW0 k (by unfold scratchW0 scratchState; omega))
    (by unfold scratchState offR1; omega) (by unfold scratchState offR1; omega)
    hnotFvR (Or.inr (by unfold scratchW0 scratchState offR1; omega))
    hs5_pc hs5_x1 (by omega)
    (by rw [hs5_reg .x3 (by decide), hs4_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x3])
    (by rw [hs5_reg .x14 (by decide), hs4_x14])
    (by rw [hs5_reg .x15 (by decide), hs4_x15])
    (by rw [hs5_reg .x16 (by decide), hs4_x16]) with
    ⟨s6, hs6_pc, hs6_W, hs6_reg, hs6_mem, hs6_ex⟩
  have hs6_W_eq : ∀ k (hk : k < bfMsgLen (j + 1)),
      readDigest s6 (scratchW0 + 32 * k) = (bfFoldMsg j hj W r ⟨k, hk⟩).bits := by
    intro k hk
    have hL : readDigest s5 (scratchW0 + 32 * k) = (W ⟨k, by omega⟩).bits := by
      rw [readDigest_congr s5 s _ (fun m hm => by
        have h53 : s5.getMem (BitVec.ofNat 64 (scratchW0 + 32 * k + 8 * m)) =
            s3.getMem (BitVec.ofNat 64 (scratchW0 + 32 * k + 8 * m)) := by simp only [MachineState.getMem, hs5_mem]
        rw [h53, hs3_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; right; unfold scratchY0 scratchW0; omega)
                           (by rw [show scratchW0 + 32 * k + 8 * m = scratchW0 + 8 * (4 * k + m) by omega]
                               exact hnotFvLow scratchW0 (4 * k + m) (by unfold scratchW0 scratchState; omega))]
        simp only [MachineState.getMem, hs2_mem])]; exact hW k (by omega)
    have hR : readDigest s5 (scratchW0 + 32 * (k + bfMsgLen (j + 1))) = (W ⟨k + bfMsgLen (j + 1), by omega⟩).bits := by
      rw [readDigest_congr s5 s _ (fun m hm => by
        have h53 : s5.getMem (BitVec.ofNat 64 (scratchW0 + 32 * (k + bfMsgLen (j + 1)) + 8 * m)) =
            s3.getMem (BitVec.ofNat 64 (scratchW0 + 32 * (k + bfMsgLen (j + 1)) + 8 * m)) := by simp only [MachineState.getMem, hs5_mem]
        rw [h53, hs3_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; right; unfold scratchY0 scratchW0; omega)
                           (by rw [show scratchW0 + 32 * (k + bfMsgLen (j + 1)) + 8 * m = scratchW0 + 8 * (4 * (k + bfMsgLen (j + 1)) + m) by omega]
                               exact hnotFvLow scratchW0 (4 * (k + bfMsgLen (j + 1)) + m) (by unfold scratchW0 scratchState; omega))]
        simp only [MachineState.getMem, hs2_mem])]; exact hW (k + bfMsgLen (j + 1)) (by omega)
    have hrr : readDigest s5 (scratchState + offR1 + 32 * j) = r.bits := by
      rw [readDigest_congr s5 s _ (fun m hm => by
        have h53 : s5.getMem (BitVec.ofNat 64 (scratchState + offR1 + 32 * j + 8 * m)) =
            s3.getMem (BitVec.ofNat 64 (scratchState + offR1 + 32 * j + 8 * m)) := by simp only [MachineState.getMem, hs5_mem]
        rw [h53, hs3_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offR1; omega)]; right; unfold scratchY0 scratchState offR1; omega)
                           (hnotFvR m hm)]
        simp only [MachineState.getMem, hs2_mem])]; exact hr
    have h := hs6_W k hk
    dsimp only at h
    rw [hL, hR, hrr] at h
    exact h
  have hs6_x3 : s6.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs6_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
      hs5_reg .x3 (by decide), hs4_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x3]
  have hs6_round : s6.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j := by
    rw [hs6_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRound; omega)]; right; unfold scratchW0 scratchState offSavedRound; omega)
                  (hnotFvState offSavedRound (Or.inl rfl))]
    simp only [MachineState.getMem, hs5_mem]; exact hs3_round
  -- 7. [452..453]: x6 := savedRound, x7 := 3
  have hslChk : HasSlice (submission.image .opening) 452 roundCheckInstrs :=
    slice_of_chunk hasSlice_chunkRound1 97 (by decide) (by decide)
  have h7 := execute_linear_block (submission.image .opening) 452 roundCheckInstrs s6 false hslChk hs6_pc
    (by intro ins h; simp only [roundCheckInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl)
    (by intro k hk; simp only [roundCheckInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, roundCheckInstrs,
            memoryArgumentsValid, memAccess, hs6_x3, signExtend12_ofNat_lt 0x320 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x320 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl)
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = roundCheckInstrs.foldl execInstrBr s6 := ⟨_, rfl⟩
  rw [show roundCheckInstrs.length = 2 from rfl, ← hs7_def] at h7
  have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * 454) := by
    simp only [hs7_def, roundCheckInstrs, List.foldl, execInstrBr, setPC_pc', hs6_pc, pc_add_four]
  have hs7_mem : s7.mem = s6.mem := by
    simp only [hs7_def, roundCheckInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs7_reg : ∀ reg : Reg, reg ≠ .x6 → reg ≠ .x7 → s7.getReg reg = s6.getReg reg := by
    intro reg h6 h7'
    simp only [hs7_def, roundCheckInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h7', not_false_eq_true]
  have hs7_x6 : s7.getReg .x6 = BitVec.ofNat 64 j := by
    simp only [hs7_def, roundCheckInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hs6_x3, signExtend12_ofNat_lt 0x320 (by omega), add_ofNat_eq]
    exact hs6_round
  have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 3 := by
    simp only [hs7_def, roundCheckInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 3 (by omega), BitVec.zero_add]
  -- 8. [454]: BEQ x6 x7 0x0164#13 -> 543 if j = 3 else 455
  have hf_beq : fetch (submission.image .opening) s7 = some (.base (.BEQ .x6 .x7 0x0164#13)) :=
    fetch_of_chunk hasSlice_chunkRound1 99 _ s7 (by decide) (by decide) hs7_pc
  have h8 := execute_step_base (submission.image .opening) s7 false (.BEQ .x6 .x7 0x0164#13) hf_beq rfl rfl
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = execInstrBr s7 (.BEQ .x6 .x7 0x0164#13) := ⟨_, rfl⟩
  rw [← hs8_def] at h8
  have hs8_mem : s8.mem = s6.mem := by
    rw [hs8_def, execInstrBr_br_mem _ _ (Or.inr ⟨.x6, .x7, 0x0164#13, rfl⟩), hs7_mem]
  have hs8_reg : ∀ reg : Reg, s8.getReg reg = s7.getReg reg := by
    intro reg; rw [hs8_def, execInstrBr_br_getReg _ _ reg (Or.inr ⟨.x6, .x7, 0x0164#13, rfl⟩)]
  refine ⟨s8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs8_def]; simp only [execInstrBr, hs7_x6, hs7_x7, hs7_pc, se13_last]
    by_cases h3 : j = 3
    · simp only [h3, ↓reduceIte, beq_self_eq_true, setPC_pc', add_ofNat_eq]
    · have hne : (BitVec.ofNat 64 j == BitVec.ofNat 64 3) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; apply h3
        have hv := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        exact hv
      simp only [h3, ↓reduceIte, hne, Bool.false_eq_true, setPC_pc', pc_add_four]
  · intro k hk
    rw [readDigest_congr s8 s3 _ (fun m hm => by
      have h86 : s8.getMem (BitVec.ofNat 64 (scratchY0 + 32 * k + 8 * m)) =
          s6.getMem (BitVec.ofNat 64 (scratchY0 + 32 * k + 8 * m)) := by simp only [MachineState.getMem, hs8_mem]
      rw [h86, hs6_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; left; unfold scratchY0 scratchW0; omega)
                         (by rw [show scratchY0 + 32 * k + 8 * m = scratchY0 + 8 * (4 * k + m) by omega]
                             exact hnotFvLow scratchY0 (4 * k + m) (by unfold scratchY0 scratchState; omega))]
      simp only [MachineState.getMem, hs5_mem]), hs3_y_eq k hk]
  · intro k hk
    rw [readDigest_congr s8 s6 _ (fun _ _ => by simp only [MachineState.getMem, hs8_mem]), hs6_W_eq k hk]
  · intro reg hreg _
    rcases hreg with ⟨h1', h5', h6', h7', h10', h11', h12', h13', h14', h15', h16', h17', h20', h22', _, h28', h29', h30', h31'⟩
    rw [hs8_reg, hs7_reg reg h6' h7',
        hs6_reg reg h1' h5' h6' h7' h10' h11' h12' h13' h14' h15' h16' h17' h20' h22' h28' h29' h30' h31',
        hs5_reg reg h1', hs4_reg reg h6' h14' h15' h16' h22',
        hs3_reg reg h1' h5' h6' h7' h10' h11' h12' h13' h14' h15' h16' h17' h20' h22' h28' h29' h30' h31',
        hs2_reg reg h1', hs1_reg reg h14' h15' h16']
  · intro reg hreg; subst hreg
    rw [hs8_reg, hs7_reg .x25 (by decide) (by decide),
        hs6_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        hs5_reg .x25 (by decide), hs4_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide),
        hs3_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        hs2_reg .x25 (by decide), hs1_reg .x25 (by decide) (by decide) (by decide)]
  · intro w hY hW' hFv
    have h86 : s8.getMem w = s6.getMem w := by simp only [MachineState.getMem, hs8_mem]
    rw [h86, hs6_mem w hW' hFv]
    have h53 : s5.getMem w = s3.getMem w := by simp only [MachineState.getMem, hs5_mem]
    rw [h53, hs3_mem w hY hFv]
    simp only [MachineState.getMem, hs2_mem]
  · rw [show 15 + 2 * foldVecStepCount (bfMsgLen (j + 1)) =
          3 + (1 + (foldVecStepCount (bfMsgLen (j + 1)) + (7 + (1 + (foldVecStepCount (bfMsgLen (j + 1)) + (2 + 1)))))) by omega,
        execute_compose_pure h1, execute_compose_pure h2, execute_compose_pure hs3_ex,
        execute_compose_pure h4, execute_compose_pure h5, execute_compose_pure hs6_ex,
        execute_compose_pure h7, h8]
    simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

/-- Full Phase 2 theorem (`idx 350 → 455 / 543`). -/
theorem execute_om1_emit_fold {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (j pPtr : Nat) (hj : j < 4)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 2048 ≤ pPtr) (hpHi : pPtr + 64 ≤ MEMORY_BYTES)
    (tr c0 c2 : Digest) (y W : Fin (bfMsgLen j) → GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 350))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j)
    (hhm : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 1)))
    (htr : readDigest s (scratchState + offTR) = tr)
    (hc0 : readDigest s (scratchState + offTmpD) = c0)
    (hc2 : readDigest s (scratchState + offTmpE) = c2)
    (hy : ∀ k (hk : k < bfMsgLen j), readDigest s (scratchY0 + 32 * k) = (y ⟨k, hk⟩).bits)
    (hW : ∀ k (hk : k < bfMsgLen j), readDigest s (scratchW0 + 32 * k) = (W ⟨k, hk⟩).bits) :
    let tr1 := combine compress tr c0
    let tr2 := combine compress tr1 c2
    let r : GF256 := ⟨tr2⟩
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if j = 3 then 543 else 455)) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 64) ∧
      readDigest s' pPtr = c0 ∧
      readDigest s' (pPtr + 32) = c2 ∧
      readDigest s' (scratchState + offTR) = tr2 ∧
      readDigest s' (scratchState + offR1 + 32 * j) = tr2 ∧
      (∀ k (hk : k < bfMsgLen (j + 1)), readDigest s' (scratchY0 + 32 * k) = (bfFoldMsg j hj y r ⟨k, hk⟩).bits) ∧
      (∀ k (hk : k < bfMsgLen (j + 1)), readDigest s' (scratchW0 + 32 * k) = (bfFoldMsg j hj W r ⟨k, hk⟩).bits) ∧
      (∀ reg : Reg, Om1EmitFoldPresReg reg → s'.getReg reg = s.getReg reg) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchY0 ∨ scratchY0 + 32 * bfMsgLen (j + 1) ≤ w.toNat) →
        (w.toNat < scratchW0 ∨ scratchW0 + 32 * bfMsgLen (j + 1) ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offR1 + 32 * j ∨ scratchState + offR1 + 32 * j + 32 ≤ w.toNat) →
        (w.toNat < pPtr ∨ pPtr + 64 ≤ w.toNat) →
        ¬ FoldVecScratch w →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) (om1EmitFoldSteps j) s false) =
        pure ⟨.unfinished, s', om1EmitFoldCycles j, 2⟩ := by
  intro tr1 tr2 r
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hmlLe : bfMsgLen j ≤ 16 := by unfold bfMsgLen; interval_cases j <;> decide
  have hhmLe : bfMsgLen (j + 1) ≤ 8 := by unfold bfMsgLen; interval_cases j <;> decide
  rcases emit_absorb_save impl compress hcomp j pPtr hj hpA hpLo hpHi tr c0 c2 s
    hpc hx3 hx21 hx25 hround htr hc0 hc2 with
    ⟨s1, hs1_pc, hs1_x25, hs1_x22, hs1_c0, hs1_c2, hs1_tr, hs1_r, hs1_reg, hs1_mem, hs1_ex⟩
  have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
  have hs1_round : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j := by
    rw [hs1_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRound; omega)]; right; unfold scratchCompress scratchState offSavedRound; omega)
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRound; omega)]; right; unfold scratchState offTR offSavedRound; omega)
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRound; omega)]; right; unfold scratchState offR1 offSavedRound; omega)
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRound; omega)]; left; unfold scratchState offSavedRound at *; omega)]
    exact hround
  have hs1_hm : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 1)) := by
    rw [hs1_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedHalfMsg; omega)]; right; unfold scratchCompress scratchState offSavedHalfMsg; omega)
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedHalfMsg; omega)]; right; unfold scratchState offTR offSavedHalfMsg; omega)
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedHalfMsg; omega)]; right; unfold scratchState offR1 offSavedHalfMsg; omega)
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedHalfMsg; omega)]; left; unfold scratchState offSavedHalfMsg at *; omega)]
    exact hhm
  have hs1_y : ∀ k (hk : k < bfMsgLen j), readDigest s1 (scratchY0 + 32 * k) = (y ⟨k, hk⟩).bits := fun k hk => by
    rw [readDigest_congr s1 s _ (fun m hm => hs1_mem _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; right; unfold scratchCompress scratchY0; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; left; unfold scratchY0 scratchState offTR; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; left; unfold scratchY0 scratchState offR1; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; left; unfold scratchY0 scratchState at *; omega))]
    exact hy k hk
  have hs1_W : ∀ k (hk : k < bfMsgLen j), readDigest s1 (scratchW0 + 32 * k) = (W ⟨k, hk⟩).bits := fun k hk => by
    rw [readDigest_congr s1 s _ (fun m hm => hs1_mem _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; right; unfold scratchCompress scratchW0; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; left; unfold scratchW0 scratchState offTR; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; left; unfold scratchW0 scratchState offR1; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; left; unfold scratchW0 scratchState at *; omega))]
    exact hW k hk
  rcases fold_yW_branch j hj y W r s1 hs1_pc hs1_x3 hs1_x22 hs1_round hs1_hm hs1_r hs1_y hs1_W with
    ⟨s2, hs2_pc, hs2_y, hs2_W, hs2_reg, hs2_x25, hs2_mem, hs2_ex⟩
  have hnotFvRange : ∀ (addr : Nat) (k : Nat), k < 4 →
      (addr + 32 ≤ scratchState + offTmpA ∨ scratchState + offSavedR + 8 ≤ addr) →
      addr + 32 ≤ MEMORY_BYTES →
      ¬ FoldVecScratch (BitVec.ofNat 64 (addr + 8 * k)) := by
    intro addr k hk hsep hB h
    have hv : (BitVec.ofNat 64 (addr + 8 * k)).toNat = addr + 8 * k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rcases h with ⟨h1, h2⟩ | h | h | h | h
    · rw [hv] at h1 h2; rcases hsep with hsep | hsep <;> (simp only [scratchState, offTmpA, offTmpB, offSavedR] at h1 h2 hsep; omega)
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
      rcases hsep with hsep | hsep <;> (simp only [scratchState, offTmpA, offSavedRA, offSavedR] at this hsep; omega)
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA2; omega)] at this
      rcases hsep with hsep | hsep <;> (simp only [scratchState, offTmpA, offSavedRA2, offSavedR] at this hsep; omega)
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
      rcases hsep with hsep | hsep <;> (simp only [scratchState, offTmpA, offSavedL, offSavedR] at this hsep; omega)
    · have := congrArg BitVec.toNat h; rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
      rcases hsep with hsep | hsep <;> (simp only [scratchState, offTmpA, offSavedR] at this hsep; omega)
  refine ⟨s2, hs2_pc, by rw [hs2_x25 .x25 rfl, hs1_x25], ?_, ?_, ?_, ?_, hs2_y, hs2_W, ?_, ?_, ?_⟩
  · rw [readDigest_congr s2 s1 _ (fun k hk => hs2_mem _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; unfold scratchY0 scratchState at *; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; unfold scratchW0 scratchState at *; omega)
      (hnotFvRange pPtr k hk (Or.inr (by unfold scratchState offSavedR at *; omega)) (by omega))), hs1_c0]
  · rw [readDigest_congr s2 s1 _ (fun k hk => hs2_mem _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; unfold scratchY0 scratchState at *; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; unfold scratchW0 scratchState at *; omega)
      (hnotFvRange (pPtr + 32) k hk (Or.inr (by unfold scratchState offSavedR at *; omega)) (by omega))), hs1_c2]
  · rw [readDigest_congr s2 s1 _ (fun k hk => hs2_mem _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)]; right; unfold scratchY0 scratchState offTR; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)]; right; unfold scratchW0 scratchState offTR; omega)
      (hnotFvRange (scratchState + offTR) k hk (Or.inl (by unfold scratchState offTR offTmpA; omega)) (by unfold scratchState offTR; omega))), hs1_tr]
  · rw [readDigest_congr s2 s1 _ (fun k hk => hs2_mem _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offR1; omega)]; right; unfold scratchY0 scratchState offR1; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offR1; omega)]; right; unfold scratchW0 scratchState offR1; omega)
      (hnotFvRange (scratchState + offR1 + 32 * j) k hk (Or.inl (by unfold scratchState offR1 offTmpA; omega)) (by unfold scratchState offR1; omega))), hs1_r]
  · intro reg hreg
    rw [hs2_reg reg hreg hreg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hs1_reg reg hreg.2.1 hreg.2.2.1 hreg.2.2.2.2.1 hreg.2.2.2.2.2.1 hreg.2.2.2.2.2.2.1
          hreg.2.2.2.2.2.2.2.1 hreg.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hreg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · intro w hC hY hW' hTR hR hP hFv
    rw [hs2_mem w hY hW' hFv, hs1_mem w hC hTR hR hP]
  · rw [show om1EmitFoldSteps j = 90 + (15 + 2 * foldVecStepCount (bfMsgLen (j + 1))) by
          unfold om1EmitFoldSteps; omega,
        execute_add, simulateQ_bind, hs1_ex, pure_bind]
    simp only [resume, ↓reduceIte]
    rw [simulateQ_bind, hs2_ex, simulateQ_pure, pure_bind, simulateQ_pure]
    simp only [Execution.charge, Nat.add_zero]
    congr 1; congr 1; unfold om1EmitFoldCycles; omega

end CommitGolfCandidate.OpeningRoundEmitFold
