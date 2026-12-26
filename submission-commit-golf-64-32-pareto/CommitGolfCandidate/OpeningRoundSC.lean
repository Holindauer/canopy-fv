import CommitGolfCandidate.OpeningRoundHelpers
import CommitGolfCandidate.VcrSubGfMul

/-!
# Mode 1 Opening Round — Phase 1: Sumcheck Accumulator Loop (`idx 255 → 350`)

For round `j < 4` (`halfMsg = bfMsgLen (j + 1)`), zeroes `tmpD` and `tmpE` and runs
the `halfMsg`-iteration `om1-sc-i` loop computing:
- `scratchState + offTmpD = (scCoeff0 j hj y W).bits`
- `scratchState + offTmpE = (scCoeff2 j hj y W).bits`
in `9 + 12954 * bfMsgLen (j + 1)` steps/cycles and `0` oracle calls.
-/

namespace CommitGolfCandidate.OpeningRoundSC

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubGfMul CommitGolfCandidate.CanopySumcheck
open CommitGolfCandidate.CanopyVCRSpec CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.OpeningChunks CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.OpeningRoundHelpers

/-- Step and cycle count for `om1-sc-i` initialization and loop (`idx 255 → 350`). -/
def om1ScStepCount (j : Nat) : Nat := 9 + 12954 * bfMsgLen (j + 1)

private def scPre1Instrs : List Instr :=
  [.SLLI .x6 .x20 0x05#6, .ADDI .x10 .x6 0x200#12, .ADDI .x11 .x6 0x400#12,
   .ADDI .x12 .x3 0x1c0#12]

private def scPreYInstrs : List Instr :=
  [.LD .x7 .x3 0x358#12, .SLLI .x7 .x7 0x05#6, .SLLI .x6 .x20 0x05#6,
   .ADDI .x10 .x6 0x200#12, .ADD .x11 .x10 .x7]

private def scPreWInstrs : List Instr :=
  [.LD .x7 .x3 0x358#12, .SLLI .x7 .x7 0x05#6, .SLLI .x6 .x20 0x05#6,
   .ADDI .x10 .x6 0x400#12, .ADD .x11 .x10 .x7]

private def scPre2Instrs : List Instr :=
  [.ADDI .x10 .x3 0x180#12, .ADDI .x11 .x3 0x1a0#12, .ADDI .x12 .x3 0x1c0#12]

private def scTailInstrs : List Instr :=
  [.ADDI .x20 .x20 0x001#12, .LD .x6 .x3 0x358#12]

private theorem se21_jal_gf1 : signExtend21 0x000944#21 = BitVec.ofNat 64 (4 * 593) := by decide
private theorem se21_jal_gf2 : signExtend21 0x00084c#21 = BitVec.ofNat 64 (4 * 531) := by decide
private theorem se13_scBack  : signExtend13 0x1eac#13 = -BitVec.ofNat 64 (4 * 85) := by decide
private theorem pc_scBack :
    BitVec.ofNat 64 (0x1000 + 4 * 349) + -BitVec.ofNat 64 (4 * 85) =
      BitVec.ofNat 64 (0x1000 + 4 * 264) := by decide

/-- Addresses inside `scratchState` written by `om1-sc-i` (`tmpA..tmpD` and `tmpE`). -/
def Om1ScScratch (w : Word) : Prop :=
  (scratchState + offTmpA ≤ w.toNat ∧ w.toNat < scratchState + offTmpD + 32) ∨
  (scratchState + offTmpE ≤ w.toNat ∧ w.toNat < scratchState + offTmpE + 32)

/-- Registers preserved across `om1-sc-i`. -/
def Om1ScPresReg (r : Reg) : Prop :=
  r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧
  r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x20 ∧ r ≠ .x22 ∧
  r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

private theorem om1ScPresReg_x3 : Om1ScPresReg .x3 := by unfold Om1ScPresReg; decide

private theorem not_scScratch_hm :
    ¬ Om1ScScratch (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) := by
  intro h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedHalfMsg; omega)] at h1 h2
    simp only [scratchState, offTmpA, offTmpD, offTmpE, offSavedHalfMsg] at h1 h2; omega

private theorem not_scScratch_y (k m : Nat) (hk : k < 16) (hm : m < 4) :
    ¬ Om1ScScratch (BitVec.ofNat 64 (scratchY0 + 32 * k + 8 * m)) := by
  intro h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)] at h1
    unfold scratchY0 scratchState offTmpA at h1; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)] at h1
    unfold scratchY0 scratchState offTmpE at h1; omega

private theorem not_scScratch_W (k m : Nat) (hk : k < 16) (hm : m < 4) :
    ¬ Om1ScScratch (BitVec.ofNat 64 (scratchW0 + 32 * k + 8 * m)) := by
  intro h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)] at h1
    unfold scratchW0 scratchState offTmpA at h1; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)] at h1
    unfold scratchW0 scratchState offTmpE at h1; omega

private theorem not_in_subrange_of_not_scScratch (w : Word) (off : Nat)
    (hoff : off = offTmpA ∨ off = offTmpB ∨ off = offTmpC ∨ off = offTmpD)
    (hw : ¬ Om1ScScratch w) :
    w.toNat < scratchState + off ∨ scratchState + off + 32 ≤ w.toNat := by
  by_contra h
  have h1 : scratchState + off ≤ w.toNat := by omega
  have h2 : w.toNat < scratchState + off + 32 := by omega
  apply hw; left
  rcases hoff with rfl | rfl | rfl | rfl <;>
    (simp only [scratchState, offTmpA, offTmpB, offTmpC, offTmpD] at h1 h2 ⊢; omega)

private theorem not_in_tmpE_of_not_scScratch (w : Word) (hw : ¬ Om1ScScratch w) :
    w.toNat < scratchState + offTmpE ∨ scratchState + offTmpE + 32 ≤ w.toNat := by
  by_contra h
  apply hw; right; omega

/-- Part 1 (`idx 264 → 285`, `21 + gfMulStepCount` steps): `tmpD ^= y[i] * W[i]`. -/
private theorem sc_iter_part1 (i : Nat) (hi : i < 8) (yi Wi acc0 : GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 264))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 i)
    (hyi : readDigest s (scratchY0 + 32 * i) = yi.bits)
    (hWi : readDigest s (scratchW0 + 32 * i) = Wi.bits)
    (hc0 : readDigest s (scratchState + offTmpD) = acc0.bits) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 285) ∧
      s'.getReg .x20 = BitVec.ofNat 64 i ∧
      readDigest s' (scratchState + offTmpD) = (acc0 + yi * Wi).bits ∧
      (∀ r : Reg, Om1ScPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchState + offTmpC ∨ scratchState + offTmpD + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) (21 + gfMulStepCount) s false =
        pure ⟨.unfinished, s', 21 + gfMulStepCount, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hslPre1 : HasSlice (submission.image .opening) 264 scPre1Instrs :=
    slice_of_chunk hasSlice_chunkRound0 9 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) 264 scPre1Instrs s false hslPre1 hpc
    (by intro ins h; simp only [scPre1Instrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [scPre1Instrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = scPre1Instrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show scPre1Instrs.length = 4 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 268) := by
    simp only [hs1_def, scPre1Instrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, scPre1Instrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → s1.getReg r = s.getReg r := by
    intro r h6 h10 h11 h12
    simp only [hs1_def, scPre1Instrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h10, h11, h12, not_false_eq_true]
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 (scratchY0 + 32 * i) := by
    simp only [hs1_def, scPre1Instrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx20,
      show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega),
      signExtend12_ofNat_lt 0x200 (by omega), add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by unfold scratchY0; omega)
  have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (scratchW0 + 32 * i) := by
    simp only [hs1_def, scPre1Instrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx20,
      show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega),
      signExtend12_ofNat_lt 0x400 (by omega), add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by unfold scratchW0; omega)
  have hs1_x12 : s1.getReg .x12 = BitVec.ofNat 64 (scratchState + offTmpC) := by
    simp only [hs1_def, scPre1Instrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
      signExtend12_ofNat_lt 0x1c0 (by omega), add_ofNat_eq]
    rfl
  have hf_jal1 : fetch (submission.image .opening) s1 = some (.base (.JAL .x1 0x000944#21)) :=
    fetch_of_chunk hasSlice_chunkRound0 13 _ s1 (by decide) (by decide) hs1_pc
  have h2 := execute_step_base (submission.image .opening) s1 false (.JAL .x1 0x000944#21) hf_jal1 rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.JAL .x1 0x000944#21) := ⟨_, rfl⟩
  rw [← hs2_def] at h2
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 861) := by
    rw [hs2_def]; simp only [execInstrBr, setPC_pc', hs1_pc, se21_jal_gf1, add_ofNat_eq]
  have hs2_x1 : s2.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 269) := by
    rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hs1_pc, pc_add_four]
  have hs2_mem : s2.mem = s.mem := by
    rw [hs2_def]; simp only [execInstrBr, setPC_mem', setReg_mem', hs1_mem]
  have hs2_reg : ∀ r : Reg, r ≠ .x1 → s2.getReg r = s1.getReg r := by
    intro r hr; rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  rcases execute_gfMulSub (submission.image .opening) 861 (scratchY0 + 32 * i) (scratchW0 + 32 * i)
    (scratchState + offTmpC) 269 s2 false opening_hasVcrLibFull.toBasic hs2_pc hs2_x1 (by omega)
    (by rw [hs2_reg .x10 (by decide), hs1_x10])
    (by rw [hs2_reg .x11 (by decide), hs1_x11])
    (by rw [hs2_reg .x12 (by decide), hs1_x12])
    (by unfold scratchY0; omega) (by unfold scratchY0; omega)
    (by unfold scratchW0; omega) (by unfold scratchW0; omega)
    (by unfold scratchState offTmpC; omega) (by unfold scratchState offTmpC; omega) with
    ⟨s3, hs3_post, hs3_ex⟩
  have hs3_tmpC : readDigest s3 (scratchState + offTmpC) = (yi * Wi).bits := by
    have hL : readDigest s2 (scratchY0 + 32 * i) = yi.bits := by
      rw [readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]; exact hyi
    have hR : readDigest s2 (scratchW0 + 32 * i) = Wi.bits := by
      rw [readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]; exact hWi
    have h := hs3_post.digest_eq; rw [hL, hR] at h; exact h
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs3_post.reg_pres .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs2_reg .x3 (by decide), hs1_reg .x3 (by decide) (by decide) (by decide) (by decide), hx3]
  have hs3_x20 : s3.getReg .x20 = BitVec.ofNat 64 i := by
    rw [hs3_post.reg_pres .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs2_reg .x20 (by decide), hs1_reg .x20 (by decide) (by decide) (by decide) (by decide), hx20]
  have hslXorD : HasSlice (submission.image .opening) 269
      (xorDigestInstrs .x3 .x3 .x3 offTmpD offTmpC offTmpD) :=
    slice_of_chunk hasSlice_chunkRound0 14 (by decide) (by decide)
  rcases execute_xorDigest_post (submission.image .opening) 269 .x3 .x3 .x3 offTmpD offTmpC offTmpD
    scratchState scratchState scratchState s3 hslXorD hs3_post.pc_eq hs3_x3 hs3_x3 hs3_x3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold offTmpD; omega) (by unfold offTmpC; omega) (by unfold offTmpD; omega)
    (by unfold scratchState offTmpD; omega) (by unfold scratchState offTmpC; omega)
    (by unfold scratchState offTmpD; omega)
    (by unfold offTmpD; omega) (by unfold offTmpC; omega) (by unfold offTmpD; omega)
    (by unfold scratchState offTmpD; omega) (by unfold scratchState offTmpC; omega)
    (by unfold scratchState offTmpD; omega)
    (Or.inr (Or.inr rfl)) (Or.inl (by unfold scratchState offTmpC offTmpD; omega)) with
    ⟨s4, hs4_pc, hs4_tmpD, hs4_reg, hs4_mem, hs4_ex⟩
  have hs3_tmpD : readDigest s3 (scratchState + offTmpD) = acc0.bits := by
    rw [readDigest_congr s3 s _ (fun k hk => by
      rw [hs3_post.mem_pres _ (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpD; omega)]
        right; unfold scratchState offTmpC offTmpD; omega)]
      simp only [MachineState.getMem, hs2_mem])]
    exact hc0
  refine ⟨s4, hs4_pc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs4_reg .x20 (by decide) (by decide), hs3_x20]
  · rw [hs4_tmpD, hs3_tmpD, hs3_tmpC, GF256.add_bits]
  · intro r hr
    rcases hr with ⟨h1', h5', h6', h7', h10', h11', h12', h13', h14', h15', h16', h17', _, h22', h28', h29', h30', h31'⟩
    rw [hs4_reg r h6' h7',
        hs3_post.reg_pres r h5' h6' h7' h13' h14' h15' h16' h17' h22' h28' h29' h30' h31',
        hs2_reg r h1', hs1_reg r h6' h10' h11' h12']
  · intro w hw
    rw [hs4_mem w (by rcases hw with h | h; left; simp only [scratchState, offTmpC, offTmpD] at h ⊢; omega; right; exact h)]
    rw [hs3_post.mem_pres w (by rcases hw with h | h; left; exact h; right; simp only [scratchState, offTmpC, offTmpD] at h ⊢; omega)]
    simp only [MachineState.getMem, hs2_mem]
  · rw [show 21 + gfMulStepCount = 4 + (1 + (gfMulStepCount + 16)) by omega,
        execute_compose_pure h1, execute_compose_pure h2, execute_compose_pure hs3_ex, hs4_ex]
    simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

/-- Part 2 (`idx 285 → 327`, `42` steps): `tmpA := yL ^ yR` and `tmpB := WL ^ WR`. -/
private theorem sc_iter_part2 (i halfMsg : Nat) (hi : i < halfMsg) (hhmLe : halfMsg ≤ 8)
    (yL yR WL WR : GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 285))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 i)
    (hhm : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 halfMsg)
    (hyL : readDigest s (scratchY0 + 32 * i) = yL.bits)
    (hyR : readDigest s (scratchY0 + 32 * (i + halfMsg)) = yR.bits)
    (hWL : readDigest s (scratchW0 + 32 * i) = WL.bits)
    (hWR : readDigest s (scratchW0 + 32 * (i + halfMsg)) = WR.bits) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 327) ∧
      s'.getReg .x20 = BitVec.ofNat 64 i ∧
      readDigest s' (scratchState + offTmpA) = (yL + yR).bits ∧
      readDigest s' (scratchState + offTmpB) = (WL + WR).bits ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpB + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 42 s false = pure ⟨.unfinished, s', 42, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hslPreY : HasSlice (submission.image .opening) 285 scPreYInstrs :=
    slice_of_chunk hasSlice_chunkRound0 30 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) 285 scPreYInstrs s false hslPreY hpc
    (by intro ins h; simp only [scPreYInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [scPreYInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, scPreYInstrs,
            memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x358 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl
        · rfl
        · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = scPreYInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show scPreYInstrs.length = 5 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 290) := by
    simp only [hs1_def, scPreYInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, scPreYInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → s1.getReg r = s.getReg r := by
    intro r h6 h7 h10 h11
    simp only [hs1_def, scPreYInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h7, h10, h11, not_false_eq_true]
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 (scratchY0 + 32 * i) := by
    simp only [hs1_def, scPreYInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx20,
      show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega),
      signExtend12_ofNat_lt 0x200 (by omega), add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by unfold scratchY0; omega)
  have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (scratchY0 + 32 * (i + halfMsg)) := by
    simp only [hs1_def, scPreYInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hx3, hx20, signExtend12_ofNat_lt 0x358 (by omega),
      signExtend12_ofNat_lt 0x200 (by omega), add_ofNat_eq]
    rw [show scratchState + 0x358 = scratchState + offSavedHalfMsg from rfl, hhm,
        show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega),
        bv_shl_k _ 5 (by omega), add_ofNat_eq, add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by unfold scratchY0; omega)
  have hslXorA : HasSlice (submission.image .opening) 290 (xorDigestInstrs .x10 .x11 .x3 0 0 offTmpA) :=
    slice_of_chunk hasSlice_chunkRound0 35 (by decide) (by decide)
  rcases execute_xorDigest_post (submission.image .opening) 290 .x10 .x11 .x3 0 0 offTmpA
    (scratchY0 + 32 * i) (scratchY0 + 32 * (i + halfMsg)) scratchState s1 hslXorA hs1_pc
    hs1_x10 hs1_x11 (by rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide), hx3])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by unfold offTmpA; omega)
    (by unfold scratchY0; omega) (by unfold scratchY0; omega) (by unfold scratchState offTmpA; omega)
    (by omega) (by omega) (by unfold offTmpA; omega)
    (by unfold scratchY0; omega) (by unfold scratchY0; omega) (by unfold scratchState offTmpA; omega)
    (Or.inl (by unfold scratchY0 scratchState offTmpA; omega))
    (Or.inl (by unfold scratchY0 scratchState offTmpA; omega)) with
    ⟨s2, hs2_pc, hs2_tmpA, hs2_reg, hs2_mem, hs2_ex⟩
  simp only [Nat.add_zero] at hs2_tmpA
  have hs2_tmpA_eq : readDigest s2 (scratchState + offTmpA) = (yL + yR).bits := by
    rw [hs2_tmpA,
        readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem]),
        readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem]),
        hyL, hyR, GF256.add_bits]
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide), hs1_reg .x3 (by decide) (by decide) (by decide) (by decide), hx3]
  have hs2_x20 : s2.getReg .x20 = BitVec.ofNat 64 i := by
    rw [hs2_reg .x20 (by decide) (by decide), hs1_reg .x20 (by decide) (by decide) (by decide) (by decide), hx20]
  have hs2_hm : s2.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 halfMsg := by
    rw [hs2_mem _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedHalfMsg; omega)]
      right; unfold scratchState offTmpA offSavedHalfMsg; omega)]
    simp only [MachineState.getMem, hs1_mem]; exact hhm
  have hslPreW : HasSlice (submission.image .opening) 306 scPreWInstrs :=
    slice_of_chunk hasSlice_chunkRound0 51 (by decide) (by decide)
  have h3 := execute_linear_block (submission.image .opening) 306 scPreWInstrs s2 false hslPreW hs2_pc
    (by intro ins h; simp only [scPreWInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [scPreWInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, scPreWInstrs,
            memoryArgumentsValid, memAccess, hs2_x3, signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x358 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl
        · rfl
        · rfl)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = scPreWInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
  rw [show scPreWInstrs.length = 5 from rfl, ← hs3_def] at h3
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 311) := by
    simp only [hs3_def, scPreWInstrs, List.foldl, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  have hs3_mem : s3.mem = s2.mem := by
    simp only [hs3_def, scPreWInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs3_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → s3.getReg r = s2.getReg r := by
    intro r h6 h7 h10 h11
    simp only [hs3_def, scPreWInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h7, h10, h11, not_false_eq_true]
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 (scratchW0 + 32 * i) := by
    simp only [hs3_def, scPreWInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x20,
      show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega),
      signExtend12_ofNat_lt 0x400 (by omega), add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by unfold scratchW0; omega)
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 (scratchW0 + 32 * (i + halfMsg)) := by
    simp only [hs3_def, scPreWInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hs2_x3, hs2_x20, signExtend12_ofNat_lt 0x358 (by omega),
      signExtend12_ofNat_lt 0x400 (by omega), add_ofNat_eq]
    rw [show scratchState + 0x358 = scratchState + offSavedHalfMsg from rfl, hs2_hm,
        show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega),
        bv_shl_k _ 5 (by omega), add_ofNat_eq, add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by unfold scratchW0; omega)
  have hslXorB : HasSlice (submission.image .opening) 311 (xorDigestInstrs .x10 .x11 .x3 0 0 offTmpB) :=
    slice_of_chunk hasSlice_chunkRound0 56 (by decide) (by decide)
  rcases execute_xorDigest_post (submission.image .opening) 311 .x10 .x11 .x3 0 0 offTmpB
    (scratchW0 + 32 * i) (scratchW0 + 32 * (i + halfMsg)) scratchState s3 hslXorB hs3_pc
    hs3_x10 hs3_x11 (by rw [hs3_reg .x3 (by decide) (by decide) (by decide) (by decide), hs2_x3])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by unfold offTmpB; omega)
    (by unfold scratchW0; omega) (by unfold scratchW0; omega) (by unfold scratchState offTmpB; omega)
    (by omega) (by omega) (by unfold offTmpB; omega)
    (by unfold scratchW0; omega) (by unfold scratchW0; omega) (by unfold scratchState offTmpB; omega)
    (Or.inl (by unfold scratchW0 scratchState offTmpB; omega))
    (Or.inl (by unfold scratchW0 scratchState offTmpB; omega)) with
    ⟨s4, hs4_pc, hs4_tmpB, hs4_reg, hs4_mem, hs4_ex⟩
  simp only [Nat.add_zero] at hs4_tmpB
  refine ⟨s4, hs4_pc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs4_reg .x20 (by decide) (by decide), hs3_reg .x20 (by decide) (by decide) (by decide) (by decide), hs2_x20]
  · rw [readDigest_congr s4 s2 _ (fun k hk => by
      rw [hs4_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpA; omega)]; left; unfold scratchState offTmpA offTmpB; omega)]
      simp only [MachineState.getMem, hs3_mem]), hs2_tmpA_eq]
  · have hL : readDigest s3 (scratchW0 + 32 * i) = WL.bits := by
      rw [readDigest_congr s3 s _ (fun k hk => by
        have h32 : s3.getMem (BitVec.ofNat 64 (scratchW0 + 32 * i + 8 * k)) =
            s2.getMem (BitVec.ofNat 64 (scratchW0 + 32 * i + 8 * k)) := by
          simp only [MachineState.getMem, hs3_mem]
        rw [h32, hs2_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; left; unfold scratchW0 scratchState offTmpA; omega)]
        simp only [MachineState.getMem, hs1_mem])]; exact hWL
    have hR : readDigest s3 (scratchW0 + 32 * (i + halfMsg)) = WR.bits := by
      rw [readDigest_congr s3 s _ (fun k hk => by
        have h32 : s3.getMem (BitVec.ofNat 64 (scratchW0 + 32 * (i + halfMsg) + 8 * k)) =
            s2.getMem (BitVec.ofNat 64 (scratchW0 + 32 * (i + halfMsg) + 8 * k)) := by
          simp only [MachineState.getMem, hs3_mem]
        rw [h32, hs2_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; left; unfold scratchW0 scratchState offTmpA; omega)]
        simp only [MachineState.getMem, hs1_mem])]; exact hWR
    rw [hs4_tmpB, hL, hR, GF256.add_bits]
  · intro r h6 h7 h10 h11
    rw [hs4_reg r h6 h7, hs3_reg r h6 h7 h10 h11, hs2_reg r h6 h7, hs1_reg r h6 h7 h10 h11]
  · intro w hw
    rw [hs4_mem w (by rcases hw with h | h; left; simp only [scratchState, offTmpA, offTmpB] at h ⊢; omega; right; exact h)]
    have h32 : s3.getMem w = s2.getMem w := by simp only [MachineState.getMem, hs3_mem]
    rw [h32, hs2_mem w (by rcases hw with h | h; left; exact h; right; simp only [scratchState, offTmpA, offTmpB] at h ⊢; omega)]
    simp only [MachineState.getMem, hs1_mem]
  · rw [show (42 : Nat) = 5 + (16 + (5 + 16)) from rfl,
        execute_compose_pure h1, execute_compose_pure hs2_ex, execute_compose_pure h3, hs4_ex]
    simp only [pure_bind, Execution.charge]

/-- Part 3 (`idx 327 → 350/264`, `23 + gfMulStepCount` steps): `tmpE ^= tmpA * tmpB`, `x20 += 1`, `BNE`. -/
private theorem sc_iter_part3 (i halfMsg : Nat) (hi : i < halfMsg) (hhmLe : halfMsg ≤ 8)
    (a b acc2 : GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 327))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 i)
    (hhm : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 halfMsg)
    (hA : readDigest s (scratchState + offTmpA) = a.bits)
    (hB : readDigest s (scratchState + offTmpB) = b.bits)
    (hc2 : readDigest s (scratchState + offTmpE) = acc2.bits) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if i + 1 = halfMsg then 350 else 264)) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (i + 1) ∧
      readDigest s' (scratchState + offTmpE) = (acc2 + a * b).bits ∧
      (∀ r : Reg, Om1ScPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchState + offTmpC ∨ scratchState + offTmpC + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpE ∨ scratchState + offTmpE + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) (23 + gfMulStepCount) s false =
        pure ⟨.unfinished, s', 23 + gfMulStepCount, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hslPre2 : HasSlice (submission.image .opening) 327 scPre2Instrs :=
    slice_of_chunk hasSlice_chunkRound0 72 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) 327 scPre2Instrs s false hslPre2 hpc
    (by intro ins h; simp only [scPre2Instrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [scPre2Instrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = scPre2Instrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show scPre2Instrs.length = 3 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 330) := by
    simp only [hs1_def, scPre2Instrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, scPre2Instrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → s1.getReg r = s.getReg r := by
    intro r h10 h11 h12
    simp only [hs1_def, scPre2Instrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h10, h11, h12, not_false_eq_true]
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 (scratchState + offTmpA) := by
    simp only [hs1_def, scPre2Instrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
      signExtend12_ofNat_lt 0x180 (by omega), add_ofNat_eq]; rfl
  have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (scratchState + offTmpB) := by
    simp only [hs1_def, scPre2Instrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
      signExtend12_ofNat_lt 0x1a0 (by omega), add_ofNat_eq]; rfl
  have hs1_x12 : s1.getReg .x12 = BitVec.ofNat 64 (scratchState + offTmpC) := by
    simp only [hs1_def, scPre2Instrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
      signExtend12_ofNat_lt 0x1c0 (by omega), add_ofNat_eq]; rfl
  have hf_jal2 : fetch (submission.image .opening) s1 = some (.base (.JAL .x1 0x00084c#21)) :=
    fetch_of_chunk hasSlice_chunkRound0 75 _ s1 (by decide) (by decide) hs1_pc
  have h2 := execute_step_base (submission.image .opening) s1 false (.JAL .x1 0x00084c#21) hf_jal2 rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.JAL .x1 0x00084c#21) := ⟨_, rfl⟩
  rw [← hs2_def] at h2
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 861) := by
    rw [hs2_def]; simp only [execInstrBr, setPC_pc', hs1_pc, se21_jal_gf2, add_ofNat_eq]
  have hs2_x1 : s2.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 331) := by
    rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hs1_pc, pc_add_four]
  have hs2_mem : s2.mem = s.mem := by
    rw [hs2_def]; simp only [execInstrBr, setPC_mem', setReg_mem', hs1_mem]
  have hs2_reg : ∀ r : Reg, r ≠ .x1 → s2.getReg r = s1.getReg r := by
    intro r hr; rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  rcases execute_gfMulSub (submission.image .opening) 861 (scratchState + offTmpA)
    (scratchState + offTmpB) (scratchState + offTmpC) 331 s2 false opening_hasVcrLibFull.toBasic
    hs2_pc hs2_x1 (by omega)
    (by rw [hs2_reg .x10 (by decide), hs1_x10])
    (by rw [hs2_reg .x11 (by decide), hs1_x11])
    (by rw [hs2_reg .x12 (by decide), hs1_x12])
    (by unfold scratchState offTmpA; omega) (by unfold scratchState offTmpA; omega)
    (by unfold scratchState offTmpB; omega) (by unfold scratchState offTmpB; omega)
    (by unfold scratchState offTmpC; omega) (by unfold scratchState offTmpC; omega) with
    ⟨s3, hs3_post, hs3_ex⟩
  have hs3_tmpC : readDigest s3 (scratchState + offTmpC) = (a * b).bits := by
    have h1' : readDigest s2 (scratchState + offTmpA) = a.bits := by
      rw [readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]; exact hA
    have h2' : readDigest s2 (scratchState + offTmpB) = b.bits := by
      rw [readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]; exact hB
    have h := hs3_post.digest_eq; rw [h1', h2'] at h; exact h
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs3_post.reg_pres .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs2_reg .x3 (by decide), hs1_reg .x3 (by decide) (by decide) (by decide), hx3]
  have hs3_x20 : s3.getReg .x20 = BitVec.ofNat 64 i := by
    rw [hs3_post.reg_pres .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs2_reg .x20 (by decide), hs1_reg .x20 (by decide) (by decide) (by decide), hx20]
  have hslXorE : HasSlice (submission.image .opening) 331
      (xorDigestInstrs .x3 .x3 .x3 offTmpE offTmpC offTmpE) :=
    slice_of_chunk hasSlice_chunkRound0 76 (by decide) (by decide)
  rcases execute_xorDigest_post (submission.image .opening) 331 .x3 .x3 .x3 offTmpE offTmpC offTmpE
    scratchState scratchState scratchState s3 hslXorE hs3_post.pc_eq hs3_x3 hs3_x3 hs3_x3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold offTmpE; omega) (by unfold offTmpC; omega) (by unfold offTmpE; omega)
    (by unfold scratchState offTmpE; omega) (by unfold scratchState offTmpC; omega)
    (by unfold scratchState offTmpE; omega)
    (by unfold offTmpE; omega) (by unfold offTmpC; omega) (by unfold offTmpE; omega)
    (by unfold scratchState offTmpE; omega) (by unfold scratchState offTmpC; omega)
    (by unfold scratchState offTmpE; omega)
    (Or.inr (Or.inr rfl)) (Or.inl (by unfold scratchState offTmpC offTmpE; omega)) with
    ⟨s4, hs4_pc, hs4_tmpE, hs4_reg, hs4_mem, hs4_ex⟩
  have hs4_tmpE_eq : readDigest s4 (scratchState + offTmpE) = (acc2 + a * b).bits := by
    have hprev : readDigest s3 (scratchState + offTmpE) = acc2.bits := by
      rw [readDigest_congr s3 s _ (fun k hk => by
        rw [hs3_post.mem_pres _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpE; omega)]; right; unfold scratchState offTmpC offTmpE; omega)]
        simp only [MachineState.getMem, hs2_mem])]; exact hc2
    rw [hs4_tmpE, hprev, hs3_tmpC, GF256.add_bits]
  have hs4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs4_reg .x3 (by decide) (by decide), hs3_x3]
  have hs4_x20 : s4.getReg .x20 = BitVec.ofNat 64 i := by rw [hs4_reg .x20 (by decide) (by decide), hs3_x20]
  have hs4_hm : s4.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 halfMsg := by
    rw [hs4_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedHalfMsg; omega)]; left; unfold scratchState offTmpE offSavedHalfMsg; omega),
        hs3_post.mem_pres _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedHalfMsg; omega)]; right; unfold scratchState offTmpC offSavedHalfMsg; omega)]
    simp only [MachineState.getMem, hs2_mem]; exact hhm
  have hslTail : HasSlice (submission.image .opening) 347 scTailInstrs :=
    slice_of_chunk hasSlice_chunkRound0 92 (by decide) (by decide)
  have h5 := execute_linear_block (submission.image .opening) 347 scTailInstrs s4 false hslTail hs4_pc
    (by intro ins h; simp only [scTailInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl)
    (by intro k hk; simp only [scTailInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            scTailInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs4_x3,
            signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x358 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega))
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = scTailInstrs.foldl execInstrBr s4 := ⟨_, rfl⟩
  rw [show scTailInstrs.length = 2 from rfl, ← hs5_def] at h5
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 349) := by
    simp only [hs5_def, scTailInstrs, List.foldl, execInstrBr, setPC_pc', hs4_pc, pc_add_four]
  have hs5_mem : s5.mem = s4.mem := by
    simp only [hs5_def, scTailInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs5_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s5.getReg r = s4.getReg r := by
    intro r h6 h20
    simp only [hs5_def, scTailInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h20, not_false_eq_true]
  have hs5_x20 : s5.getReg .x20 = BitVec.ofNat 64 (i + 1) := by
    simp only [hs5_def, scTailInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs4_x20,
      signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
  have hs5_x6 : s5.getReg .x6 = BitVec.ofNat 64 halfMsg := by
    simp only [hs5_def, scTailInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq,
      not_false_eq_true, hs4_x3, signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
    exact hs4_hm
  have hf_bne : fetch (submission.image .opening) s5 = some (.base (.BNE .x20 .x6 0x1eac#13)) :=
    fetch_of_chunk hasSlice_chunkRound0 94 _ s5 (by decide) (by decide) hs5_pc
  have h6 := execute_step_base (submission.image .opening) s5 false (.BNE .x20 .x6 0x1eac#13) hf_bne rfl rfl
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = execInstrBr s5 (.BNE .x20 .x6 0x1eac#13) := ⟨_, rfl⟩
  rw [← hs6_def] at h6
  have hs6_mem : s6.mem = s4.mem := by
    rw [hs6_def, execInstrBr_br_mem _ _ (Or.inl ⟨.x20, .x6, 0x1eac#13, rfl⟩), hs5_mem]
  have hs6_reg : ∀ r : Reg, s6.getReg r = s5.getReg r := by
    intro r; rw [hs6_def, execInstrBr_br_getReg _ _ r (Or.inl ⟨.x20, .x6, 0x1eac#13, rfl⟩)]
  refine ⟨s6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs6_def]; simp only [execInstrBr, hs5_x20, hs5_x6, hs5_pc, se13_scBack]
    by_cases hdone : i + 1 = halfMsg
    · simp only [hdone, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, setPC_pc', pc_add_four]
    · have hne : (BitVec.ofNat 64 (i + 1) != BitVec.ofNat 64 halfMsg) = true := by
        rw [bne_iff_ne]; intro heq; apply hdone
        have hv := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        exact hv
      simp only [hdone, ↓reduceIte, hne, setPC_pc', pc_scBack]
  · rw [hs6_reg, hs5_x20]
  · rw [readDigest_congr s6 s4 _ (fun _ _ => by simp only [MachineState.getMem, hs6_mem]), hs4_tmpE_eq]
  · intro r hr
    rcases hr with ⟨h1', h5', h6', h7', h10', h11', h12', h13', h14', h15', h16', h17', h20', h22', h28', h29', h30', h31'⟩
    rw [hs6_reg, hs5_reg r h6' h20', hs4_reg r h6' h7',
        hs3_post.reg_pres r h5' h6' h7' h13' h14' h15' h16' h17' h22' h28' h29' h30' h31',
        hs2_reg r h1', hs1_reg r h10' h11' h12']
  · intro w hC hE
    have h64 : s6.getMem w = s4.getMem w := by simp only [MachineState.getMem, hs6_mem]
    rw [h64, hs4_mem w hE, hs3_post.mem_pres w hC]
    simp only [MachineState.getMem, hs2_mem]
  · rw [show 23 + gfMulStepCount = 3 + (1 + (gfMulStepCount + (16 + (2 + 1)))) by omega,
        execute_compose_pure h1, execute_compose_pure h2, execute_compose_pure hs3_ex,
        execute_compose_pure hs4_ex, execute_compose_pure h5, h6]
    simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

private theorem sc_iter_step (j : Nat) (hj : j < 4)
    (y W : Fin (bfMsgLen j) → GF256) (i : Nat) (hi : i < bfMsgLen (j + 1))
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 264))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 i)
    (hhm : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 1)))
    (hy : ∀ k (hk : k < bfMsgLen j), readDigest s (scratchY0 + 32 * k) = (y ⟨k, hk⟩).bits)
    (hW : ∀ k (hk : k < bfMsgLen j), readDigest s (scratchW0 + 32 * k) = (W ⟨k, hk⟩).bits)
    (hc0 : readDigest s (scratchState + offTmpD) = (scSum0Prefix j hj y W i).bits)
    (hc2 : readDigest s (scratchState + offTmpE) = (scSum2Prefix j hj y W i).bits) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if i + 1 = bfMsgLen (j + 1) then 350 else 264)) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (i + 1) ∧
      readDigest s' (scratchState + offTmpD) = (scSum0Prefix j hj y W (i + 1)).bits ∧
      readDigest s' (scratchState + offTmpE) = (scSum2Prefix j hj y W (i + 1)).bits ∧
      (∀ r : Reg, Om1ScPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, ¬ Om1ScScratch w → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 12954 s false =
        pure ⟨.unfinished, s', 12954, 0⟩ := by
  have hhmLe : bfMsgLen (j + 1) ≤ 8 := by unfold bfMsgLen; interval_cases j <;> decide
  have hmlEq : bfMsgLen j = 2 * bfMsgLen (j + 1) := by unfold bfMsgLen; interval_cases j <;> decide
  have hiJ : i < bfMsgLen j := by omega
  have hiR : i + bfMsgLen (j + 1) < bfMsgLen j := by omega
  rcases sc_iter_part1 i (by omega) (y ⟨i, hiJ⟩) (W ⟨i, hiJ⟩) (scSum0Prefix j hj y W i) s
    hpc hx3 hx20 (hy i hiJ) (hW i hiJ) hc0 with
    ⟨s1, hs1_pc, hs1_x20, hs1_tmpD, hs1_reg, hs1_mem, hs1_ex⟩
  have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs1_reg .x3 om1ScPresReg_x3, hx3]
  have hs1_hm : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 1)) := by
    rw [hs1_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedHalfMsg; omega)]; right; unfold scratchState offTmpD offSavedHalfMsg; omega)]
    exact hhm
  have hs1_y : ∀ k (hk : k < bfMsgLen j), readDigest s1 (scratchY0 + 32 * k) = (y ⟨k, hk⟩).bits := fun k hk => by
    rw [readDigest_congr s1 s _ (fun m hm => hs1_mem _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; left; unfold scratchY0 scratchState offTmpC; omega))]
    exact hy k hk
  have hs1_W : ∀ k (hk : k < bfMsgLen j), readDigest s1 (scratchW0 + 32 * k) = (W ⟨k, hk⟩).bits := fun k hk => by
    rw [readDigest_congr s1 s _ (fun m hm => hs1_mem _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; left; unfold scratchW0 scratchState offTmpC; omega))]
    exact hW k hk
  rcases sc_iter_part2 i (bfMsgLen (j + 1)) hi hhmLe (y ⟨i, hiJ⟩) (y ⟨i + bfMsgLen (j + 1), hiR⟩)
    (W ⟨i, hiJ⟩) (W ⟨i + bfMsgLen (j + 1), hiR⟩) s1 hs1_pc hs1_x3 hs1_x20 hs1_hm
    (hs1_y i hiJ) (hs1_y (i + bfMsgLen (j + 1)) hiR) (hs1_W i hiJ) (hs1_W (i + bfMsgLen (j + 1)) hiR) with
    ⟨s2, hs2_pc, hs2_x20, hs2_tmpA, hs2_tmpB, hs2_reg, hs2_mem, hs2_ex⟩
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide), hs1_x3]
  have hs2_hm : s2.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 1)) := by
    rw [hs2_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedHalfMsg; omega)]; right; unfold scratchState offTmpB offSavedHalfMsg; omega)]
    exact hs1_hm
  have hs2_tmpE : readDigest s2 (scratchState + offTmpE) = (scSum2Prefix j hj y W i).bits := by
    rw [readDigest_congr s2 s _ (fun k hk => by
      rw [hs2_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpE; omega)]; right; unfold scratchState offTmpB offTmpE; omega)]
      exact hs1_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpE; omega)]; right; unfold scratchState offTmpD offTmpE; omega))]
    exact hc2
  rcases sc_iter_part3 i (bfMsgLen (j + 1)) hi hhmLe
    (y ⟨i, hiJ⟩ + y ⟨i + bfMsgLen (j + 1), hiR⟩) (W ⟨i, hiJ⟩ + W ⟨i + bfMsgLen (j + 1), hiR⟩)
    (scSum2Prefix j hj y W i) s2 hs2_pc hs2_x3 hs2_x20 hs2_hm hs2_tmpA hs2_tmpB hs2_tmpE with
    ⟨s3, hs3_pc, hs3_x20, hs3_tmpE, hs3_reg, hs3_mem, hs3_ex⟩
  refine ⟨s3, hs3_pc, hs3_x20, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readDigest_congr s3 s1 _ (fun k hk => by
      rw [hs3_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpD; omega)]; right; unfold scratchState offTmpC offTmpD; omega)
                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpD; omega)]; left; unfold scratchState offTmpD offTmpE; omega)]
      exact hs2_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpD; omega)]; right; unfold scratchState offTmpB offTmpD; omega))]
    rw [hs1_tmpD, scSum0Prefix_succ j hj y W i hi]; rfl
  · rw [hs3_tmpE, scSum2Prefix_succ j hj y W i hi]; rfl
  · intro r hr
    rw [hs3_reg r hr, hs2_reg r hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1, hs1_reg r hr]
  · intro w hw
    rw [hs3_mem w (not_in_subrange_of_not_scScratch w offTmpC (Or.inr (Or.inr (Or.inl rfl))) hw)
                  (not_in_tmpE_of_not_scScratch w hw),
        hs2_mem w (by by_contra h; apply hw; left; simp only [scratchState, offTmpA, offTmpB, offTmpD] at h ⊢; omega),
        hs1_mem w (by by_contra h; apply hw; left; simp only [scratchState, offTmpA, offTmpC, offTmpD] at h ⊢; omega)]
  · rw [show (12954 : Nat) = (21 + gfMulStepCount) + (42 + (23 + gfMulStepCount)) by unfold gfMulStepCount; omega,
        execute_compose_pure hs1_ex, execute_compose_pure hs2_ex, hs3_ex]
    simp only [pure_bind, Execution.charge]

private theorem execute_sc_loop (j : Nat) (hj : j < 4)
    (y W : Fin (bfMsgLen j) → GF256) :
    ∀ (rem : Nat) (_hrem : rem < bfMsgLen (j + 1)) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 264) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x20 = BitVec.ofNat 64 (bfMsgLen (j + 1) - 1 - rem) →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 1)) →
      (∀ k (hk : k < bfMsgLen j), readDigest s (scratchY0 + 32 * k) = (y ⟨k, hk⟩).bits) →
      (∀ k (hk : k < bfMsgLen j), readDigest s (scratchW0 + 32 * k) = (W ⟨k, hk⟩).bits) →
      readDigest s (scratchState + offTmpD) = (scSum0Prefix j hj y W (bfMsgLen (j + 1) - 1 - rem)).bits →
      readDigest s (scratchState + offTmpE) = (scSum2Prefix j hj y W (bfMsgLen (j + 1) - 1 - rem)).bits →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 350) ∧
        readDigest s' (scratchState + offTmpD) = (scCoeff0 j hj y W).bits ∧
        readDigest s' (scratchState + offTmpE) = (scCoeff2 j hj y W).bits ∧
        (∀ r : Reg, Om1ScPresReg r → s'.getReg r = s.getReg r) ∧
        (∀ w : Word, ¬ Om1ScScratch w → s'.getMem w = s.getMem w) ∧
        execute (submission.image .opening) (12954 * (rem + 1)) s false =
          pure ⟨.unfinished, s', 12954 * (rem + 1), 0⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro hrem s hpc hx3 hx20 hhm hy hW hc0 hc2
    have hi : bfMsgLen (j + 1) - 1 - 0 < bfMsgLen (j + 1) := by omega
    rcases sc_iter_step j hj y W (bfMsgLen (j + 1) - 1 - 0) hi s hpc hx3 hx20 hhm hy hW hc0 hc2 with
      ⟨s', hpc', _, hc0', hc2', hreg', hmem', hex'⟩
    have hdone : bfMsgLen (j + 1) - 1 - 0 + 1 = bfMsgLen (j + 1) := by omega
    rw [hdone] at hpc' hc0' hc2'
    simp only [↓reduceIte, scSum0Prefix_full, scSum2Prefix_full] at hpc' hc0' hc2'
    exact ⟨s', hpc', hc0', hc2', hreg', hmem', by simpa only [Nat.zero_add, Nat.mul_one] using hex'⟩
  | succ rem' ih =>
    intro hrem s hpc hx3 hx20 hhm hy hW hc0 hc2
    have hi : bfMsgLen (j + 1) - 1 - (rem' + 1) < bfMsgLen (j + 1) := by omega
    have hne : bfMsgLen (j + 1) - 1 - (rem' + 1) + 1 ≠ bfMsgLen (j + 1) := by omega
    have hnext : bfMsgLen (j + 1) - 1 - (rem' + 1) + 1 = bfMsgLen (j + 1) - 1 - rem' := by omega
    rcases sc_iter_step j hj y W (bfMsgLen (j + 1) - 1 - (rem' + 1)) hi s hpc hx3 hx20 hhm hy hW hc0 hc2 with
      ⟨s1, hpc1, hx20_1, hc0_1, hc2_1, hreg1, hmem1, hex1⟩
    simp only [hne, ↓reduceIte] at hpc1
    rw [hnext] at hx20_1 hc0_1 hc2_1
    have hmlLe : bfMsgLen j ≤ 16 := by unfold bfMsgLen; interval_cases j <;> decide
    rcases ih (by omega) s1 hpc1
      (by rw [hreg1 .x3 om1ScPresReg_x3, hx3])
      hx20_1
      (by rw [hmem1 _ not_scScratch_hm]; exact hhm)
      (fun k hk => by
        rw [readDigest_congr s1 s _ (fun m hm => hmem1 _ (not_scScratch_y k m (by omega) hm))]
        exact hy k hk)
      (fun k hk => by
        rw [readDigest_congr s1 s _ (fun m hm => hmem1 _ (not_scScratch_W k m (by omega) hm))]
        exact hW k hk)
      hc0_1 hc2_1 with
      ⟨s2, hpc2, hc0_2, hc2_2, hreg2, hmem2, hex2⟩
    refine ⟨s2, hpc2, hc0_2, hc2_2, ?_, ?_, ?_⟩
    · intro r hr; rw [hreg2 r hr, hreg1 r hr]
    · intro w hw; rw [hmem2 w hw, hmem1 w hw]
    · rw [show 12954 * (rem' + 1 + 1) = 12954 + 12954 * (rem' + 1) by ring,
          execute_compose_pure hex1, hex2]
      simp only [pure_bind, Execution.charge]

/-- Execute `om1-round` sumcheck accumulator phase (`idx 255 → 350`) for round `j < 4`. -/
theorem execute_om1_sc (j : Nat) (hj : j < 4)
    (y W : Fin (bfMsgLen j) → GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 255))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hhm : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 1)))
    (hy : ∀ k (hk : k < bfMsgLen j), readDigest s (scratchY0 + 32 * k) = (y ⟨k, hk⟩).bits)
    (hW : ∀ k (hk : k < bfMsgLen j), readDigest s (scratchW0 + 32 * k) = (W ⟨k, hk⟩).bits) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 350) ∧
      readDigest s' (scratchState + offTmpD) = (scCoeff0 j hj y W).bits ∧
      readDigest s' (scratchState + offTmpE) = (scCoeff2 j hj y W).bits ∧
      (∀ r : Reg, Om1ScPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, ¬ Om1ScScratch w → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) (om1ScStepCount j) s false =
        pure ⟨.unfinished, s', om1ScStepCount j, 0⟩ := by
  have hhmPos : 0 < bfMsgLen (j + 1) := by unfold bfMsgLen; interval_cases j <;> decide
  have hmlLe : bfMsgLen j ≤ 16 := by unfold bfMsgLen; interval_cases j <;> decide
  have hslZD : HasSlice (submission.image .opening) 255 (zeroDigestInstrs offTmpD) :=
    slice_of_chunk hasSlice_chunkRound0 0 (by decide) (by decide)
  rcases execute_zeroDigest_post (submission.image .opening) 255 offTmpD s hslZD hpc hx3
    (by unfold offTmpD; omega) (by unfold offTmpD; omega) with
    ⟨s1, hs1_pc, hs1_tmpD, hs1_reg, hs1_mem, hs1_ex⟩
  have hslZE : HasSlice (submission.image .opening) 259 (zeroDigestInstrs offTmpE) :=
    slice_of_chunk hasSlice_chunkRound0 4 (by decide) (by decide)
  rcases execute_zeroDigest_post (submission.image .opening) 259 offTmpE s1 hslZE hs1_pc
    (by rw [hs1_reg .x3, hx3]) (by unfold offTmpE; omega) (by unfold offTmpE; omega) with
    ⟨s2, hs2_pc, hs2_tmpE, hs2_reg, hs2_mem, hs2_ex⟩
  have hf_z20 : fetch (submission.image .opening) s2 = some (.base (.ADDI .x20 .x0 0x000#12)) :=
    fetch_of_chunk hasSlice_chunkRound0 8 _ s2 (by decide) (by decide) hs2_pc
  have h3 := execute_step_base (submission.image .opening) s2 false (.ADDI .x20 .x0 0x000#12) hf_z20 rfl rfl
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = execInstrBr s2 (.ADDI .x20 .x0 0x000#12) := ⟨_, rfl⟩
  rw [← hs3_def] at h3
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 264) := by
    rw [hs3_def]; simp only [execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs3_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ (by decide : Reg.x3 ≠ .x20),
      hs2_reg .x3, hs1_reg .x3, hx3]
  have hs3_x20 : s3.getReg .x20 = BitVec.ofNat 64 (bfMsgLen (j + 1) - 1 - (bfMsgLen (j + 1) - 1)) := by
    rw [Nat.sub_self, hs3_def]
    simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq,
      not_false_eq_true, signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]
  have hs3_mem_ns : ∀ w : Word, ¬ Om1ScScratch w → s3.getMem w = s.getMem w := by
    intro w hw
    rw [hs3_def]; simp only [execInstrBr, getMem_setPC', getMem_setReg']
    rw [hs2_mem w (not_in_tmpE_of_not_scScratch w hw)]
    exact hs1_mem w (not_in_subrange_of_not_scScratch w offTmpD (Or.inr (Or.inr (Or.inr rfl))) hw)
  have hs3_tmpD : readDigest s3 (scratchState + offTmpD) =
      (scSum0Prefix j hj y W (bfMsgLen (j + 1) - 1 - (bfMsgLen (j + 1) - 1))).bits := by
    rw [Nat.sub_self, scSum0Prefix_zero]
    rw [readDigest_congr s3 s1 _ (fun k hk => by
      rw [hs3_def]; simp only [execInstrBr, getMem_setPC', getMem_setReg']
      exact hs2_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpD; omega)]; left; unfold scratchState offTmpD offTmpE; omega))]
    exact hs1_tmpD
  have hs3_tmpE : readDigest s3 (scratchState + offTmpE) =
      (scSum2Prefix j hj y W (bfMsgLen (j + 1) - 1 - (bfMsgLen (j + 1) - 1))).bits := by
    rw [Nat.sub_self, scSum2Prefix_zero]
    rw [readDigest_congr s3 s2 _ (fun _ _ => by rw [hs3_def]; simp only [execInstrBr, getMem_setPC', getMem_setReg'])]
    exact hs2_tmpE
  rcases execute_sc_loop j hj y W (bfMsgLen (j + 1) - 1) (by omega) s3 hs3_pc hs3_x3 hs3_x20
    (by rw [hs3_mem_ns _ not_scScratch_hm]; exact hhm)
    (fun k hk => by
      rw [readDigest_congr s3 s _ (fun m hm => hs3_mem_ns _ (not_scScratch_y k m (by omega) hm))]
      exact hy k hk)
    (fun k hk => by
      rw [readDigest_congr s3 s _ (fun m hm => hs3_mem_ns _ (not_scScratch_W k m (by omega) hm))]
      exact hW k hk)
    hs3_tmpD hs3_tmpE with
    ⟨s4, hs4_pc, hs4_c0, hs4_c2, hs4_reg, hs4_mem, hs4_ex⟩
  refine ⟨s4, hs4_pc, hs4_c0, hs4_c2, ?_, ?_, ?_⟩
  · intro r hr
    rw [hs4_reg r hr, hs3_def]
    simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hs2_reg r, hs1_reg r]
  · intro w hw; rw [hs4_mem w hw, hs3_mem_ns w hw]
  · have hsteps : om1ScStepCount j = 4 + (4 + (1 + 12954 * (bfMsgLen (j + 1) - 1 + 1))) := by
      unfold om1ScStepCount; rw [Nat.sub_add_cancel hhmPos]; omega
    rw [hsteps, execute_compose_pure hs1_ex, execute_compose_pure hs2_ex,
        execute_compose_pure h3, hs4_ex]
    simp only [pure_bind, Execution.charge, instructionCycles, ← hsteps]

end CommitGolfCandidate.OpeningRoundSC
