import CommitGolfCandidate.OpeningRoundFoldLoop

/-!
# Mode 1 Opening Round — Phase 3b: `cosetTreeSub`, `rt_{j+1}` Emit/Absorb, Pointer Advance (`478 → 255`) & Final `zeta'` (`543 → 583`)
-/

namespace CommitGolfCandidate.OpeningRoundTreeAdv

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubCoset CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.OpeningChunks
open CommitGolfCandidate.Rv64Helpers CommitGolfCandidate.OpeningRoundHelpers
open CommitGolfCandidate.OpeningRoundFoldLoop

/-- Step count for Phase 3b (`idx 478 → 255`, `j < 3`). -/
def om1TreeAdvSteps (j : Nat) : Nat := 65 + cosetTreeStepCount (bfCodeLen (j + 2))

/-- Cycle count for Phase 3b (`idx 478 → 255`, `j < 3`). -/
def om1TreeAdvCycles (j : Nat) : Nat :=
  64 + COMPRESSION_CYCLES + cosetTreeCycleCount (bfCodeLen (j + 2))

/-- Compression oracle call count for Phase 3b (`idx 478 → 255`, `j < 3`). -/
def om1TreeAdvCalls (j : Nat) : Nat := 1 + cosetTreeCallCount (bfCodeLen (j + 2))

private def ctArgsInstrs : List Instr :=
  [.LD .x14 .x3 0x348#12, .LD .x15 .x3 0x350#12, .LD .x16 .x3 0x360#12, .SRLI .x16 .x16 0x01#6]

private def rtPtrInstrs : List Instr :=
  [.LD .x22 .x3 0x350#12, .ADDI .x22 .x22 0x020#12]

private theorem step_ld_x3 {idx off : Nat} {rd : Reg} (h_off : off < 2048) (h_al : off % 8 = 0)
    (h_rd : rd ≠ .x0) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hf : fetch (submission.image .opening) s = some (.base (.LD rd .x3 (BitVec.ofNat 12 off)))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      s'.getReg rd = s.getMem (BitVec.ofNat 64 (scratchState + off)) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) ∧
      s'.mem = s.mem ∧
      execute (submission.image .opening) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hvalid : memoryArgumentsValid s (.LD rd .x3 (BitVec.ofNat 12 off)) = true := by
    simp only [memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt off h_off, add_ofNat_eq]
    exact memValid_ld_sd scratchState off (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
  have hstep := execute_step_base (submission.image .opening) s false (.LD rd .x3 (BitVec.ofNat 12 off)) hf rfl hvalid
  refine ⟨execInstrBr s (.LD rd .x3 (BitVec.ofNat 12 off)), ?_, ?_, ?_, ?_, hstep⟩
  · simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  · simp only [execInstrBr, getReg_setPC', getReg_setReg_eq' _ _ h_rd, hx3, signExtend12_ofNat_lt off h_off, add_ofNat_eq]
  · intro r hr; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  · simp only [execInstrBr, setPC_mem', setReg_mem']

private theorem step_sd_x3 {idx off : Nat} {rs : Reg} (h_off : off < 2048) (h_al : off % 8 = 0)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hf : fetch (submission.image .opening) s = some (.base (.SD .x3 rs (BitVec.ofNat 12 off)))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getReg rs ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ w, w ≠ BitVec.ofNat 64 (scratchState + off) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hvalid : memoryArgumentsValid s (.SD .x3 rs (BitVec.ofNat 12 off)) = true := by
    simp only [memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt off h_off, add_ofNat_eq]
    exact memValid_ld_sd scratchState off (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
  have hstep := execute_step_base (submission.image .opening) s false (.SD .x3 rs (BitVec.ofNat 12 off)) hf rfl hvalid
  refine ⟨execInstrBr s (.SD .x3 rs (BitVec.ofNat 12 off)), ?_, ?_, ?_, ?_, hstep⟩
  · simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  · simp only [execInstrBr, getMem_setPC', hx3, signExtend12_ofNat_lt off h_off, add_ofNat_eq, getMem_setMem_eq']
  · intro r; simp only [execInstrBr, getReg_setPC', getReg_setMem']
  · intro w hw; simp only [execInstrBr, getMem_setPC', hx3, signExtend12_ofNat_lt off h_off, add_ofNat_eq]
    exact getMem_setMem_ne' _ _ hw

private theorem step_slli5 {idx : Nat} {rd rs : Reg} (h_rd : rd ≠ .x0) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hf : fetch (submission.image .opening) s = some (.base (.SLLI rd rs 0x05#6))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      s'.getReg rd = (s.getReg rs <<< (0x05#6 : BitVec 6).toNat) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) ∧
      s'.mem = s.mem ∧
      execute (submission.image .opening) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have hstep := execute_step_base (submission.image .opening) s false (.SLLI rd rs 0x05#6) hf rfl rfl
  refine ⟨execInstrBr s (.SLLI rd rs 0x05#6), ?_, ?_, ?_, ?_, hstep⟩
  · simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  · simp only [execInstrBr, getReg_setPC', getReg_setReg_eq' _ _ h_rd]
  · intro r hr; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  · simp only [execInstrBr, setPC_mem', setReg_mem']

private theorem step_srli1 {idx : Nat} {rd rs : Reg} (h_rd : rd ≠ .x0) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hf : fetch (submission.image .opening) s = some (.base (.SRLI rd rs 0x01#6))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      s'.getReg rd = (s.getReg rs >>> (0x01#6 : BitVec 6).toNat) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) ∧
      s'.mem = s.mem ∧
      execute (submission.image .opening) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have hstep := execute_step_base (submission.image .opening) s false (.SRLI rd rs 0x01#6) hf rfl rfl
  refine ⟨execInstrBr s (.SRLI rd rs 0x01#6), ?_, ?_, ?_, ?_, hstep⟩
  · simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  · simp only [execInstrBr, getReg_setPC', getReg_setReg_eq' _ _ h_rd]
  · intro r hr; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  · simp only [execInstrBr, setPC_mem', setReg_mem']

private theorem step_add {idx : Nat} {rd r1 r2 : Reg} (h_rd : rd ≠ .x0) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hf : fetch (submission.image .opening) s = some (.base (.ADD rd r1 r2))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      s'.getReg rd = s.getReg r1 + s.getReg r2 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) ∧
      s'.mem = s.mem ∧
      execute (submission.image .opening) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have hstep := execute_step_base (submission.image .opening) s false (.ADD rd r1 r2) hf rfl rfl
  refine ⟨execInstrBr s (.ADD rd r1 r2), ?_, ?_, ?_, ?_, hstep⟩
  · simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  · simp only [execInstrBr, getReg_setPC', getReg_setReg_eq' _ _ h_rd]
  · intro r hr; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  · simp only [execInstrBr, setPC_mem', setReg_mem']

private theorem step_addi1 {idx : Nat} {rd rs : Reg} (h_rd : rd ≠ .x0) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hf : fetch (submission.image .opening) s = some (.base (.ADDI rd rs 0x001#12))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      s'.getReg rd = s.getReg rs + BitVec.ofNat 64 1 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) ∧
      s'.mem = s.mem ∧
      execute (submission.image .opening) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have hstep := execute_step_base (submission.image .opening) s false (.ADDI rd rs 0x001#12) hf rfl rfl
  refine ⟨execInstrBr s (.ADDI rd rs 0x001#12), ?_, ?_, ?_, ?_, hstep⟩
  · simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  · simp only [execInstrBr, getReg_setPC', getReg_setReg_eq' _ _ h_rd, signExtend12_ofNat_lt 1 (by omega)]
  · intro r hr; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  · simp only [execInstrBr, setPC_mem', setReg_mem']

private theorem se21_jal_ct   : signExtend21 0x00069c#21 = BitVec.ofNat 64 (4 * 423) := by decide
private theorem se21_jal_loop : signExtend21 0x1ffb84#21 = -BitVec.ofNat 64 (4 * 287) := by decide
private theorem pc_loopBack :
    BitVec.ofNat 64 (0x1000 + 4 * 542) + -BitVec.ofNat 64 (4 * 287) =
      BitVec.ofNat 64 (0x1000 + 4 * 255) := by decide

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

private theorem hasSlice_fsZeta :
    HasSlice (submission.image .opening) 553 (VcrMacrosExtra.fsAbsorbInstrs .x22 0) := by
  have ha : HasSlice (submission.image .opening) 553 (chunkRound2.drop 98) :=
    slice_of_chunk hasSlice_chunkRound2 98 (by decide) (by decide)
  have hb : HasSlice (submission.image .opening) 555 (chunkRound3.take 28) :=
    slice_of_chunk hasSlice_chunkRound3 0 (by decide) (by decide)
  have hab := hasSlice_append_chunks ha (by simpa only [show (chunkRound2.drop 98).length = 2 by decide] using hb)
  have heq : chunkRound2.drop 98 ++ chunkRound3.take 28 = VcrMacrosExtra.fsAbsorbInstrs .x22 0 := by decide
  rwa [heq] at hab

/-- Interval covering the 6 round-state words (`0x320 .. 0x368`) updated by `execute_om1_advance`. -/
def IsRoundStateWord (w : Word) : Prop :=
  scratchState + 0x320 ≤ w.toNat ∧ w.toNat < scratchState + 0x368

private theorem ne_rs_word (off : Nat) (h1 : 0x320 ≤ off) (h2 : off < 0x368)
    (w : Word) (hw : ¬ IsRoundStateWord w) :
    w ≠ BitVec.ofNat 64 (scratchState + off) := by
  intro heq; apply hw
  unfold IsRoundStateWord
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState; omega)]
  exact ⟨by omega, by omega⟩

private theorem ne_rs_pair (a b : Nat) (hab : a ≠ b) (ha : a < 2048) (hb : b < 2048) :
    BitVec.ofNat 64 (scratchState + a) ≠ BitVec.ofNat 64 (scratchState + b) := by
  intro heq
  have hv := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold scratchState; omega),
      Nat.mod_eq_of_lt (by unfold scratchState; omega)] at hv
  omega

private theorem shr1_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> (0x01#6 : BitVec 6).toNat) = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      show (0x01#6 : BitVec 6).toNat = 1 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]

private theorem step_jal_x0 {imm : BitVec 21} (s : MachineState)
    (hf : fetch (submission.image .opening) s = some (.base (.JAL .x0 imm))) :
    ∃ s',
      s'.pc = s.pc + signExtend21 imm ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      s'.mem = s.mem ∧
      execute (submission.image .opening) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have hstep := execute_step_base (submission.image .opening) s false (.JAL .x0 imm) hf rfl rfl
  refine ⟨execInstrBr s (.JAL .x0 imm), ?_, ?_, ?_, hstep⟩
  · simp only [execInstrBr, setPC_pc']
  · intro r; simp only [execInstrBr, getReg_setPC']
    by_cases h0 : r = .x0
    · subst h0; simp only [getReg_x0']
    · exact getReg_setReg_ne' _ _ h0
  · simp only [execInstrBr, setPC_mem', setReg_mem']

/-- Sub-lemma for `[524..542]` (`19` steps/cycles, `0` oracle calls), stepping one opaque state at a time. -/
private theorem execute_om1_advance (j : Nat) (hj : j < 3) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 524))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j)
    (hnext : s.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 (bfCodeAddr (j + 1)))
    (hmt : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMTNext)) = BitVec.ofNat 64 (bfMtAddr (j + 1)))
    (hhm : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 1)))
    (hhc : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 (bfCodeLen (j + 1))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 255) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 (j + 1) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeCur)) = BitVec.ofNat 64 (bfCodeAddr (j + 1)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 (bfCodeAddr (j + 2)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedMTNext)) = BitVec.ofNat 64 (bfMtAddr (j + 2)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 2)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 (bfCodeLen (j + 2)) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x14 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, ¬ IsRoundStateWord w → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 19 s false = pure ⟨.unfinished, s', 19, 0⟩ := by
  have h_cn : bfMtAddr (j + 1) + bfCodeLen (j + 1) * 2 ^ 5 = bfCodeAddr (j + 2) := by
    unfold bfMtAddr bfCodeLen bfCodeAddr; interval_cases j <;> decide
  have h_hc : bfCodeLen (j + 1) / 2 = bfCodeLen (j + 2) := by
    unfold bfCodeLen; interval_cases j <;> decide
  have h_mt : bfCodeAddr (j + 2) + bfCodeLen (j + 2) * 2 ^ 5 = bfMtAddr (j + 2) := by
    unfold bfCodeAddr bfCodeLen bfMtAddr; interval_cases j <;> decide
  have h_hm : bfMsgLen (j + 1) / 2 = bfMsgLen (j + 2) := by
    unfold bfMsgLen; interval_cases j <;> decide
  have h_hc_le : bfCodeLen (j + 1) ≤ 32 := by unfold bfCodeLen; interval_cases j <;> decide
  have h_hm_le : bfMsgLen (j + 1) ≤ 8 := by unfold bfMsgLen; interval_cases j <;> decide
  -- 524: LD x6, x3, 0x348
  rcases step_ld_x3 (idx := 524) (off := 0x348) (rd := .x6) (by decide) (by decide) (by decide) s hpc hx3
    (fetch_of_chunk hasSlice_chunkRound2 69 _ s (by decide) (by decide) hpc) with
    ⟨s1, h1_pc, h1_x6, h1_reg, h1_mem, h1_ex⟩
  have h1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [h1_reg .x3 (by decide), hx3]
  -- 525: SD x3, x6, 0x340
  rcases step_sd_x3 (idx := 525) (off := 0x340) (rs := .x6) (by decide) (by decide) s1 h1_pc h1_x3
    (fetch_of_chunk hasSlice_chunkRound2 70 _ s1 (by decide) (by decide) h1_pc) with
    ⟨s2, h2_pc, h2_cc, h2_reg, h2_mem, h2_ex⟩
  have h2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [h2_reg .x3, h1_x3]
  -- 526: LD x7, x3, 0x360
  rcases step_ld_x3 (idx := 526) (off := 0x360) (rd := .x7) (by decide) (by decide) (by decide) s2 h2_pc h2_x3
    (fetch_of_chunk hasSlice_chunkRound2 71 _ s2 (by decide) (by decide) h2_pc) with
    ⟨s3, h3_pc, h3_x7, h3_reg, h3_mem, h3_ex⟩
  have h3_x7' : s3.getReg .x7 = BitVec.ofNat 64 (bfCodeLen (j + 1)) := by
    rw [h3_x7, h2_mem _ (ne_rs_pair 0x360 0x340 (by decide) (by decide) (by decide))]
    simp only [MachineState.getMem, h1_mem]; exact hhc
  -- 527: SLLI x6, x7, 5
  rcases step_slli5 (idx := 527) (rd := .x6) (rs := .x7) (by decide) s3 h3_pc
    (fetch_of_chunk hasSlice_chunkRound2 72 _ s3 (by decide) (by decide) h3_pc) with
    ⟨s4, h4_pc, h4_x6, h4_reg, h4_mem, h4_ex⟩
  have h4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h4_reg .x3 (by decide), h3_reg .x3 (by decide), h2_x3]
  -- 528: LD x14, x3, 0x350
  rcases step_ld_x3 (idx := 528) (off := 0x350) (rd := .x14) (by decide) (by decide) (by decide) s4 h4_pc h4_x3
    (fetch_of_chunk hasSlice_chunkRound2 73 _ s4 (by decide) (by decide) h4_pc) with
    ⟨s5, h5_pc, h5_x14, h5_reg, h5_mem, h5_ex⟩
  have h5_x14' : s5.getReg .x14 = BitVec.ofNat 64 (bfMtAddr (j + 1)) := by
    rw [h5_x14]
    have h42 : s4.getMem (BitVec.ofNat 64 (scratchState + 0x350)) = s2.getMem (BitVec.ofNat 64 (scratchState + 0x350)) := by
      simp only [MachineState.getMem, h4_mem, h3_mem]
    rw [h42, h2_mem _ (ne_rs_pair 0x350 0x340 (by decide) (by decide) (by decide))]
    simp only [MachineState.getMem, h1_mem]; exact hmt
  -- 529: ADD x6, x14, x6
  rcases step_add (idx := 529) (rd := .x6) (r1 := .x14) (r2 := .x6) (by decide) s5 h5_pc
    (fetch_of_chunk hasSlice_chunkRound2 74 _ s5 (by decide) (by decide) h5_pc) with
    ⟨s6, h6_pc, h6_x6, h6_reg, h6_mem, h6_ex⟩
  have h6_x6' : s6.getReg .x6 = BitVec.ofNat 64 (bfCodeAddr (j + 2)) := by
    rw [h6_x6, h5_x14', h5_reg .x6 (by decide), h4_x6, h3_x7',
        show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k _ 5 (by omega), add_ofNat_eq, h_cn]
  have h6_x3 : s6.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h6_reg .x3 (by decide), h5_reg .x3 (by decide), h4_x3]
  -- 530: SD x3, x6, 0x348
  rcases step_sd_x3 (idx := 530) (off := 0x348) (rs := .x6) (by decide) (by decide) s6 h6_pc h6_x3
    (fetch_of_chunk hasSlice_chunkRound2 75 _ s6 (by decide) (by decide) h6_pc) with
    ⟨s7, h7_pc, h7_cn, h7_reg, h7_mem, h7_ex⟩
  -- 531: SRLI x7, x7, 1
  rcases step_srli1 (idx := 531) (rd := .x7) (rs := .x7) (by decide) s7 h7_pc
    (fetch_of_chunk hasSlice_chunkRound2 76 _ s7 (by decide) (by decide) h7_pc) with
    ⟨s8, h8_pc, h8_x7, h8_reg, h8_mem, h8_ex⟩
  have h8_x7' : s8.getReg .x7 = BitVec.ofNat 64 (bfCodeLen (j + 2)) := by
    rw [h8_x7, h7_reg .x7, h6_reg .x7 (by decide), h5_reg .x7 (by decide), h4_reg .x7 (by decide),
        h3_x7', shr1_ofNat _ (by omega), h_hc]
  have h8_x3 : s8.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h8_reg .x3 (by decide), h7_reg .x3, h6_x3]
  -- 532: SD x3, x7, 0x360
  rcases step_sd_x3 (idx := 532) (off := 0x360) (rs := .x7) (by decide) (by decide) s8 h8_pc h8_x3
    (fetch_of_chunk hasSlice_chunkRound2 77 _ s8 (by decide) (by decide) h8_pc) with
    ⟨s9, h9_pc, h9_hc, h9_reg, h9_mem, h9_ex⟩
  -- 533: SLLI x14, x7, 5
  rcases step_slli5 (idx := 533) (rd := .x14) (rs := .x7) (by decide) s9 h9_pc
    (fetch_of_chunk hasSlice_chunkRound2 78 _ s9 (by decide) (by decide) h9_pc) with
    ⟨s10, h10_pc, h10_x14, h10_reg, h10_mem, h10_ex⟩
  -- 534: ADD x6, x6, x14
  rcases step_add (idx := 534) (rd := .x6) (r1 := .x6) (r2 := .x14) (by decide) s10 h10_pc
    (fetch_of_chunk hasSlice_chunkRound2 79 _ s10 (by decide) (by decide) h10_pc) with
    ⟨s11, h11_pc, h11_x6, h11_reg, h11_mem, h11_ex⟩
  have h11_x6' : s11.getReg .x6 = BitVec.ofNat 64 (bfMtAddr (j + 2)) := by
    rw [h11_x6, h10_reg .x6 (by decide), h9_reg .x6, h8_reg .x6 (by decide), h7_reg .x6, h6_x6',
        h10_x14, h9_reg .x7, h8_x7', show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl,
        bv_shl_k _ 5 (by omega), add_ofNat_eq, h_mt]
  have h11_x3 : s11.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h11_reg .x3 (by decide), h10_reg .x3 (by decide), h9_reg .x3, h8_x3]
  -- 535: SD x3, x6, 0x350
  rcases step_sd_x3 (idx := 535) (off := 0x350) (rs := .x6) (by decide) (by decide) s11 h11_pc h11_x3
    (fetch_of_chunk hasSlice_chunkRound2 80 _ s11 (by decide) (by decide) h11_pc) with
    ⟨s12, h12_pc, h12_mt, h12_reg, h12_mem, h12_ex⟩
  have h12_x3 : s12.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [h12_reg .x3, h11_x3]
  -- Helper: memory preservation from s to s12 for words outside {0x340, 0x348, 0x350, 0x360}
  have h12_mem_s : ∀ w,
      w ≠ BitVec.ofNat 64 (scratchState + 0x340) → w ≠ BitVec.ofNat 64 (scratchState + 0x348) →
      w ≠ BitVec.ofNat 64 (scratchState + 0x350) → w ≠ BitVec.ofNat 64 (scratchState + 0x360) →
      s12.getMem w = s.getMem w := by
    intro w h40 h48 h50 h60
    rw [h12_mem w h50]
    have h11_9 : s11.getMem w = s9.getMem w := by simp only [MachineState.getMem, h11_mem, h10_mem]
    rw [h11_9, h9_mem w h60]
    have h8_7 : s8.getMem w = s7.getMem w := by simp only [MachineState.getMem, h8_mem]
    rw [h8_7, h7_mem w h48]
    have h6_2 : s6.getMem w = s2.getMem w := by simp only [MachineState.getMem, h6_mem, h5_mem, h4_mem, h3_mem]
    rw [h6_2, h2_mem w h40]; simp only [MachineState.getMem, h1_mem]
  -- 536: LD x6, x3, 0x358
  rcases step_ld_x3 (idx := 536) (off := 0x358) (rd := .x6) (by decide) (by decide) (by decide) s12 h12_pc h12_x3
    (fetch_of_chunk hasSlice_chunkRound2 81 _ s12 (by decide) (by decide) h12_pc) with
    ⟨s13, h13_pc, h13_x6, h13_reg, h13_mem, h13_ex⟩
  -- 537: SRLI x6, x6, 1
  rcases step_srli1 (idx := 537) (rd := .x6) (rs := .x6) (by decide) s13 h13_pc
    (fetch_of_chunk hasSlice_chunkRound2 82 _ s13 (by decide) (by decide) h13_pc) with
    ⟨s14, h14_pc, h14_x6, h14_reg, h14_mem, h14_ex⟩
  have h14_x3 : s14.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h14_reg .x3 (by decide), h13_reg .x3 (by decide), h12_x3]
  -- 538: SD x3, x6, 0x358
  rcases step_sd_x3 (idx := 538) (off := 0x358) (rs := .x6) (by decide) (by decide) s14 h14_pc h14_x3
    (fetch_of_chunk hasSlice_chunkRound2 83 _ s14 (by decide) (by decide) h14_pc) with
    ⟨s15, h15_pc, h15_hm, h15_reg, h15_mem, h15_ex⟩
  have h15_x3 : s15.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [h15_reg .x3, h14_x3]
  -- 539: LD x6, x3, 0x320
  rcases step_ld_x3 (idx := 539) (off := 0x320) (rd := .x6) (by decide) (by decide) (by decide) s15 h15_pc h15_x3
    (fetch_of_chunk hasSlice_chunkRound2 84 _ s15 (by decide) (by decide) h15_pc) with
    ⟨s16, h16_pc, h16_x6, h16_reg, h16_mem, h16_ex⟩
  -- 540: ADDI x6, x6, 1
  rcases step_addi1 (idx := 540) (rd := .x6) (rs := .x6) (by decide) s16 h16_pc
    (fetch_of_chunk hasSlice_chunkRound2 85 _ s16 (by decide) (by decide) h16_pc) with
    ⟨s17, h17_pc, h17_x6, h17_reg, h17_mem, h17_ex⟩
  have h17_x3 : s17.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h17_reg .x3 (by decide), h16_reg .x3 (by decide), h15_x3]
  -- 541: SD x3, x6, 0x320
  rcases step_sd_x3 (idx := 541) (off := 0x320) (rs := .x6) (by decide) (by decide) s17 h17_pc h17_x3
    (fetch_of_chunk hasSlice_chunkRound2 86 _ s17 (by decide) (by decide) h17_pc) with
    ⟨s18, h18_pc, h18_rnd, h18_reg, h18_mem, h18_ex⟩
  -- 542: JAL x0 -> 255
  rcases step_jal_x0 (imm := 0x1ffb84#21) s18
    (fetch_of_chunk hasSlice_chunkRound2 87 _ s18 (by decide) (by decide) h18_pc) with
    ⟨s19, h19_pc, h19_reg, h19_mem, h19_ex⟩
  have h19_mem_12 : ∀ w, w ≠ BitVec.ofNat 64 (scratchState + 0x320) →
      w ≠ BitVec.ofNat 64 (scratchState + 0x358) → s19.getMem w = s12.getMem w := by
    intro w h20 h58
    have h19_18 : s19.getMem w = s18.getMem w := by simp only [MachineState.getMem, h19_mem]
    rw [h19_18, h18_mem w h20]
    have h17_15 : s17.getMem w = s15.getMem w := by simp only [MachineState.getMem, h17_mem, h16_mem]
    rw [h17_15, h15_mem w h58]; simp only [MachineState.getMem, h14_mem, h13_mem]
  refine ⟨s19, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h19_pc, h18_pc, se21_jal_loop, pc_loopBack]
  · simp only [MachineState.getMem, h19_mem]
    change s18.getMem (BitVec.ofNat 64 (scratchState + 0x320)) = _
    rw [h18_rnd, h17_x6, h16_x6, h15_mem _ (ne_rs_pair 0x320 0x358 (by decide) (by decide) (by decide))]
    have h14_12 : s14.getMem (BitVec.ofNat 64 (scratchState + 0x320)) = s12.getMem (BitVec.ofNat 64 (scratchState + 0x320)) := by
      simp only [MachineState.getMem, h14_mem, h13_mem]
    rw [h14_12, h12_mem_s _ (ne_rs_pair 0x320 0x340 (by decide) (by decide) (by decide))
      (ne_rs_pair 0x320 0x348 (by decide) (by decide) (by decide))
      (ne_rs_pair 0x320 0x350 (by decide) (by decide) (by decide))
      (ne_rs_pair 0x320 0x360 (by decide) (by decide) (by decide))]
    change s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) + BitVec.ofNat 64 1 = _
    rw [hround, add_ofNat_eq]
  · rw [show offSavedCodeCur = 0x340 from rfl,
        h19_mem_12 _ (ne_rs_pair 0x340 0x320 (by decide) (by decide) (by decide)) (ne_rs_pair 0x340 0x358 (by decide) (by decide) (by decide)),
        h12_mem _ (ne_rs_pair 0x340 0x350 (by decide) (by decide) (by decide))]
    have h11_9 : s11.getMem (BitVec.ofNat 64 (scratchState + 0x340)) = s9.getMem (BitVec.ofNat 64 (scratchState + 0x340)) := by
      simp only [MachineState.getMem, h11_mem, h10_mem]
    rw [h11_9, h9_mem _ (ne_rs_pair 0x340 0x360 (by decide) (by decide) (by decide))]
    have h8_7 : s8.getMem (BitVec.ofNat 64 (scratchState + 0x340)) = s7.getMem (BitVec.ofNat 64 (scratchState + 0x340)) := by
      simp only [MachineState.getMem, h8_mem]
    rw [h8_7, h7_mem _ (ne_rs_pair 0x340 0x348 (by decide) (by decide) (by decide))]
    have h6_2 : s6.getMem (BitVec.ofNat 64 (scratchState + 0x340)) = s2.getMem (BitVec.ofNat 64 (scratchState + 0x340)) := by
      simp only [MachineState.getMem, h6_mem, h5_mem, h4_mem, h3_mem]
    rw [h6_2, h2_cc, h1_x6]; exact hnext
  · rw [show offSavedCodeNext = 0x348 from rfl,
        h19_mem_12 _ (ne_rs_pair 0x348 0x320 (by decide) (by decide) (by decide)) (ne_rs_pair 0x348 0x358 (by decide) (by decide) (by decide)),
        h12_mem _ (ne_rs_pair 0x348 0x350 (by decide) (by decide) (by decide))]
    have h11_9 : s11.getMem (BitVec.ofNat 64 (scratchState + 0x348)) = s9.getMem (BitVec.ofNat 64 (scratchState + 0x348)) := by
      simp only [MachineState.getMem, h11_mem, h10_mem]
    rw [h11_9, h9_mem _ (ne_rs_pair 0x348 0x360 (by decide) (by decide) (by decide))]
    have h8_7 : s8.getMem (BitVec.ofNat 64 (scratchState + 0x348)) = s7.getMem (BitVec.ofNat 64 (scratchState + 0x348)) := by
      simp only [MachineState.getMem, h8_mem]
    rw [h8_7, h7_cn, h6_x6']
  · rw [show offSavedMTNext = 0x350 from rfl,
        h19_mem_12 _ (ne_rs_pair 0x350 0x320 (by decide) (by decide) (by decide)) (ne_rs_pair 0x350 0x358 (by decide) (by decide) (by decide)),
        h12_mt, h11_x6']
  · rw [show offSavedHalfMsg = 0x358 from rfl]
    have h19_18 : s19.getMem (BitVec.ofNat 64 (scratchState + 0x358)) = s18.getMem (BitVec.ofNat 64 (scratchState + 0x358)) := by
      simp only [MachineState.getMem, h19_mem]
    rw [h19_18, h18_mem _ (ne_rs_pair 0x358 0x320 (by decide) (by decide) (by decide))]
    have h17_15 : s17.getMem (BitVec.ofNat 64 (scratchState + 0x358)) = s15.getMem (BitVec.ofNat 64 (scratchState + 0x358)) := by
      simp only [MachineState.getMem, h17_mem, h16_mem]
    rw [h17_15, h15_hm, h14_x6, h13_x6,
        h12_mem_s _ (ne_rs_pair 0x358 0x340 (by decide) (by decide) (by decide))
          (ne_rs_pair 0x358 0x348 (by decide) (by decide) (by decide))
          (ne_rs_pair 0x358 0x350 (by decide) (by decide) (by decide))
          (ne_rs_pair 0x358 0x360 (by decide) (by decide) (by decide))]
    change (s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) >>> (0x01#6 : BitVec 6).toNat) = _
    rw [hhm, shr1_ofNat _ (by omega), h_hm]
  · rw [show offSavedHalfCode = 0x360 from rfl,
        h19_mem_12 _ (ne_rs_pair 0x360 0x320 (by decide) (by decide) (by decide)) (ne_rs_pair 0x360 0x358 (by decide) (by decide) (by decide)),
        h12_mem _ (ne_rs_pair 0x360 0x350 (by decide) (by decide) (by decide))]
    have h11_9 : s11.getMem (BitVec.ofNat 64 (scratchState + 0x360)) = s9.getMem (BitVec.ofNat 64 (scratchState + 0x360)) := by
      simp only [MachineState.getMem, h11_mem, h10_mem]
    rw [h11_9, h9_hc, h8_x7']
  · intro r h6 h7 h14
    rw [h19_reg r, h18_reg r, h17_reg r h6, h16_reg r h6, h15_reg r, h14_reg r h6, h13_reg r h6,
        h12_reg r, h11_reg r h6, h10_reg r h14, h9_reg r, h8_reg r h7, h7_reg r, h6_reg r h6,
        h5_reg r h14, h4_reg r h6, h3_reg r h7, h2_reg r, h1_reg r h6]
  · intro w hw
    rw [h19_mem_12 w (ne_rs_word 0x320 (by decide) (by decide) w hw) (ne_rs_word 0x358 (by decide) (by decide) w hw),
        h12_mem_s w (ne_rs_word 0x340 (by decide) (by decide) w hw) (ne_rs_word 0x348 (by decide) (by decide) w hw)
          (ne_rs_word 0x350 (by decide) (by decide) w hw) (ne_rs_word 0x360 (by decide) (by decide) w hw)]
  · rw [show (19 : Nat) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))))))))) from rfl,
        execute_compose_pure h1_ex, execute_compose_pure h2_ex, execute_compose_pure h3_ex,
        execute_compose_pure h4_ex, execute_compose_pure h5_ex, execute_compose_pure h6_ex,
        execute_compose_pure h7_ex, execute_compose_pure h8_ex, execute_compose_pure h9_ex,
        execute_compose_pure h10_ex, execute_compose_pure h11_ex, execute_compose_pure h12_ex,
        execute_compose_pure h13_ex, execute_compose_pure h14_ex, execute_compose_pure h15_ex,
        execute_compose_pure h16_ex, execute_compose_pure h17_ex, execute_compose_pure h18_ex, h19_ex]
    simp only [pure_bind, Execution.charge, Nat.add_zero]

/-- Phase 3b (`idx 478 → 255` for `j < 3`): builds `MT_{j+1}` via `cosetTreeSub`,
emits `rt_{j+1}`, absorbs `rt_{j+1}` into `tr`, advances round pointers, and jumps to `255`. -/
theorem execute_om1_tree_adv {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (j pPtr : Nat) (hj : j < 3)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 2048 ≤ pPtr) (hpHi : pPtr + 32 ≤ MEMORY_BYTES)
    (tr : Digest) (c1 : Fin (bfCodeLen (j + 1)) → GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 478))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j)
    (hnext : s.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 (bfCodeAddr (j + 1)))
    (hmt : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMTNext)) = BitVec.ofNat 64 (bfMtAddr (j + 1)))
    (hhm : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 1)))
    (hhc : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 (bfCodeLen (j + 1)))
    (htr : readDigest s (scratchState + offTR) = tr)
    (hc1 : ∀ i (hi : i < bfCodeLen (j + 1)), readDigest s (bfCodeAddr (j + 1) + 32 * i) = (c1 ⟨i, hi⟩).bits) :
    let rt1 := cosetTreeRoot compress (j + 1) (by omega) c1
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 255) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) ∧
      (∀ u, 1 ≤ u → u < 2 * bfCodeLen (j + 2) →
        readDigest s' (bfMtAddr (j + 1) + 32 * u) = cosetNode compress (j + 1) (by omega) c1 u) ∧
      readDigest s' pPtr = rt1 ∧
      readDigest s' (scratchState + offTR) = combine compress tr rt1 ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 (j + 1) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeCur)) = BitVec.ofNat 64 (bfCodeAddr (j + 1)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 (bfCodeAddr (j + 2)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedMTNext)) = BitVec.ofNat 64 (bfMtAddr (j + 2)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (bfMsgLen (j + 2)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 (bfCodeLen (j + 2)) ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
        r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x20 → r ≠ .x22 → r ≠ .x23 →
        r ≠ .x25 → r ≠ .x29 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < bfMtAddr (j + 1) + 32 ∨ bfMtAddr (j + 1) + 64 * bfCodeLen (j + 2) ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        (w.toNat < pPtr ∨ pPtr + 32 ≤ w.toNat) →
        ¬ IsRoundStateWord w →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) (om1TreeAdvSteps j) s false) =
        pure ⟨.unfinished, s', om1TreeAdvCycles j, om1TreeAdvCalls j⟩ := by
  intro rt1
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hmtHi : bfMtAddr (j + 1) + 64 * bfCodeLen (j + 2) ≤ scratchState := by
    unfold bfMtAddr bfCodeLen scratchState; interval_cases j <;> decide
  have hmtRootHi : bfMtAddr (j + 1) + 64 ≤ scratchState := by
    unfold bfMtAddr scratchState; interval_cases j <;> decide
  have hmtA : bfMtAddr (j + 1) % 8 = 0 := by unfold bfMtAddr; interval_cases j <;> decide
  have hcA : bfCodeAddr (j + 1) % 8 = 0 := by unfold bfCodeAddr; interval_cases j <;> decide
  have hd1 : scratchCompress + 64 ≤ bfCodeAddr (j + 1) := by unfold scratchCompress bfCodeAddr; interval_cases j <;> decide
  have hd2 : bfCodeAddr (j + 1) + 64 * bfCodeLen (j + 2) ≤ bfMtAddr (j + 1) := by
    unfold bfCodeAddr bfCodeLen bfMtAddr; interval_cases j <;> decide
  have hmtLo : scratchCompress + 64 ≤ bfMtAddr (j + 1) + 32 := by unfold scratchCompress bfMtAddr; interval_cases j <;> decide
  have hhcLe : bfCodeLen (j + 1) ≤ 32 := by unfold bfCodeLen; interval_cases j <;> decide
  have hhcDiv : bfCodeLen (j + 1) / 2 = bfCodeLen (j + 2) := by unfold bfCodeLen; interval_cases j <;> decide
  have hcl2 : bfCodeLen (j + 1 + 1) = bfCodeLen (j + 2) := rfl
  -- 1. [478..481]: args for cosetTreeSub
  have hslArgs : HasSlice (submission.image .opening) 478 ctArgsInstrs :=
    slice_of_chunk hasSlice_chunkRound2 23 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) 478 ctArgsInstrs s false hslArgs hpc
    (by intro ins h; simp only [ctArgsInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [ctArgsInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, ctArgsInstrs, memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt 0x348 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x348 (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, ctArgsInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x350 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x350 (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, ctArgsInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x360 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x360 (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = ctArgsInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show ctArgsInstrs.length = 4 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 482) := by
    simp only [hs1_def, ctArgsInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by simp only [hs1_def, ctArgsInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → s1.getReg r = s.getReg r := by
    intro r h14 h15 h16
    simp only [hs1_def, ctArgsInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h14, h15, h16, not_false_eq_true]
  have hs1_x14 : s1.getReg .x14 = BitVec.ofNat 64 (bfCodeAddr (j + 1)) := by
    simp only [hs1_def, ctArgsInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
      signExtend12_ofNat_lt 0x348 (by omega), add_ofNat_eq]; exact hnext
  have hs1_x15 : s1.getReg .x15 = BitVec.ofNat 64 (bfMtAddr (j + 1)) := by
    simp only [hs1_def, ctArgsInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
      signExtend12_ofNat_lt 0x350 (by omega), add_ofNat_eq]; exact hmt
  have hs1_x16 : s1.getReg .x16 = BitVec.ofNat 64 (bfCodeLen (j + 2)) := by
    simp only [hs1_def, ctArgsInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
      signExtend12_ofNat_lt 0x360 (by omega), add_ofNat_eq]
    rw [show scratchState + 0x360 = scratchState + offSavedHalfCode from rfl, hhc, shr1_ofNat _ (by omega), hhcDiv]
  -- 2. [482]: JAL x1 -> 861 + 44 (cosetTreeSub), ret = 483
  have hf_jal : fetch (submission.image .opening) s1 = some (.base (.JAL .x1 0x00069c#21)) :=
    fetch_of_chunk hasSlice_chunkRound2 27 _ s1 (by decide) (by decide) hs1_pc
  have h2 := execute_step_base (submission.image .opening) s1 false (.JAL .x1 0x00069c#21) hf_jal rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.JAL .x1 0x00069c#21) := ⟨_, rfl⟩
  rw [← hs2_def] at h2
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (861 + 44)) := by
    rw [hs2_def]; simp only [execInstrBr, setPC_pc', hs1_pc, se21_jal_ct, add_ofNat_eq]
  have hs2_x1 : s2.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 483) := by
    rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true, hs1_pc, pc_add_four]
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; simp only [execInstrBr, setPC_mem', setReg_mem', hs1_mem]
  have hs2_reg : ∀ r : Reg, r ≠ .x1 → s2.getReg r = s1.getReg r := by
    intro r hr; rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  -- 3. cosetTreeSub
  rcases sim_execute_cosetTreeSub impl compress hcomp (submission.image .opening) 861
    (bfCodeAddr (j + 1)) (bfMtAddr (j + 1)) (j + 1) 483 (by omega) c1 s2 opening_hasVcrLibFull.toBasic
    hs2_pc hs2_x1 (by omega)
    (by rw [hs2_reg .x14 (by decide), hs1_x14])
    (by rw [hs2_reg .x15 (by decide), hs1_x15])
    (by rw [hs2_reg .x16 (by decide), hs1_x16])
    (by rw [hs2_reg .x21 (by decide), hs1_reg .x21 (by decide) (by decide) (by decide), hx21])
    hcA hmtA hd1 hd2 (by unfold scratchState at hmtHi; omega)
    (fun i hi => by rw [readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]; exact hc1 i hi) with
    ⟨s3, hs3_pc, hs3_mt, hs3_reg, hs3_mem, hs3_ex⟩
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs3_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
      hs2_reg .x3 (by decide), hs1_reg .x3 (by decide) (by decide) (by decide), hx3]
  have hs3_x21 : s3.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs3_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
      hs2_reg .x21 (by decide), hs1_reg .x21 (by decide) (by decide) (by decide), hx21]
  have hs3_x25 : s3.getReg .x25 = BitVec.ofNat 64 pPtr := by
    rw [hs3_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
      hs2_reg .x25 (by decide), hs1_reg .x25 (by decide) (by decide) (by decide), hx25]
  have hs3_state : ∀ off, off < 2048 →
      s3.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getMem (BitVec.ofNat 64 (scratchState + off)) := by
    intro off hoff
    rw [hs3_mem _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState; omega)]; right; unfold scratchCompress scratchState; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState; omega)]; right; omega)]
    simp only [MachineState.getMem, hs2_mem]
  -- 4. [483..484]: x22 := bfMtAddr (j + 1) + 32
  have hslRtPtr : HasSlice (submission.image .opening) 483 rtPtrInstrs :=
    slice_of_chunk hasSlice_chunkRound2 28 (by decide) (by decide)
  have h4 := execute_linear_block (submission.image .opening) 483 rtPtrInstrs s3 false hslRtPtr hs3_pc
    (by intro ins h; simp only [rtPtrInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl)
    (by intro k hk; simp only [rtPtrInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, rtPtrInstrs, memoryArgumentsValid, memAccess, hs3_x3, signExtend12_ofNat_lt 0x350 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x350 (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = rtPtrInstrs.foldl execInstrBr s3 := ⟨_, rfl⟩
  rw [show rtPtrInstrs.length = 2 from rfl, ← hs4_def] at h4
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 485) := by
    simp only [hs4_def, rtPtrInstrs, List.foldl, execInstrBr, setPC_pc', hs3_pc, pc_add_four]
  have hs4_mem : s4.mem = s3.mem := by simp only [hs4_def, rtPtrInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs4_reg : ∀ r : Reg, r ≠ .x22 → s4.getReg r = s3.getReg r := by
    intro r hr; simp only [hs4_def, rtPtrInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, hr, not_false_eq_true]
  have hs4_x22 : s4.getReg .x22 = BitVec.ofNat 64 (bfMtAddr (j + 1) + 32) := by
    simp only [hs4_def, rtPtrInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hs3_x3,
      signExtend12_ofNat_lt 0x350 (by omega), signExtend12_ofNat_lt 0x020 (by omega), add_ofNat_eq]
    rw [show scratchState + 0x350 = scratchState + offSavedMTNext from rfl,
        hs3_state offSavedMTNext (by unfold offSavedMTNext; omega), hmt, add_ofNat_eq]
  have hs4_rt : readDigest s4 (bfMtAddr (j + 1) + 32) = rt1 := by
    rw [readDigest_congr s4 s3 _ (fun _ _ => by simp only [MachineState.getMem, hs4_mem])]
    have h1lt : 1 < 2 * bfCodeLen (j + 2) := by unfold bfCodeLen; interval_cases j <;> decide
    have hmt1 := hs3_mt 1 (by omega) h1lt
    rw [Nat.mul_one] at hmt1; exact hmt1
  -- 5. [485..493]: emitDigest rt_{j+1}
  have hslCpRt : HasSlice (submission.image .opening) 485 (copyDigestInstrs .x22 .x25 0 0) :=
    slice_of_chunk hasSlice_chunkRound2 30 (by decide) (by decide)
  have hf_inc : fetch (submission.image .opening) (s4.setPC (BitVec.ofNat 64 (0x1000 + 4 * (485 + 8)))) =
      some (.base (.ADDI .x25 .x25 0x020#12)) :=
    fetch_of_chunk hasSlice_chunkRound2 38 _ _ (by decide) (by decide) (by simp only [setPC_pc'])
  rcases execute_emitDigest_post (submission.image .opening) 485 .x22 0 (bfMtAddr (j + 1) + 32) pPtr s4
    hslCpRt hf_inc hs4_pc hs4_x22 (by rw [hs4_reg .x25 (by decide), hs3_x25]) (by decide)
    (by omega) (by omega) (by omega) hpA (by unfold scratchState at hmtRootHi; omega) (by omega)
    (Or.inl (by omega)) with
    ⟨s5, hs5_pc, hs5_x25, hs5_rt, hs5_reg, hs5_mem, hs5_ex⟩
  simp only [Nat.add_zero] at hs5_rt
  rw [hs4_rt] at hs5_rt
  -- 6. [494..523]: fsAbsorb rt_{j+1}
  have hslFs : HasSlice (submission.image .opening) 494 (VcrMacrosExtra.fsAbsorbInstrs .x22 0) :=
    slice_of_chunk hasSlice_chunkRound2 39 (by decide) (by decide)
  have hs5_x3 : s5.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs5_reg .x3 (by decide) (by decide), hs4_reg .x3 (by decide), hs3_x3]
  have hs5_x21 : s5.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs5_reg .x21 (by decide) (by decide), hs4_reg .x21 (by decide), hs3_x21]
  have hs5_x22 : s5.getReg .x22 = BitVec.ofNat 64 (bfMtAddr (j + 1) + 32) := by
    rw [hs5_reg .x22 (by decide) (by decide), hs4_x22]
  have hs5_tr : readDigest s5 (scratchState + offTR) = tr := by
    rw [readDigest_congr s5 s _ (fun k hk => by
      rw [hs5_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)]; left; simp only [scratchState, offTR] at hpLo ⊢; omega)]
      have h43 : s4.getMem (BitVec.ofNat 64 (scratchState + offTR + 8 * k)) =
          s3.getMem (BitVec.ofNat 64 (scratchState + offTR + 8 * k)) := by simp only [MachineState.getMem, hs4_mem]
      rw [h43, show scratchState + offTR + 8 * k = scratchState + (offTR + 8 * k) by omega]
      exact hs3_state (offTR + 8 * k) (by unfold offTR; omega)), htr]
  have hs5_rt_src : readDigest s5 (bfMtAddr (j + 1) + 32) = rt1 := by
    rw [readDigest_congr s5 s4 _ (fun k hk => hs5_mem _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState at hmtRootHi; omega)]; left; omega)), hs4_rt]
  rcases execute_fsAbsorb_sim impl compress hcomp (submission.image .opening) 494 .x22 0
    (bfMtAddr (j + 1) + 32) tr rt1 s5 hslFs hs5_pc hs5_x3 hs5_x21 hs5_x22 (by decide)
    (by omega) (by omega) (by omega) (by unfold scratchState at hmtRootHi; omega)
    (Or.inr (by omega)) hs5_tr (by simpa only [Nat.add_zero] using hs5_rt_src) with
    ⟨s6, hs6_pc, hs6_tr, hs6_reg, hs6_mem, hs6_ex⟩
  -- 7. [524..542]: advance round pointers & jump to 255
  have hs6_x3 : s6.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs6_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs5_x3]
  have hs6_saved : ∀ off, off = offSavedRound ∨ off = offSavedCodeNext ∨ off = offSavedMTNext ∨
      off = offSavedHalfMsg ∨ off = offSavedHalfCode →
      s6.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getMem (BitVec.ofNat 64 (scratchState + off)) := by
    intro off hoff
    have hoffLt : off < 2048 := by
      rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [offSavedRound, offSavedCodeNext, offSavedMTNext, offSavedHalfMsg, offSavedHalfCode]; omega)
    have hoffGt : offTR + 32 ≤ off := by
      rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [offTR, offSavedRound, offSavedCodeNext, offSavedMTNext, offSavedHalfMsg, offSavedHalfCode]; omega)
    have hlt64 : scratchState + off < 2 ^ 64 := by unfold scratchState; omega
    have hgeC : scratchCompress + 64 ≤ scratchState + off := by unfold scratchCompress scratchState; omega
    have hgeTR : scratchState + offTR + 32 ≤ scratchState + off := by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left hoffGt scratchState
    have hltP : scratchState + off < pPtr := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoffLt scratchState) hpLo
    rw [hs6_mem _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact Or.inr hgeC)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact Or.inr hgeTR),
      hs5_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact Or.inl hltP)]
    have h43 : s4.getMem (BitVec.ofNat 64 (scratchState + off)) =
        s3.getMem (BitVec.ofNat 64 (scratchState + off)) := by simp only [MachineState.getMem, hs4_mem]
    rw [h43]; exact hs3_state off hoffLt
  rcases execute_om1_advance j hj s6 hs6_pc hs6_x3
    (by rw [hs6_saved offSavedRound (Or.inl rfl), hround])
    (by rw [hs6_saved offSavedCodeNext (Or.inr (Or.inl rfl)), hnext])
    (by rw [hs6_saved offSavedMTNext (Or.inr (Or.inr (Or.inl rfl))), hmt])
    (by rw [hs6_saved offSavedHalfMsg (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hhm])
    (by rw [hs6_saved offSavedHalfCode (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hhc]) with
    ⟨s7, hs7_pc, hs7_r, hs7_cc, hs7_cn, hs7_mn, hs7_hm, hs7_hc, hs7_reg, hs7_mem, hs7_ex⟩
  refine ⟨s7, hs7_pc, ?_, ?_, ?_, ?_, hs7_r, hs7_cc, hs7_cn, hs7_mn, hs7_hm, hs7_hc, ?_, ?_, ?_⟩
  · rw [hs7_reg .x25 (by decide) (by decide) (by decide),
        hs6_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs5_x25]
  · intro u hu1 hu2
    rw [readDigest_congr s7 s3 _ (fun k hk => by
      have huB : bfMtAddr (j + 1) + 32 * u + 8 * k < scratchState := by omega
      have hlt64 : bfMtAddr (j + 1) + 32 * u + 8 * k < 2 ^ 64 := by unfold scratchState at huB; omega
      have hgeC : scratchCompress + 64 ≤ bfMtAddr (j + 1) + 32 * u + 8 * k :=
        Nat.le_trans hmtLo (Nat.le_trans (Nat.add_le_add_left (by omega : 32 ≤ 32 * u) _) (Nat.le_add_right _ _))
      have hltTR : bfMtAddr (j + 1) + 32 * u + 8 * k < scratchState + offTR :=
        Nat.lt_of_lt_of_le huB (Nat.le_add_right _ _)
      have hltP : bfMtAddr (j + 1) + 32 * u + 8 * k < pPtr :=
        Nat.lt_of_lt_of_le huB (Nat.le_trans (Nat.le_add_right _ _) hpLo)
      rw [hs7_mem _ (by intro h; have := h.1; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at this; omega),
          hs6_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact Or.inr hgeC)
                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact Or.inl hltTR),
          hs5_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact Or.inl hltP)]
      simp only [MachineState.getMem, hs4_mem]), hs3_mt u hu1 hu2]
  · rw [readDigest_congr s7 s5 _ (fun k hk => by
      have hlt64 : pPtr + 8 * k < 2 ^ 64 := by omega
      rw [hs7_mem _ (by intro h; have := h.2; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at this; omega),
          hs6_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; right; simp only [scratchCompress, scratchState] at hpLo ⊢; omega)
                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; right; simp only [scratchState, offTR] at hpLo ⊢; omega)]), hs5_rt]
  · rw [readDigest_congr s7 s6 _ (fun k hk => hs7_mem _ (by
      intro h; have := h.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)] at this
      simp only [scratchState, offTR] at this; omega)), hs6_tr]
  · intro r h1' h5' h6' h7' h10' h11' h12' h13' h14' h15' h16' h20' h22' h23' h25' h29'
    rw [hs7_reg r h6' h7' h14', hs6_reg r h5' h6' h10' h11' h12' h13',
        hs5_reg r h6' h25', hs4_reg r h22',
        hs3_reg r h5' h6' h7' h10' h11' h12' h13' h20' h22' h23' h29',
        hs2_reg r h1', hs1_reg r h14' h15' h16']
  · intro w hC hMT hTR hP hRS
    rw [hs7_mem w hRS, hs6_mem w hC hTR, hs5_mem w hP]
    have h43 : s4.getMem w = s3.getMem w := by simp only [MachineState.getMem, hs4_mem]
    rw [h43, hs3_mem w hC hMT]
    simp only [MachineState.getMem, hs2_mem]
  · rw [show om1TreeAdvSteps j = 4 + (1 + (cosetTreeStepCount (bfCodeLen (j + 2)) + (2 + (9 + (30 + 19))))) by
          unfold om1TreeAdvSteps; omega,
        execute_compose_pure h1, simulateQ_bind, execute_compose_pure h2, simulateQ_bind,
        execute_add, simulateQ_bind, hs3_ex, pure_bind]
    simp only [resume, ↓reduceIte]
    rw [simulateQ_bind, execute_compose_pure h4, simulateQ_bind, execute_compose_pure hs5_ex,
        simulateQ_bind, execute_add, simulateQ_bind, hs6_ex, pure_bind]
    simp only [resume, ↓reduceIte]
    rw [simulateQ_bind, hs7_ex]
    simp only [pure_bind, simulateQ_pure, Execution.charge, instructionCycles, Nat.add_zero]
    congr 1; congr 1
    · unfold om1TreeAdvCycles; rw [hcl2]; omega
    · unfold om1TreeAdvCalls; rw [hcl2]; omega

/-- Final round tail `om1-round-last` (`idx 543 → 583`, `40` steps, `39 + COMPRESSION_CYCLES` cycles,
`1` compression oracle call): emits `zeta' = scratchY0[0]` and absorbs it into `tr` giving `trFinal`. -/
theorem execute_om1_round_last {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (pPtr : Nat)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 2048 ≤ pPtr) (hpHi : pPtr + 32 ≤ MEMORY_BYTES)
    (tr zeta' : Digest) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 543))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (htr : readDigest s (scratchState + offTR) = tr)
    (hzeta : readDigest s scratchY0 = zeta') :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 583) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) ∧
      readDigest s' pPtr = zeta' ∧
      readDigest s' (scratchState + offTR) = combine compress tr zeta' ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x22 → r ≠ .x25 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        (w.toNat < pPtr ∨ pPtr + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) 40 s false) =
        pure ⟨.unfinished, s', 39 + COMPRESSION_CYCLES, 1⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hf1 : fetch (submission.image .opening) s = some (.base (.ADDI .x22 .x0 0x200#12)) :=
    fetch_of_chunk hasSlice_chunkRound2 88 _ s (by decide) (by decide) hpc
  have h1 := execute_step_base (submission.image .opening) s false (.ADDI .x22 .x0 0x200#12) hf1 rfl rfl
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = execInstrBr s (.ADDI .x22 .x0 0x200#12) := ⟨_, rfl⟩
  rw [← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 544) := by
    rw [hs1_def]; simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x22 → s1.getReg r = s.getReg r := by
    intro r hr; rw [hs1_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have hs1_x22 : s1.getReg .x22 = BitVec.ofNat 64 scratchY0 := by
    rw [hs1_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0', ne_eq,
      reduceCtorEq, not_false_eq_true, signExtend12_ofNat_lt 0x200 (by omega), BitVec.zero_add]; rfl
  have hslCp : HasSlice (submission.image .opening) 544 (copyDigestInstrs .x22 .x25 0 0) :=
    slice_of_chunk hasSlice_chunkRound2 89 (by decide) (by decide)
  have hf_inc : fetch (submission.image .opening) (s1.setPC (BitVec.ofNat 64 (0x1000 + 4 * (544 + 8)))) =
      some (.base (.ADDI .x25 .x25 0x020#12)) :=
    fetch_of_chunk hasSlice_chunkRound2 97 _ _ (by decide) (by decide) (by simp only [setPC_pc'])
  rcases execute_emitDigest_post (submission.image .opening) 544 .x22 0 scratchY0 pPtr s1
    hslCp hf_inc hs1_pc hs1_x22 (by rw [hs1_reg .x25 (by decide), hx25]) (by decide)
    (by omega) (by omega) (by unfold scratchY0; omega) hpA (by unfold scratchY0; omega) (by omega)
    (Or.inl (by simp only [scratchY0, scratchState] at hpLo ⊢; omega)) with
    ⟨s2, hs2_pc, hs2_x25, hs2_zeta, hs2_reg, hs2_mem, hs2_ex⟩
  simp only [Nat.add_zero] at hs2_zeta
  have hs1_zeta : readDigest s1 scratchY0 = zeta' := by
    rw [readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem]), hzeta]
  rw [hs1_zeta] at hs2_zeta
  rcases execute_fsAbsorb_sim impl compress hcomp (submission.image .opening) 553 .x22 0 scratchY0 tr zeta' s2
    hasSlice_fsZeta hs2_pc
    (by rw [hs2_reg .x3 (by decide) (by decide), hs1_reg .x3 (by decide), hx3])
    (by rw [hs2_reg .x21 (by decide) (by decide), hs1_reg .x21 (by decide), hx21])
    (by rw [hs2_reg .x22 (by decide) (by decide), hs1_x22]) (by decide)
    (by omega) (by omega) (by unfold scratchY0; omega) (by unfold scratchY0; omega)
    (Or.inr (by unfold scratchCompress scratchY0; omega))
    (by rw [readDigest_congr s2 s _ (fun k hk => by
          rw [hs2_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)]; left; simp only [scratchState, offTR] at hpLo ⊢; omega)]
          simp only [MachineState.getMem, hs1_mem]), htr])
    (by simpa only [Nat.add_zero] using readDigest_congr s2 s1 _ (fun k hk =>
          hs2_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; left; simp only [scratchY0, scratchState] at hpLo ⊢; omega)) |>.trans hs1_zeta) with
    ⟨s3, hs3_pc, hs3_tr, hs3_reg, hs3_mem, hs3_ex⟩
  refine ⟨s3, hs3_pc, ?_, ?_, hs3_tr, ?_, ?_, ?_⟩
  · rw [hs3_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_x25]
  · rw [readDigest_congr s3 s2 _ (fun k hk => hs3_mem _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; simp only [scratchCompress, scratchState] at hpLo ⊢; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; right; simp only [scratchState, offTR] at hpLo ⊢; omega)), hs2_zeta]
  · intro r h5' h6' h10' h11' h12' h13' h22' h25'
    rw [hs3_reg r h5' h6' h10' h11' h12' h13', hs2_reg r h6' h25', hs1_reg r h22']
  · intro w hC hTR hP
    rw [hs3_mem w hC hTR, hs2_mem w hP]; simp only [MachineState.getMem, hs1_mem]
  · rw [show (40 : Nat) = 1 + (9 + 30) from rfl,
        execute_compose_pure h1, simulateQ_bind, execute_compose_pure hs2_ex, simulateQ_bind, hs3_ex]
    simp only [pure_bind, simulateQ_pure, Execution.charge, instructionCycles]
    congr 1

end CommitGolfCandidate.OpeningRoundTreeAdv
