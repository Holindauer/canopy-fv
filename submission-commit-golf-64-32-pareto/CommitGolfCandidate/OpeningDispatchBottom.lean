import CommitGolfCandidate.OpeningQueryLevels

/-!
# Opening Dispatch, Mode 0 Header, Bottom Records & Halt (`0..46`, `817..860`)

Verifies the shared entry, mode dispatch, Mode 0 16-cap header, shared bottom-forest
record emitter (`|Q| * (salt + 20 siblings)`), empty-query halt, and final proof-length
epilogue of `submission.image .opening`.
-/

namespace CommitGolfCandidate.OpeningDispatchBottom

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate
open CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.Rv64Slice
open CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.VcrMacrosExtra
open CommitGolfCandidate.ImageSlices
open CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.OpeningChunks
open CommitGolfCandidate.OpeningQueryLevels

/-! ## Step Counts & Address Arithmetic Helpers -/

def openPrologueSteps : Nat := 28
def openEmptyTotalSteps : Nat := 33
def openMode0HeaderSteps : Nat := 214
def openBottomPosSteps : Nat := 320
def openBottomHaltSteps (qLen : Nat) : Nat := openBottomPosSteps * qLen + 5

private theorem se13_openEmpty :
    BitVec.ofNat 64 (0x1000 + 4 * 28) + signExtend13 0x0cf4#13 =
      BitVec.ofNat 64 (0x1000 + 4 * 857) := by decide

private theorem se13_openMode1 :
    BitVec.ofNat 64 (0x1000 + 4 * 30) + signExtend13 0x0044#13 =
      BitVec.ofNat 64 (0x1000 + 4 * 47) := by decide

private theorem se13_m0HdrBack :
    BitVec.ofNat 64 (0x1000 + 4 * 45) + signExtend13 0x1fd0#13 =
      BitVec.ofNat 64 (0x1000 + 4 * 33) := by decide

private theorem se21_m0ToBottom :
    BitVec.ofNat 64 (0x1000 + 4 * 46) + signExtend21 0x000c0c#21 =
      BitVec.ofNat 64 (0x1000 + 4 * 817) := by decide

private theorem se13_botPathBack :
    BitVec.ofNat 64 (0x1000 + 4 * 848) + signExtend13 0x1fc8#13 =
      BitVec.ofNat 64 (0x1000 + 4 * 834) := by decide

private theorem se13_botPosBack :
    BitVec.ofNat 64 (0x1000 + 4 * 851) + signExtend13 0x1f78#13 =
      BitVec.ofNat 64 (0x1000 + 4 * 817) := by decide

private theorem proofBase_lt_64 : scratchState + offSavedProofBase < 2 ^ 64 := by decide
private theorem proofBase_lt_openProof : scratchState + offSavedProofBase < openProofAddr := by decide
private theorem openProof_lt_64 : openProofAddr < 2 ^ 64 := by decide
private theorem trap_caps_le_openProof : openTrapdoorAddr + 512 + 32 * 16 ≤ openProofAddr := by decide
private theorem openProof_512_le : openProofAddr + 512 ≤ MEMORY_BYTES := by decide
private theorem salt_hi_lt_openProof : openSaltAddr + 32 * LENGTH < openProofAddr := by decide
private theorem trap_lt_openProof : openTrapdoorAddr + 64 * LENGTH + 32 * LENGTH < openProofAddr := by decide
private theorem idx_lt_openProof : openIndicesAddr + 8 * LENGTH < openProofAddr := by decide
private theorem openProof_max_le : openProofAddr + submission.sizes.proof ≤ MEMORY_BYTES := by decide
private theorem scratch_hi_lt_openProof : scratchState + 0x480 ≤ openProofAddr := by decide

private theorem xor1_ge16 {n : Nat} (h : 16 ≤ n) : 16 ≤ n ^^^ 1 := by
  by_contra hlt; push_neg at hlt
  have h1 : (n ^^^ 1) ^^^ 1 < 16 := Nat.xor_lt_two_pow (n := 4) hlt (by decide)
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1; omega

private theorem step_jal_x0 {idx dstIdx : Nat} {imm : BitVec 21}
    (htgt : BitVec.ofNat 64 (0x1000 + 4 * idx) + signExtend21 imm = BitVec.ofNat 64 (0x1000 + 4 * dstIdx))
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hf : fetch (submission.image .opening) s = some (.base (.JAL .x0 imm))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * dstIdx) ∧
      (∀ r : Reg, s'.getReg r = s.getReg r) ∧
      s'.mem = s.mem ∧
      execute (submission.image .opening) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have h1 := execute_step_base (submission.image .opening) s false (.JAL .x0 imm) hf rfl rfl
  refine ⟨execInstrBr s (.JAL .x0 imm), ?_, ?_, ?_, h1⟩
  · simp only [execInstrBr, setPC_pc', hpc, htgt]
  · intro r; simp only [execInstrBr, getReg_setPC', MachineState.setReg, ↓reduceIte]
  · simp only [execInstrBr, setPC_mem', setReg_mem']

/-! ## 1. Entry Prologue (`idx 0 → 28`) -/

/-- Execute the opening prologue (`idx 0 → 28`, 28 steps, 0 oracle calls). -/
theorem execute_open_prologue (positions : Positions) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 0x1000)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 openTrapdoorAddr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 openIndicesAddr)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 openProofAddr)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 positions.card) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 28) ∧
      s'.getReg .x3 = BitVec.ofNat 64 scratchState ∧
      s'.getReg .x9 = BitVec.ofNat 64 openTrapdoorAddr ∧
      s'.getReg .x18 = BitVec.ofNat 64 openSaltAddr ∧
      s'.getReg .x19 = BitVec.ofNat 64 LENGTH ∧
      s'.getReg .x21 = BitVec.ofNat 64 scratchCompress ∧
      s'.getReg .x24 = BitVec.ofNat 64 openIndicesAddr ∧
      s'.getReg .x25 = BitVec.ofNat 64 openProofAddr ∧
      s'.getReg .x27 = BitVec.ofNat 64 positions.card ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase)) = BitVec.ofNat 64 openProofAddr ∧
      (∀ r : Reg, r ≠ .x3 → r ≠ .x6 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x21 →
        r ≠ .x24 → r ≠ .x25 → r ≠ .x27 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, w ≠ BitVec.ofNat 64 (scratchState + offSavedProofBase) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) openPrologueSteps s false =
        pure ⟨.unfinished, s', openPrologueSteps, 0⟩ := by
  have hpc0 : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 0) := hpc
  -- [0..8]: mv x9,x12; mv x24,x13; mv x25,x15; mv x27,x16; li x3, scratchState
  let blkA : List Instr :=
    [.ADDI .x9 .x12 0x000#12, .ADDI .x24 .x13 0x000#12, .ADDI .x25 .x15 0x000#12,
     .ADDI .x27 .x16 0x000#12, .ADDI .x3 .x0 0x000#12, .SLLI .x3 .x3 0x0b#6,
     .ADDI .x3 .x3 0x005#12, .SLLI .x3 .x3 0x0b#6, .ADDI .x3 .x3 0x000#12]
  have hA := execute_linear_block (submission.image .opening) 0 blkA s false
    (slice_of_chunk hasSlice_chunkDispatch 0 (by decide) (by decide)) hpc0
    (by intro i hi; simp only [blkA, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [blkA, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = blkA.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show blkA.length = 9 from rfl, ← hs1] at hA
  have h1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 9) := by
    simp only [hs1, blkA, List.foldl, execInstrBr, setPC_pc', hpc0, Rv64Slice.pc_add_four]
  have h1_mem : s1.mem = s.mem := by
    simp only [hs1, blkA, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have h1_reg : ∀ r, r ≠ .x3 → r ≠ .x9 → r ≠ .x24 → r ≠ .x25 → r ≠ .x27 → s1.getReg r = s.getReg r := by
    intro r h3 h9 h24 h25 h27
    simp only [hs1, blkA, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
      h3, h9, h24, h25, h27, not_false_eq_true]
  have h1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by
    simp only [hs1, blkA, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have h1_x9 : s1.getReg .x9 = BitVec.ofNat 64 openTrapdoorAddr := by
    simp only [hs1, blkA, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hx12, signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have h1_x24 : s1.getReg .x24 = BitVec.ofNat 64 openIndicesAddr := by
    simp only [hs1, blkA, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hx13, signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have h1_x25 : s1.getReg .x25 = BitVec.ofNat 64 openProofAddr := by
    simp only [hs1, blkA, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hx15, signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have h1_x27 : s1.getReg .x27 = BitVec.ofNat 64 positions.card := by
    simp only [hs1, blkA, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hx16, signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]
  -- [9]: SD x3, x15, offSavedProofBase (0x318)
  rcases step_sd_x3 (idx := 9) (off := offSavedProofBase) (rs := .x15) (by decide) (by decide) s1 h1_pc h1_x3
    (fetch_of_chunk hasSlice_chunkDispatch 9 _ s1 (by decide) (by decide) h1_pc) with
    ⟨s2, h2_pc, h2_pb_raw, h2_reg, h2_mem, h2_ex⟩
  have h2_pb : s2.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase)) = BitVec.ofNat 64 openProofAddr := by
    rw [h2_pb_raw, h1_reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide), hx15]
  -- [10..16]: li x19, LENGTH (2^24)
  let blkB : List Instr :=
    [.ADDI .x19 .x0 0x000#12, .SLLI .x19 .x19 0x0b#6, .ADDI .x19 .x19 0x004#12,
     .SLLI .x19 .x19 0x0b#6, .ADDI .x19 .x19 0x000#12, .SLLI .x19 .x19 0x0b#6, .ADDI .x19 .x19 0x000#12]
  have hB := execute_linear_block (submission.image .opening) 10 blkB s2 false
    (slice_of_chunk hasSlice_chunkDispatch 10 (by decide) (by decide)) h2_pc
    (by intro i hi; simp only [blkB, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [blkB, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = blkB.foldl execInstrBr s2 := ⟨_, rfl⟩
  rw [show blkB.length = 7 from rfl, ← hs3] at hB
  have h3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 17) := by
    simp only [hs3, blkB, List.foldl, execInstrBr, setPC_pc', h2_pc, Rv64Slice.pc_add_four]
  have h3_mem : s3.mem = s2.mem := by simp only [hs3, blkB, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have h3_reg : ∀ r, r ≠ .x19 → s3.getReg r = s2.getReg r := fun r hr => by
    simp only [hs3, blkB, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have h3_x19 : s3.getReg .x19 = BitVec.ofNat 64 LENGTH := by
    simp only [hs3, blkB, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true]; decide
  -- [17..24]: li x6, 64*LENGTH; ADD x18, x9, x6
  let blkC : List Instr :=
    [.ADDI .x6 .x0 0x000#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x100#12,
     .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x000#12, .SLLI .x6 .x6 0x0b#6,
     .ADDI .x6 .x6 0x000#12, .ADD .x18 .x9 .x6]
  have hC := execute_linear_block (submission.image .opening) 17 blkC s3 false
    (slice_of_chunk hasSlice_chunkDispatch 17 (by decide) (by decide)) h3_pc
    (by intro i hi; simp only [blkC, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [blkC, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = blkC.foldl execInstrBr s3 := ⟨_, rfl⟩
  rw [show blkC.length = 8 from rfl, ← hs4] at hC
  have h4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 25) := by
    simp only [hs4, blkC, List.foldl, execInstrBr, setPC_pc', h3_pc, Rv64Slice.pc_add_four]
  have h4_mem : s4.mem = s2.mem := by simp only [hs4, blkC, List.foldl, execInstrBr, setPC_mem', setReg_mem', h3_mem]
  have h4_reg : ∀ r, r ≠ .x6 → r ≠ .x18 → s4.getReg r = s3.getReg r := fun r h6 h18 => by
    simp only [hs4, blkC, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h6, h18, not_false_eq_true]
  have h4_x18 : s4.getReg .x18 = BitVec.ofNat 64 openSaltAddr := by
    simp only [hs4, blkC, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true, h3_reg .x9 (by decide), h2_reg, h1_x9]; decide
  -- [25..27]: li x21, scratchCompress
  let blkD : List Instr := [.ADDI .x21 .x0 0x000#12, .SLLI .x21 .x21 0x0b#6, .ADDI .x21 .x21 0x100#12]
  have hD := execute_linear_block (submission.image .opening) 25 blkD s4 false
    (slice_of_chunk hasSlice_chunkDispatch 25 (by decide) (by decide)) h4_pc
    (by intro i hi; simp only [blkD, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [blkD, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = blkD.foldl execInstrBr s4 := ⟨_, rfl⟩
  rw [show blkD.length = 3 from rfl, ← hs5] at hD
  have h5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 28) := by
    simp only [hs5, blkD, List.foldl, execInstrBr, setPC_pc', h4_pc, Rv64Slice.pc_add_four]
  have h5_mem : s5.mem = s2.mem := by simp only [hs5, blkD, List.foldl, execInstrBr, setPC_mem', setReg_mem', h4_mem]
  have h5_reg : ∀ r, r ≠ .x21 → s5.getReg r = s4.getReg r := fun r hr => by
    simp only [hs5, blkD, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have h5_x21 : s5.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    simp only [hs5, blkD, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true]; decide
  refine ⟨s5, h5_pc,
    by rw [h5_reg .x3 (by decide), h4_reg .x3 (by decide) (by decide), h3_reg .x3 (by decide), h2_reg, h1_x3],
    by rw [h5_reg .x9 (by decide), h4_reg .x9 (by decide) (by decide), h3_reg .x9 (by decide), h2_reg, h1_x9],
    by rw [h5_reg .x18 (by decide), h4_x18],
    by rw [h5_reg .x19 (by decide), h4_reg .x19 (by decide) (by decide), h3_x19],
    h5_x21,
    by rw [h5_reg .x24 (by decide), h4_reg .x24 (by decide) (by decide), h3_reg .x24 (by decide), h2_reg, h1_x24],
    by rw [h5_reg .x25 (by decide), h4_reg .x25 (by decide) (by decide), h3_reg .x25 (by decide), h2_reg, h1_x25],
    by rw [h5_reg .x27 (by decide), h4_reg .x27 (by decide) (by decide), h3_reg .x27 (by decide), h2_reg, h1_x27],
    by simp only [MachineState.getMem, h5_mem]; exact h2_pb, ?_, ?_, ?_⟩
  · intro r h3 h6 h9 h18 h19 h21 h24 h25 h27
    rw [h5_reg r h21, h4_reg r h6 h18, h3_reg r h19, h2_reg, h1_reg r h3 h9 h24 h25 h27]
  · intro w hw
    simp only [MachineState.getMem, h5_mem]
    rw [show s2.mem w = s2.getMem w from rfl, h2_mem w hw]
    simp only [MachineState.getMem, h1_mem]
  · rw [show openPrologueSteps = 9 + (1 + (7 + (8 + 3))) from rfl,
        execute_compose_pure hA, execute_compose_pure h2_ex, execute_compose_pure hB,
        execute_compose_pure hC, hD]
    simp only [pure_bind, Execution.charge]

/-! ## 2. Empty Branch (`idx 28 → halt`, `5` steps + `fuel`) -/

/-- When `positions.card = 0`, branch from `idx 28` to `857`, set `x11 = 0`, and halt with `Exit.success`. -/
theorem execute_open_empty (s : MachineState) (fuel : Nat)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 28))
    (hx27 : s.getReg .x27 = 0) :
    ∃ s',
      s'.mem = s.mem ∧
      s'.getReg .x11 = 0 ∧
      execute (submission.image .opening) (5 + fuel) s false = pure ⟨.success, s', 5, 0⟩ := by
  have hf28 : fetch (submission.image .opening) s = some (.base (.BEQ .x27 .x0 0x0cf4#13)) :=
    fetch_of_chunk hasSlice_chunkDispatch 28 _ s (by decide) (by decide) hpc
  have h1 := execute_step_base (submission.image .opening) s false (.BEQ .x27 .x0 0x0cf4#13) hf28 rfl rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = execInstrBr s (.BEQ .x27 .x0 0x0cf4#13) := ⟨_, rfl⟩; rw [← hs1] at h1
  have h1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 857) := by
    rw [hs1]; simp only [execInstrBr, hx27, getReg_x0', show (0 == (0#64 : Word)) = true from rfl, ↓reduceIte, setPC_pc', hpc, se13_openEmpty]
  have h1_mem : s1.mem = s.mem := by rw [hs1, execInstrBr_br_mem s _ (Or.inr ⟨.x27, .x0, 0x0cf4#13, rfl⟩)]
  have hf857 : fetch (submission.image .opening) s1 = some (.base (.ADDI .x11 .x0 0x000#12)) :=
    fetch_of_chunk hasSlice_chunkBottom 40 _ s1 (by decide) (by decide) h1_pc
  have h2 := execute_step_base (submission.image .opening) s1 false (.ADDI .x11 .x0 0x000#12) hf857 rfl rfl
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = execInstrBr s1 (.ADDI .x11 .x0 0x000#12) := ⟨_, rfl⟩; rw [← hs2] at h2
  have h2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 858) := by
    rw [hs2]; simp only [execInstrBr, setPC_pc', h1_pc, Rv64Slice.pc_add_four]
  have h2_mem : s2.mem = s.mem := by rw [hs2]; simp only [execInstrBr, setPC_mem', setReg_mem', h1_mem]
  have h2_x11 : s2.getReg .x11 = 0 := by
    rw [hs2]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true]; decide
  rcases execute_halt (submission.image .opening) 858 true s2 fuel false
    (slice_of_chunk hasSlice_chunkBottom 41 (by decide) (by decide)) h2_pc with ⟨s3, h3_mem, h3_reg, h3_ex⟩
  refine ⟨s3, by rw [h3_mem, h2_mem], by rw [h3_reg .x11 (by decide) (by decide), h2_x11], ?_⟩
  rw [show 5 + fuel = 1 + (1 + (3 + fuel)) by omega,
      execute_compose_pure h1, execute_compose_pure h2, h3_ex]
  simp only [pure_bind, Execution.charge, instructionCycles, ↓reduceIte]

/-! ## 3. Mode Dispatch (`idx 28 → 47` for Mode 1, `idx 28 → 817` for Mode 0) -/

private theorem exec_dispatch_test (qLen : Nat) (hqPos : 0 < qLen) (hqLt : qLen < 2 ^ 64)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 28))
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 qLen) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if canopyModeThreshold ≤ qLen then 47 else 31)) ∧
      s'.mem = s.mem ∧
      (∀ r : Reg, r ≠ .x6 → s'.getReg r = s.getReg r) ∧
      execute (submission.image .opening) 3 s false = pure ⟨.unfinished, s', 3, 0⟩ := by
  have hf28 : fetch (submission.image .opening) s = some (.base (.BEQ .x27 .x0 0x0cf4#13)) :=
    fetch_of_chunk hasSlice_chunkDispatch 28 _ s (by decide) (by decide) hpc
  have h1 := execute_step_base (submission.image .opening) s false (.BEQ .x27 .x0 0x0cf4#13) hf28 rfl rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = execInstrBr s (.BEQ .x27 .x0 0x0cf4#13) := ⟨_, rfl⟩; rw [← hs1] at h1
  have hne0 : (BitVec.ofNat 64 qLen == (0#64 : Word)) = false := by
    rw [beq_eq_false_iff_ne]; exact ofNat_ne_of_ne hqLt (by decide) (by omega)
  have h1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 29) := by
    rw [hs1]; simp only [execInstrBr, hx27, getReg_x0', hne0, Bool.false_eq_true, ↓reduceIte, setPC_pc', hpc, Rv64Slice.pc_add_four]
  have h1_mem : s1.mem = s.mem := by rw [hs1, execInstrBr_br_mem s _ (Or.inr ⟨.x27, .x0, 0x0cf4#13, rfl⟩)]
  have h1_reg : ∀ r, s1.getReg r = s.getReg r := fun r => by rw [hs1, execInstrBr_br_getReg s _ r (Or.inr ⟨.x27, .x0, 0x0cf4#13, rfl⟩)]
  have hf29 : fetch (submission.image .opening) s1 = some (.base (.ADDI .x6 .x0 0x080#12)) :=
    fetch_of_chunk hasSlice_chunkDispatch 29 _ s1 (by decide) (by decide) h1_pc
  have h2 := execute_step_base (submission.image .opening) s1 false (.ADDI .x6 .x0 0x080#12) hf29 rfl rfl
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = execInstrBr s1 (.ADDI .x6 .x0 0x080#12) := ⟨_, rfl⟩; rw [← hs2] at h2
  have h2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 30) := by
    rw [hs2]; simp only [execInstrBr, setPC_pc', h1_pc, Rv64Slice.pc_add_four]
  have h2_mem : s2.mem = s.mem := by rw [hs2]; simp only [execInstrBr, setPC_mem', setReg_mem', h1_mem]
  have h2_reg : ∀ r, r ≠ .x6 → s2.getReg r = s.getReg r := fun r hr => by
    rw [hs2]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr, h1_reg r]
  have h2_x6 : s2.getReg .x6 = BitVec.ofNat 64 canopyModeThreshold := by
    rw [hs2]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have hf30 : fetch (submission.image .opening) s2 = some (.base (.BGEU .x27 .x6 0x0044#13)) :=
    fetch_of_chunk hasSlice_chunkDispatch 30 _ s2 (by decide) (by decide) h2_pc
  have h3 := execute_step_base (submission.image .opening) s2 false (.BGEU .x27 .x6 0x0044#13) hf30 rfl rfl
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = execInstrBr s2 (.BGEU .x27 .x6 0x0044#13) := ⟨_, rfl⟩; rw [← hs3] at h3
  have hult : (BitVec.ofNat 64 qLen).ult (BitVec.ofNat 64 canopyModeThreshold) = decide (qLen < canopyModeThreshold) := by
    simp only [BitVec.ult, ofNat_toNat_lt hqLt, ofNat_toNat_lt (by decide : canopyModeThreshold < 2 ^ 64)]
  refine ⟨s3, ?_, ?_, ?_, ?_⟩
  · rw [hs3]; simp only [execInstrBr, h2_reg .x27 (by decide), hx27, h2_x6, h2_pc, hult]
    by_cases hge : canopyModeThreshold ≤ qLen
    · have hf : decide (qLen < canopyModeThreshold) = false := decide_eq_false (by omega)
      simp only [hge, hf, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc', se13_openMode1]
    · have ht : decide (qLen < canopyModeThreshold) = true := decide_eq_true (by omega)
      simp only [hge, ht, not_true_eq_false, ↓reduceIte, setPC_pc', Rv64Slice.pc_add_four]
  · rw [hs3]; dsimp only [execInstrBr]; split_ifs <;> simp [setPC_mem', h2_mem]
  · intro r hr; rw [hs3]; dsimp only [execInstrBr]; split_ifs <;> simp [getReg_setPC', h2_reg r hr]
  · rw [show (3 : Nat) = 1 + (1 + 1) from rfl, execute_compose_pure h1, execute_compose_pure h2, h3]
    simp only [pure_bind, Execution.charge, instructionCycles]

/-- Mode 1 dispatch (`idx 28 → 47`, 3 steps). -/
theorem execute_open_dispatch_mode1 (qLen : Nat) (hq : canopyModeThreshold ≤ qLen) (hqLt : qLen < 2 ^ 64)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 28))
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 qLen) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 47) ∧
      s'.mem = s.mem ∧
      (∀ r : Reg, r ≠ .x6 → s'.getReg r = s.getReg r) ∧
      execute (submission.image .opening) 3 s false = pure ⟨.unfinished, s', 3, 0⟩ := by
  rcases exec_dispatch_test qLen (by unfold canopyModeThreshold at hq; omega) hqLt s hpc hx27 with
    ⟨s', hpc', hmem', hreg', hex'⟩
  simp only [hq, ↓reduceIte] at hpc'
  exact ⟨s', hpc', hmem', hreg', hex'⟩

private theorem exec_m0_cap_loop (y : Fin 16 → Digest) :
    ∀ (rem : Nat) (_hrem : rem < 16) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 33) →
      s.getReg .x20 = BitVec.ofNat 64 (15 - rem) →
      s.getReg .x23 = BitVec.ofNat 64 (openTrapdoorAddr + 512 + 32 * (15 - rem)) →
      s.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * (15 - rem)) →
      (∀ c (hc : c < 16), readDigest s (openTrapdoorAddr + 512 + 32 * c) = y ⟨c, hc⟩) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 46) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 512) ∧
        (∀ k (hk : k ≤ rem), readDigest s' (openProofAddr + 32 * (15 - rem + k)) = y ⟨15 - rem + k, by omega⟩) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 → s'.getReg r = s.getReg r) ∧
        (∀ w : Word, (w.toNat < openProofAddr + 32 * (15 - rem) ∨ openProofAddr + 512 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
        execute (submission.image .opening) (13 * (rem + 1)) s false =
          pure ⟨.unfinished, s', 13 * (rem + 1), 0⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc hx20 hx23 hx25 hy
    rcases execute_copyDigest_post (submission.image .opening) 33 .x23 .x25 0 0
      (openTrapdoorAddr + 512 + 32 * 15) (openProofAddr + 32 * 15) s
      (slice_of_chunk hasSlice_chunkDispatch 33 (by decide) (by decide))
      hpc hx23 hx25 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
      ⟨s1, h1_pc, h1_rd, h1_reg, h1_mem, h1_ex⟩
    simp only [Nat.add_zero] at h1_rd h1_mem
    let step4 : List Instr :=
      [.ADDI .x23 .x23 0x020#12, .ADDI .x25 .x25 0x020#12, .ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x010#12]
    have h2 := execute_linear_block (submission.image .opening) 41 step4 s1 false
      (slice_of_chunk hasSlice_chunkDispatch 41 (by decide) (by decide)) h1_pc
      (by intro i hi; simp only [step4, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [step4, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step4.foldl execInstrBr s1 := ⟨_, rfl⟩
    rw [show step4.length = 4 from rfl, ← hs2] at h2
    have h2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 45) := by
      simp only [hs2, step4, List.foldl, execInstrBr, setPC_pc', h1_pc, Rv64Slice.pc_add_four]
    have h2_mem : s2.mem = s1.mem := by simp only [hs2, step4, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have h2_reg : ∀ r, r ≠ .x6 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 → s2.getReg r = s.getReg r := fun r h6 h20 h23 h25 => by
      simp only [hs2, step4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
        h6, h20, h23, h25, not_false_eq_true, h1_reg r h6]
    have h2_x20 : s2.getReg .x20 = BitVec.ofNat 64 16 := by
      simp only [hs2, step4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, h1_reg .x20 (by decide), hx20]; decide
    have h2_x6 : s2.getReg .x6 = BitVec.ofNat 64 16 := by
      simp only [hs2, step4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
        ne_eq, reduceCtorEq, not_false_eq_true]; decide
    have h2_x25 : s2.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 512) := by
      simp only [hs2, step4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, h1_reg .x25 (by decide), hx25]; decide
    have hf45 : fetch (submission.image .opening) s2 = some (.base (.BNE .x20 .x6 0x1fd0#13)) :=
      fetch_of_chunk hasSlice_chunkDispatch 45 _ s2 (by decide) (by decide) h2_pc
    have h3 := execute_step_base (submission.image .opening) s2 false (.BNE .x20 .x6 0x1fd0#13) hf45 rfl rfl
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = execInstrBr s2 (.BNE .x20 .x6 0x1fd0#13) := ⟨_, rfl⟩; rw [← hs3] at h3
    have h3_mem : s3.mem = s1.mem := by rw [hs3, execInstrBr_br_mem s2 _ (Or.inl ⟨.x20, .x6, 0x1fd0#13, rfl⟩), h2_mem]
    have h3_reg : ∀ r, s3.getReg r = s2.getReg r := fun r => by rw [hs3, execInstrBr_br_getReg s2 _ r (Or.inl ⟨.x20, .x6, 0x1fd0#13, rfl⟩)]
    refine ⟨s3, ?_, by rw [h3_reg, h2_x25], ?_, fun r h6 h20 h23 h25 => by rw [h3_reg, h2_reg r h6 h20 h23 h25], ?_, ?_⟩
    · rw [hs3]; simp only [execInstrBr, h2_x20, h2_x6, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc', h2_pc, Rv64Slice.pc_add_four]
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [readDigest_congr s3 s1 _ (fun _ _ => by simp only [MachineState.getMem, h3_mem]),
          show openProofAddr + 32 * (15 - 0 + 0) = openProofAddr + 480 from rfl, h1_rd,
          show openTrapdoorAddr + 992 = openTrapdoorAddr + 512 + 32 * 15 by omega, hy 15 (by omega)]
    · intro w hw; simp only [MachineState.getMem, h3_mem]; exact h1_mem w (by rcases hw with h | h; left; exact h; right; omega)
    · rw [show 13 * (0 + 1) = 8 + (4 + 1) from rfl, execute_compose_pure h1_ex, execute_compose_pure h2, h3]
      simp only [pure_bind, Execution.charge, instructionCycles]
  | succ rem' ih =>
    intro hrem s hpc hx20 hx23 hx25 hy
    set c := 15 - (rem' + 1)
    have hc : c < 15 := by omega
    have hnxt : c + 1 = 15 - rem' := by omega
    have htc : openTrapdoorAddr + 512 + 32 * c + 0 + 32 ≤ openProofAddr := by
      have h1 : openTrapdoorAddr + 512 + 32 * c + 0 + 32 = (openTrapdoorAddr + 512) + (32 * c + 32) := by omega
      rw [h1]
      exact Nat.le_trans (Nat.add_le_add_left (by omega : 32 * c + 32 ≤ 32 * 16) (openTrapdoorAddr + 512)) trap_caps_le_openProof
    have hpc512 : openProofAddr + 32 * c + 0 + 32 ≤ openProofAddr + 512 := by
      rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) openProofAddr
    rcases execute_copyDigest_post (submission.image .opening) 33 .x23 .x25 0 0
      (openTrapdoorAddr + 512 + 32 * c) (openProofAddr + 32 * c) s
      (slice_of_chunk hasSlice_chunkDispatch 33 (by decide) (by decide))
      hpc hx23 hx25 (by decide) (by decide) (by decide) (by decide)
      (by unfold openTrapdoorAddr; omega) (by unfold openProofAddr; omega)
      (by decide) (by decide)
      (Nat.le_trans htc (Nat.le_trans (Nat.le_add_right openProofAddr 512) openProof_512_le))
      (Nat.le_trans hpc512 openProof_512_le)
      (Or.inl (Nat.le_trans htc (Nat.le_add_right openProofAddr (32 * c + 0)))) with
      ⟨s1, h1_pc, h1_rd, h1_reg, h1_mem, h1_ex⟩
    simp only [Nat.add_zero] at h1_rd h1_mem
    let step4 : List Instr :=
      [.ADDI .x23 .x23 0x020#12, .ADDI .x25 .x25 0x020#12, .ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x010#12]
    have h2 := execute_linear_block (submission.image .opening) 41 step4 s1 false
      (slice_of_chunk hasSlice_chunkDispatch 41 (by decide) (by decide)) h1_pc
      (by intro i hi; simp only [step4, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [step4, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step4.foldl execInstrBr s1 := ⟨_, rfl⟩
    rw [show step4.length = 4 from rfl, ← hs2] at h2
    have h2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 45) := by
      simp only [hs2, step4, List.foldl, execInstrBr, setPC_pc', h1_pc, Rv64Slice.pc_add_four]
    have h2_mem : s2.mem = s1.mem := by simp only [hs2, step4, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have h2_reg : ∀ r, r ≠ .x6 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 → s2.getReg r = s.getReg r := fun r h6 h20 h23 h25 => by
      simp only [hs2, step4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
        h6, h20, h23, h25, not_false_eq_true, h1_reg r h6]
    have h2_x20 : s2.getReg .x20 = BitVec.ofNat 64 (c + 1) := by
      simp only [hs2, step4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, h1_reg .x20 (by decide), hx20,
        signExtend12_ofNat_lt 1 (by omega), Rv64Macros.add_ofNat_eq]
    have h2_x6 : s2.getReg .x6 = BitVec.ofNat 64 16 := by
      simp only [hs2, step4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
        ne_eq, reduceCtorEq, not_false_eq_true]; decide
    have h2_x23 : s2.getReg .x23 = BitVec.ofNat 64 (openTrapdoorAddr + 512 + 32 * (c + 1)) := by
      simp only [hs2, step4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, h1_reg .x23 (by decide), hx23,
        signExtend12_ofNat_lt 32 (by omega), Rv64Macros.add_ofNat_eq]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h2_x25 : s2.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * (c + 1)) := by
      simp only [hs2, step4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, h1_reg .x25 (by decide), hx25,
        signExtend12_ofNat_lt 32 (by omega), Rv64Macros.add_ofNat_eq]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hf45 : fetch (submission.image .opening) s2 = some (.base (.BNE .x20 .x6 0x1fd0#13)) :=
      fetch_of_chunk hasSlice_chunkDispatch 45 _ s2 (by decide) (by decide) h2_pc
    have h3 := execute_step_base (submission.image .opening) s2 false (.BNE .x20 .x6 0x1fd0#13) hf45 rfl rfl
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = execInstrBr s2 (.BNE .x20 .x6 0x1fd0#13) := ⟨_, rfl⟩; rw [← hs3] at h3
    have h3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 33) := by
      have hne : (BitVec.ofNat 64 (c + 1) != BitVec.ofNat 64 16) = true := by
        rw [bne_iff_ne]; exact ofNat_ne_of_ne (by omega) (by decide) (by omega)
      rw [hs3]; simp only [execInstrBr, h2_x20, h2_x6, hne, ↓reduceIte, setPC_pc', h2_pc, se13_m0HdrBack]
    have h3_mem : s3.mem = s1.mem := by rw [hs3, execInstrBr_br_mem s2 _ (Or.inl ⟨.x20, .x6, 0x1fd0#13, rfl⟩), h2_mem]
    have h3_reg : ∀ r, s3.getReg r = s2.getReg r := fun r => by rw [hs3, execInstrBr_br_getReg s2 _ r (Or.inl ⟨.x20, .x6, 0x1fd0#13, rfl⟩)]
    rcases ih (by omega) s3 h3_pc (by rw [h3_reg, h2_x20, hnxt]) (by rw [h3_reg, h2_x23, hnxt]) (by rw [h3_reg, h2_x25, hnxt])
      (fun u hu => by
        rw [readDigest_congr s3 s _ (fun j hj => by
              simp only [MachineState.getMem, h3_mem]
              have hlt : openTrapdoorAddr + 512 + 32 * u + 8 * j < openProofAddr := by
                have h1 : openTrapdoorAddr + 512 + 32 * u + 8 * j < (openTrapdoorAddr + 512) + 32 * 16 := by
                  rw [Nat.add_assoc (openTrapdoorAddr + 512)]; exact Nat.add_lt_add_left (by omega) (openTrapdoorAddr + 512)
                exact Nat.lt_of_lt_of_le h1 trap_caps_le_openProof
              exact h1_mem _ (Or.inl (by rw [ofNat_toNat_lt (Nat.lt_trans hlt openProof_lt_64)]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right openProofAddr (32 * c)))))]
        exact hy u hu) with ⟨s4, h4_pc, h4_x25, h4_rd, h4_reg, h4_mem, h4_ex⟩
    refine ⟨s4, h4_pc, h4_x25, ?_, fun r h6 h20 h23 h25 => by rw [h4_reg r h6 h20 h23 h25, h3_reg, h2_reg r h6 h20 h23 h25], ?_, ?_⟩
    · intro k hk
      rcases k with _ | k'
      · simp only [Nat.add_zero]
        have hlt64 : openProofAddr + 32 * c + 32 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by omega) openProofAddr) openProof_512_le) mem_bytes_lt64
        rw [readDigest_congr s4 s3 _ (fun j hj => h4_mem _ (Or.inl (by rw [ofNat_toNat_lt (by omega)]; omega))),
            readDigest_congr s3 s1 _ (fun _ _ => by simp only [MachineState.getMem, h3_mem]), h1_rd, hy c (by omega)]
      · have hr := h4_rd k' (by omega)
        have hfin : (⟨c + (k' + 1), by omega⟩ : Fin 16) = ⟨15 - rem' + k', by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin, ← hr, show c + (k' + 1) = 15 - rem' + k' by omega]
    · intro w hw
      rw [h4_mem w (by rcases hw with h | h; left; exact Nat.lt_of_lt_of_le h (Nat.add_le_add_left (by omega) openProofAddr); right; exact h)]
      simp only [MachineState.getMem, h3_mem]
      exact h1_mem w (by
        rcases hw with h | h
        · left; exact h
        · right; exact Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by omega) openProofAddr) h)
    · rw [show 13 * (rem' + 1 + 1) = 8 + (4 + (1 + 13 * (rem' + 1))) by omega,
          execute_compose_pure h1_ex, execute_compose_pure h2, execute_compose_pure h3, h4_ex]
      simp only [pure_bind, Execution.charge, instructionCycles]

/-- Mode 0 header emission (`idx 28 → 817`, `214` steps, `0` oracle calls). -/
theorem execute_open_mode0_header (qLen : Nat) (hqPos : 0 < qLen) (hqLt : qLen < canopyModeThreshold)
    (y : Fin 16 → Digest) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 28))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 openTrapdoorAddr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 openProofAddr)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 qLen)
    (hy : ∀ c (hc : c < 16), readDigest s (openTrapdoorAddr + 512 + 32 * c) = y ⟨c, hc⟩) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 817) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (openProofAddr + mode0HeaderBytes) ∧
      readUpperMode0 s' openProofAddr = y ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < openProofAddr ∨ openProofAddr + mode0HeaderBytes ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) openMode0HeaderSteps s false =
        pure ⟨.unfinished, s', openMode0HeaderSteps, 0⟩ := by
  have hnotge : ¬(canopyModeThreshold ≤ qLen) := by omega
  rcases exec_dispatch_test qLen hqPos (Nat.lt_trans hqLt (by decide)) s hpc hx27 with ⟨s1, h1_pc, h1_mem, h1_reg, h1_ex⟩
  simp only [hnotge, ↓reduceIte] at h1_pc
  let init2 : List Instr := [.ADDI .x20 .x0 0x000#12, .ADDI .x23 .x9 0x200#12]
  have h2 := execute_linear_block (submission.image .opening) 31 init2 s1 false
    (slice_of_chunk hasSlice_chunkDispatch 31 (by decide) (by decide)) h1_pc
    (by intro i hi; simp only [init2, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl)
    (by intro k hk; simp only [init2, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = init2.foldl execInstrBr s1 := ⟨_, rfl⟩
  rw [show init2.length = 2 from rfl, ← hs2] at h2
  have h2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 33) := by
    simp only [hs2, init2, List.foldl, execInstrBr, setPC_pc', h1_pc, Rv64Slice.pc_add_four]
  have h2_mem : s2.mem = s.mem := by simp only [hs2, init2, List.foldl, execInstrBr, setPC_mem', setReg_mem', h1_mem]
  have h2_reg : ∀ r, r ≠ .x6 → r ≠ .x20 → r ≠ .x23 → s2.getReg r = s.getReg r := fun r h6 h20 h23 => by
    simp only [hs2, init2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
      h20, h23, not_false_eq_true, h1_reg r h6]
  have h2_x20 : s2.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [hs2, init2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have h2_x23 : s2.getReg .x23 = BitVec.ofNat 64 (openTrapdoorAddr + 512) := by
    simp only [hs2, init2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, h1_reg .x9 (by decide), hx9]; decide
  rcases exec_m0_cap_loop y 15 (by omega) s2 h2_pc h2_x20
    (by simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using h2_x23)
    (by simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using (by rw [h2_reg .x25 (by decide) (by decide) (by decide), hx25] : s2.getReg .x25 = _))
    (fun c hc => by rw [readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, h2_mem])]; exact hy c hc) with
    ⟨s3, h3_pc, h3_x25, h3_rd, h3_reg, h3_mem, h3_ex⟩
  rcases step_jal_x0 (idx := 46) (dstIdx := 817) (imm := 0x000c0c#21) se21_m0ToBottom s3 h3_pc
    (fetch_of_chunk hasSlice_chunkDispatch 46 _ s3 (by decide) (by decide) h3_pc) with
    ⟨s4, h4_pc, h4_reg, h4_mem, h4_ex⟩
  refine ⟨s4, h4_pc, by rw [h4_reg, h3_x25]; rfl, ?_,
    fun r h6 h20 h23 h25 => by rw [h4_reg, h3_reg r h6 h20 h23 h25, h2_reg r h6 h20 h23], ?_, ?_⟩
  · funext v
    unfold readUpperMode0
    rw [readDigest_congr s4 s3 _ (fun _ _ => by simp only [MachineState.getMem, h4_mem])]
    have hv := h3_rd v.val (by have := v.isLt; omega)
    simpa only [Nat.sub_self, Nat.zero_add] using hv
  · intro w hw
    simp only [MachineState.getMem, h4_mem]
    have h3m := h3_mem w (by
      rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      exact hw)
    rw [show s3.mem w = s3.getMem w from rfl, h3m]; simp only [MachineState.getMem, h2_mem]
  · rw [show openMode0HeaderSteps = 3 + (2 + (13 * (15 + 1) + 1)) from rfl,
        execute_compose_pure h1_ex, execute_compose_pure h2, execute_compose_pure h3_ex, h4_ex]
    simp only [pure_bind, Execution.charge]

/-! ## 4. Shared Bottom Records & Epilogue (`idx 817 → halt`) -/

private theorem exec_bot_path_loop (heap : Nat → Digest) (pos : Nat) (hpos : pos < LENGTH) :
    ∀ (rem : Nat) (_hrem : rem < vcrBottomDepth) (pPtr : Nat) (s : MachineState),
      pPtr % 8 = 0 → openProofAddr ≤ pPtr → pPtr + 32 * (rem + 1) ≤ MEMORY_BYTES →
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 834) →
      s.getReg .x9 = BitVec.ofNat 64 openTrapdoorAddr →
      s.getReg .x20 = BitVec.ofNat 64 ((LENGTH + pos) / 2 ^ (19 - rem)) →
      s.getReg .x25 = BitVec.ofNat 64 pPtr →
      s.getReg .x28 = BitVec.ofNat 64 (rem + 1) →
      (∀ u, 16 ≤ u → u < 2 * LENGTH → readDigest s (openTrapdoorAddr + 32 * u) = heap u) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 849) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 32 * (rem + 1)) ∧
        (∀ k (hk : k ≤ rem),
          readDigest s' (pPtr + 32 * k) = heap (((LENGTH + pos) / 2 ^ (19 - rem + k)) ^^^ 1)) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 → r ≠ .x28 → s'.getReg r = s.getReg r) ∧
        (∀ w : Word, (w.toNat < pPtr ∨ pPtr + 32 * (rem + 1) ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
        execute (submission.image .opening) (15 * (rem + 1)) s false =
          pure ⟨.unfinished, s', 15 * (rem + 1), 0⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ pPtr s hpA hpLo hpHi hpc hx9 hx20 hx25 hx28 hheap
    have hL : LENGTH = 2 ^ 24 := rfl
    set nd := (LENGTH + pos) / 2 ^ 19
    have hnd_lo : 16 ≤ nd ^^^ 1 := xor1_ge16 (by omega)
    have hnd_hi : nd ^^^ 1 < 2 * LENGTH := by
      have hlt : nd < 2 ^ 25 := by omega
      exact Nat.xor_lt_two_pow (n := 25) hlt (by decide)
    have hpHi32 : pPtr + 32 ≤ MEMORY_BYTES := by omega
    let pre3 : List Instr := [.XORI .x7 .x20 0x001#12, .SLLI .x7 .x7 0x05#6, .ADD .x23 .x9 .x7]
    have h1 := execute_linear_block (submission.image .opening) 834 pre3 s false
      (slice_of_chunk hasSlice_chunkBottom 17 (by decide) (by decide)) hpc
      (by intro i hi; simp only [pre3, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [pre3, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = pre3.foldl execInstrBr s := ⟨_, rfl⟩
    rw [show pre3.length = 3 from rfl, ← hs1] at h1
    have h1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 837) := by
      simp only [hs1, pre3, List.foldl, execInstrBr, setPC_pc', hpc, Rv64Slice.pc_add_four]
    have h1_mem : s1.mem = s.mem := by simp only [hs1, pre3, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have h1_reg : ∀ r, r ≠ .x7 → r ≠ .x23 → s1.getReg r = s.getReg r := fun r h7 h23 => by
      simp only [hs1, pre3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h7, h23, not_false_eq_true]
    have h1_x23 : s1.getReg .x23 = BitVec.ofNat 64 (openTrapdoorAddr + 32 * (nd ^^^ 1)) := by
      simp only [hs1, pre3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hx9, hx20]
      rw [bv_xori_1 nd (by omega), show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl,
          bv_shl_nat (nd ^^^ 1) 5 (by omega), Rv64Macros.add_ofNat_eq]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rcases execute_copyDigest_post (submission.image .opening) 837 .x23 .x25 0 0
      (openTrapdoorAddr + 32 * (nd ^^^ 1)) pPtr s1
      (slice_of_chunk hasSlice_chunkBottom 20 (by decide) (by decide))
      h1_pc h1_x23 (by rw [h1_reg .x25 (by decide) (by decide), hx25])
      (by decide) (by decide) (by decide) (by decide)
      (by unfold openTrapdoorAddr; omega) (by omega) (by decide) (by decide)
      (Nat.le_trans (by have := trap_lt_openProof; omega) (Nat.le_trans hpLo (Nat.le_trans (Nat.le_add_right _ _) hpHi32)))
      hpHi32 (Or.inl (Nat.le_trans (by have := trap_lt_openProof; omega) hpLo)) with
      ⟨s2, h2_pc, h2_rd, h2_reg, h2_mem, h2_ex⟩
    simp only [Nat.add_zero] at h2_rd h2_mem
    let post3 : List Instr := [.ADDI .x25 .x25 0x020#12, .SRLI .x20 .x20 0x01#6, .ADDI .x28 .x28 0xfff#12]
    have h3 := execute_linear_block (submission.image .opening) 845 post3 s2 false
      (slice_of_chunk hasSlice_chunkBottom 28 (by decide) (by decide)) h2_pc
      (by intro i hi; simp only [post3, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [post3, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = post3.foldl execInstrBr s2 := ⟨_, rfl⟩
    rw [show post3.length = 3 from rfl, ← hs3] at h3
    have h3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 848) := by
      simp only [hs3, post3, List.foldl, execInstrBr, setPC_pc', h2_pc, Rv64Slice.pc_add_four]
    have h3_mem : s3.mem = s2.mem := by simp only [hs3, post3, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have h3_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 → r ≠ .x28 → s3.getReg r = s.getReg r := by
      intro r h6 h7 h20 h23 h25 h28
      simp only [hs3, post3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
        h20, h25, h28, not_false_eq_true, h2_reg r h6, h1_reg r h7 h23]
    have h3_x25 : s3.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) := by
      simp only [hs3, post3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, h2_reg .x25 (by decide), h1_reg .x25 (by decide) (by decide), hx25,
        signExtend12_ofNat_lt 32 (by omega), Rv64Macros.add_ofNat_eq]
    have h3_x28 : s3.getReg .x28 = (0#64 : Word) := by
      simp only [hs3, post3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, h2_reg .x28 (by decide), h1_reg .x28 (by decide) (by decide), hx28]; decide
    have hf848 : fetch (submission.image .opening) s3 = some (.base (.BNE .x28 .x0 0x1fc8#13)) :=
      fetch_of_chunk hasSlice_chunkBottom 31 _ s3 (by decide) (by decide) h3_pc
    have h4 := execute_step_base (submission.image .opening) s3 false (.BNE .x28 .x0 0x1fc8#13) hf848 rfl rfl
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = execInstrBr s3 (.BNE .x28 .x0 0x1fc8#13) := ⟨_, rfl⟩; rw [← hs4] at h4
    have h4_mem : s4.mem = s2.mem := by rw [hs4, execInstrBr_br_mem s3 _ (Or.inl ⟨.x28, .x0, 0x1fc8#13, rfl⟩), h3_mem]
    have h4_reg : ∀ r, s4.getReg r = s3.getReg r := fun r => by rw [hs4, execInstrBr_br_getReg s3 _ r (Or.inl ⟨.x28, .x0, 0x1fc8#13, rfl⟩)]
    refine ⟨s4, ?_, by rw [h4_reg, h3_x25], ?_, fun r h6 h7 h20 h23 h25 h28 => by rw [h4_reg, h3_reg r h6 h7 h20 h23 h25 h28], ?_, ?_⟩
    · rw [hs4]; simp only [execInstrBr, h3_x28, getReg_x0', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc', h3_pc, Rv64Slice.pc_add_four]
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [Nat.mul_zero, Nat.add_zero, show 19 - 0 + 0 = 19 from rfl,
          readDigest_congr s4 s2 _ (fun _ _ => by simp only [MachineState.getMem, h4_mem]), h2_rd,
          readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, h1_mem]), hheap _ hnd_lo hnd_hi]
    · intro w hw; simp only [MachineState.getMem, h4_mem]
      rw [show s2.mem w = s2.getMem w from rfl, h2_mem w (by rcases hw with h | h; left; exact h; right; omega)]
      simp only [MachineState.getMem, h1_mem]
    · rw [show 15 * (0 + 1) = 3 + (8 + (3 + 1)) from rfl,
          execute_compose_pure h1, execute_compose_pure h2_ex, execute_compose_pure h3, h4]
      simp only [pure_bind, Execution.charge, instructionCycles]
  | succ rem' ih =>
    intro hrem pPtr s hpA hpLo hpHi hpc hx9 hx20 hx25 hx28 hheap
    have hrem20 : rem' + 1 < 20 := by unfold vcrBottomDepth at hrem; exact hrem
    have hL : LENGTH = 2 ^ 24 := rfl
    set lv := 19 - (rem' + 1)
    have hlv : lv < 19 := by omega
    have hnxt : lv + 1 = 19 - rem' := by omega
    set nd := (LENGTH + pos) / 2 ^ lv
    have hpow_le : 2 ^ lv ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
    have hnd_ge : 64 ≤ nd := by
      have : 64 * 2 ^ lv ≤ LENGTH + pos := by
        have h1 : 64 * 2 ^ lv ≤ 64 * 2 ^ 18 := Nat.mul_le_mul_left 64 hpow_le
        have h2 : 64 * 2 ^ 18 = LENGTH := by decide
        omega
      exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity))).mpr this
    have hnd_lt : nd < 2 * LENGTH := by
      have h1 : (LENGTH + pos) / 2 ^ lv ≤ LENGTH + pos := Nat.div_le_self _ _
      omega
    have hnd_lo : 16 ≤ nd ^^^ 1 := xor1_ge16 (by omega)
    have hnd_hi : nd ^^^ 1 < 2 * LENGTH :=
      Nat.xor_lt_two_pow (n := 25) (by rw [show (2 ^ 25 : Nat) = 2 * LENGTH from by decide]; exact hnd_lt) (by decide)
    have hpHi32 : pPtr + 32 ≤ MEMORY_BYTES := by omega
    have hpLt64 : pPtr + 32 < 2 ^ 64 := Nat.lt_of_le_of_lt hpHi32 mem_bytes_lt64
    let pre3 : List Instr := [.XORI .x7 .x20 0x001#12, .SLLI .x7 .x7 0x05#6, .ADD .x23 .x9 .x7]
    have h1 := execute_linear_block (submission.image .opening) 834 pre3 s false
      (slice_of_chunk hasSlice_chunkBottom 17 (by decide) (by decide)) hpc
      (by intro i hi; simp only [pre3, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [pre3, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = pre3.foldl execInstrBr s := ⟨_, rfl⟩
    rw [show pre3.length = 3 from rfl, ← hs1] at h1
    have h1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 837) := by
      simp only [hs1, pre3, List.foldl, execInstrBr, setPC_pc', hpc, Rv64Slice.pc_add_four]
    have h1_mem : s1.mem = s.mem := by simp only [hs1, pre3, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have h1_reg : ∀ r, r ≠ .x7 → r ≠ .x23 → s1.getReg r = s.getReg r := fun r h7 h23 => by
      simp only [hs1, pre3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h7, h23, not_false_eq_true]
    have h1_x23 : s1.getReg .x23 = BitVec.ofNat 64 (openTrapdoorAddr + 32 * (nd ^^^ 1)) := by
      simp only [hs1, pre3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hx9, hx20]
      rw [bv_xori_1 nd (by omega), show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl,
          bv_shl_nat (nd ^^^ 1) 5 (by omega), Rv64Macros.add_ofNat_eq]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rcases execute_copyDigest_post (submission.image .opening) 837 .x23 .x25 0 0
      (openTrapdoorAddr + 32 * (nd ^^^ 1)) pPtr s1
      (slice_of_chunk hasSlice_chunkBottom 20 (by decide) (by decide))
      h1_pc h1_x23 (by rw [h1_reg .x25 (by decide) (by decide), hx25])
      (by decide) (by decide) (by decide) (by decide)
      (by unfold openTrapdoorAddr; omega) (by omega) (by decide) (by decide)
      (Nat.le_trans (by have := trap_lt_openProof; omega) (Nat.le_trans hpLo (Nat.le_trans (Nat.le_add_right _ _) hpHi32)))
      hpHi32 (Or.inl (Nat.le_trans (by have := trap_lt_openProof; omega) hpLo)) with
      ⟨s2, h2_pc, h2_rd, h2_reg, h2_mem, h2_ex⟩
    simp only [Nat.add_zero] at h2_rd h2_mem
    let post3 : List Instr := [.ADDI .x25 .x25 0x020#12, .SRLI .x20 .x20 0x01#6, .ADDI .x28 .x28 0xfff#12]
    have h3 := execute_linear_block (submission.image .opening) 845 post3 s2 false
      (slice_of_chunk hasSlice_chunkBottom 28 (by decide) (by decide)) h2_pc
      (by intro i hi; simp only [post3, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [post3, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = post3.foldl execInstrBr s2 := ⟨_, rfl⟩
    rw [show post3.length = 3 from rfl, ← hs3] at h3
    have h3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 848) := by
      simp only [hs3, post3, List.foldl, execInstrBr, setPC_pc', h2_pc, Rv64Slice.pc_add_four]
    have h3_mem : s3.mem = s2.mem := by simp only [hs3, post3, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have h3_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 → r ≠ .x28 → s3.getReg r = s.getReg r := by
      intro r h6 h7 h20 h23 h25 h28
      simp only [hs3, post3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
        h20, h25, h28, not_false_eq_true, h2_reg r h6, h1_reg r h7 h23]
    have h3_x20 : s3.getReg .x20 = BitVec.ofNat 64 ((LENGTH + pos) / 2 ^ (19 - rem')) := by
      simp only [hs3, post3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, h2_reg .x20 (by decide), h1_reg .x20 (by decide) (by decide), hx20]
      rw [show (0x01#6 : BitVec 6) = BitVec.ofNat 6 1 from rfl, bv_ushr_k nd 1 (by omega) (by decide),
          Nat.pow_one, Nat.div_div_eq_div_mul, ← Nat.pow_succ, show lv.succ = 19 - rem' by omega]
    have h3_x25 : s3.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) := by
      simp only [hs3, post3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, h2_reg .x25 (by decide), h1_reg .x25 (by decide) (by decide), hx25,
        signExtend12_ofNat_lt 32 (by omega), Rv64Macros.add_ofNat_eq]
    have h3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (rem' + 1) := by
      simp only [hs3, post3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, h2_reg .x28 (by decide), h1_reg .x28 (by decide) (by decide), hx28,
        show signExtend12 0xfff#12 = -1 from by decide]
      rw [show rem' + 1 + 1 = (rem' + 1) + 1 from rfl, ← Rv64Macros.add_ofNat_eq, add_assoc]; simp
    have hf848 : fetch (submission.image .opening) s3 = some (.base (.BNE .x28 .x0 0x1fc8#13)) :=
      fetch_of_chunk hasSlice_chunkBottom 31 _ s3 (by decide) (by decide) h3_pc
    have h4 := execute_step_base (submission.image .opening) s3 false (.BNE .x28 .x0 0x1fc8#13) hf848 rfl rfl
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = execInstrBr s3 (.BNE .x28 .x0 0x1fc8#13) := ⟨_, rfl⟩; rw [← hs4] at h4
    have h4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 834) := by
      have hne : (BitVec.ofNat 64 (rem' + 1) != (0#64 : Word)) = true := by
        rw [bne_iff_ne]; exact ofNat_ne_of_ne (by omega) (by decide) (by omega)
      rw [hs4]; simp only [execInstrBr, h3_x28, getReg_x0', hne, ↓reduceIte, setPC_pc', h3_pc, se13_botPathBack]
    have h4_mem : s4.mem = s2.mem := by rw [hs4, execInstrBr_br_mem s3 _ (Or.inl ⟨.x28, .x0, 0x1fc8#13, rfl⟩), h3_mem]
    have h4_reg : ∀ r, s4.getReg r = s3.getReg r := fun r => by rw [hs4, execInstrBr_br_getReg s3 _ r (Or.inl ⟨.x28, .x0, 0x1fc8#13, rfl⟩)]
    rcases ih (by omega) (pPtr + 32) s4 (by omega) (Nat.le_trans hpLo (Nat.le_add_right _ _)) (by omega)
      h4_pc (by rw [h4_reg, h3_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx9])
      (by rw [h4_reg, h3_x20]) (by rw [h4_reg, h3_x25]) (by rw [h4_reg, h3_x28])
      (fun u hu1 hu2 => by
        rw [readDigest_congr s4 s _ (fun j hj => by
              simp only [MachineState.getMem, h4_mem]
              have hlt : openTrapdoorAddr + 32 * u + 8 * j < openProofAddr := by have := trap_lt_openProof; omega
              rw [show s2.mem _ = s2.getMem _ from rfl,
                  h2_mem _ (Or.inl (by rw [ofNat_toNat_lt (Nat.lt_trans hlt openProof_lt_64)]; exact Nat.lt_of_lt_of_le hlt hpLo))]
              simp only [MachineState.getMem, h1_mem])]
        exact hheap u hu1 hu2) with ⟨s5, h5_pc, h5_x25, h5_rd, h5_reg, h5_mem, h5_ex⟩
    refine ⟨s5, h5_pc, by rw [h5_x25]; exact congrArg (BitVec.ofNat 64) (by omega), ?_,
      fun r h6 h7 h20 h23 h25 h28 => by rw [h5_reg r h6 h7 h20 h23 h25 h28, h4_reg, h3_reg r h6 h7 h20 h23 h25 h28], ?_, ?_⟩
    · intro k hk
      rcases k with _ | k'
      · simp only [Nat.mul_zero, Nat.add_zero]
        rw [readDigest_congr s5 s4 _ (fun j hj => h5_mem _ (Or.inl (by rw [ofNat_toNat_lt (by omega)]; omega))),
            readDigest_congr s4 s2 _ (fun _ _ => by simp only [MachineState.getMem, h4_mem]), h2_rd,
            readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, h1_mem]), hheap _ hnd_lo hnd_hi]
      · have hr := h5_rd k' (by omega)
        rw [show pPtr + 32 * (k' + 1) = (pPtr + 32) + 32 * k' by omega, hr, show lv + (k' + 1) = 19 - rem' + k' by omega]
    · intro w hw
      rw [h5_mem w (by rcases hw with h | h; left; omega; right; omega)]
      simp only [MachineState.getMem, h4_mem]
      rw [show s2.mem w = s2.getMem w from rfl, h2_mem w (by rcases hw with h | h; left; exact h; right; omega)]
      simp only [MachineState.getMem, h1_mem]
    · rw [show 15 * (rem' + 1 + 1) = 3 + (8 + (3 + (1 + 15 * (rem' + 1)))) by omega,
          execute_compose_pure h1, execute_compose_pure h2_ex, execute_compose_pure h3, execute_compose_pure h4, h5_ex]
      simp only [pure_bind, Execution.charge, instructionCycles]

private theorem exec_bot_position (salts : Nat → Digest) (heap : Nat → Digest)
    (pos idxAddr pPtr remLeft : Nat) (hpos : pos < LENGTH) (hrem : 0 < remLeft) (hremLt : remLeft < 2 ^ 64)
    (hidxA : idxAddr % 8 = 0) (hidxHi : idxAddr + 8 ≤ openProofAddr)
    (hpA : pPtr % 8 = 0) (hpLo : openProofAddr ≤ pPtr) (hpHi : pPtr + bottomRecordBytes ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 817))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 openTrapdoorAddr)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 openSaltAddr)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 LENGTH)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 idxAddr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 remLeft)
    (hidx : s.getMem (BitVec.ofNat 64 idxAddr) = BitVec.ofNat 64 pos)
    (hsalt : readDigest s (openSaltAddr + 32 * pos) = salts pos)
    (hheap : ∀ u, 16 ≤ u → u < 2 * LENGTH → readDigest s (openTrapdoorAddr + 32 * u) = heap u) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if remLeft = 1 then 852 else 817)) ∧
      s'.getReg .x24 = BitVec.ofNat 64 (idxAddr + 8) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + bottomRecordBytes) ∧
      s'.getReg .x27 = BitVec.ofNat 64 (remLeft - 1) ∧
      readBottomRecord s' pPtr =
        (salts pos, (List.range vcrBottomDepth).map fun k => heap (((LENGTH + pos) / 2 ^ k) ^^^ 1)) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → r ≠ .x27 → r ≠ .x28 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < pPtr ∨ pPtr + bottomRecordBytes ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) openBottomPosSteps s false =
        pure ⟨.unfinished, s', openBottomPosSteps, 0⟩ := by
  have hL : LENGTH = 2 ^ 24 := rfl
  have hpHi672 : pPtr + 672 ≤ MEMORY_BYTES := hpHi
  have hpLt64 : pPtr + 672 < 2 ^ 64 := Nat.lt_of_le_of_lt hpHi672 mem_bytes_lt64
  have hidxLt64 : idxAddr < 2 ^ 64 := Nat.lt_trans (by omega) openProof_lt_64
  -- [817]: LD x20, x24, 0
  have hf817 : fetch (submission.image .opening) s = some (.base (.LD .x20 .x24 0x000#12)) :=
    fetch_of_chunk hasSlice_chunkBottom 0 _ s (by decide) (by decide) hpc
  have hv817 : memoryArgumentsValid s (.LD .x20 .x24 0x000#12) = true := by
    simp only [memoryArgumentsValid, memAccess, hx24, signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]
    exact memValid_ld_sd idxAddr 0 (by omega)
      (Nat.le_trans hidxHi (Nat.le_trans hpLo (Nat.le_trans (Nat.le_add_right _ _) hpHi672))) hidxLt64
  have h1 := execute_step_base (submission.image .opening) s false (.LD .x20 .x24 0x000#12) hf817 rfl hv817
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = execInstrBr s (.LD .x20 .x24 0x000#12) := ⟨_, rfl⟩; rw [← hs1] at h1
  have h1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 818) := by
    rw [hs1]; simp only [execInstrBr, setPC_pc', hpc, Rv64Slice.pc_add_four]
  have h1_mem : s1.mem = s.mem := by rw [hs1]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have h1_reg : ∀ r, r ≠ .x20 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have h1_x20 : s1.getReg .x20 = BitVec.ofNat 64 pos := by
    rw [hs1]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
      hx24, signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero, hidx]
  -- [818..819]: SLLI x6, x20, 5; ADD x23, x18, x6
  let mkSalt : List Instr := [.SLLI .x6 .x20 0x05#6, .ADD .x23 .x18 .x6]
  have h2 := execute_linear_block (submission.image .opening) 818 mkSalt s1 false
    (slice_of_chunk hasSlice_chunkBottom 1 (by decide) (by decide)) h1_pc
    (by intro i hi; simp only [mkSalt, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl)
    (by intro k hk; simp only [mkSalt, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = mkSalt.foldl execInstrBr s1 := ⟨_, rfl⟩
  rw [show mkSalt.length = 2 from rfl, ← hs2] at h2
  have h2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 820) := by
    simp only [hs2, mkSalt, List.foldl, execInstrBr, setPC_pc', h1_pc, Rv64Slice.pc_add_four]
  have h2_mem : s2.mem = s.mem := by simp only [hs2, mkSalt, List.foldl, execInstrBr, setPC_mem', setReg_mem', h1_mem]
  have h2_reg : ∀ r, r ≠ .x6 → r ≠ .x20 → r ≠ .x23 → s2.getReg r = s.getReg r := fun r h6 h20 h23 => by
    simp only [hs2, mkSalt, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
      h6, h23, not_false_eq_true, h1_reg r h20]
  have h2_x23 : s2.getReg .x23 = BitVec.ofNat 64 (openSaltAddr + 32 * pos) := by
    simp only [hs2, mkSalt, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, h1_reg .x18 (by decide), hx18, h1_x20]
    rw [show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_nat pos 5 (by omega), Rv64Macros.add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by omega)
  -- [820..827]: copyDigest x23 -> x25 (salt)
  rcases execute_copyDigest_post (submission.image .opening) 820 .x23 .x25 0 0
    (openSaltAddr + 32 * pos) pPtr s2
    (slice_of_chunk hasSlice_chunkBottom 3 (by decide) (by decide))
    h2_pc h2_x23 (by rw [h2_reg .x25 (by decide) (by decide) (by decide), hx25])
    (by decide) (by decide) (by decide) (by decide)
    (by unfold openSaltAddr; omega) (by omega) (by decide) (by decide)
    (Nat.le_trans (by have h := (by decide : openSaltAddr + 32 * LENGTH < openProofAddr); omega)
      (Nat.le_trans hpLo (Nat.le_trans (Nat.le_add_right _ _) hpHi672)))
    (by omega) (Or.inl (Nat.le_trans (by have h := (by decide : openSaltAddr + 32 * LENGTH < openProofAddr); omega) hpLo)) with
    ⟨s3, h3_pc, h3_salt, h3_reg, h3_mem, h3_ex⟩
  simp only [Nat.add_zero] at h3_salt h3_mem
  -- [828..832]: ADDI x25, 32; ADD x20, x20, x19; li x28, 20
  let mid5 : List Instr :=
    [.ADDI .x25 .x25 0x020#12, .ADD .x20 .x20 .x19, .ADDI .x28 .x0 0x000#12,
     .SLLI .x28 .x28 0x0b#6, .ADDI .x28 .x28 0x014#12]
  have h4 := execute_linear_block (submission.image .opening) 828 mid5 s3 false
    (slice_of_chunk hasSlice_chunkBottom 11 (by decide) (by decide)) h3_pc
    (by intro i hi; simp only [mid5, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [mid5, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = mid5.foldl execInstrBr s3 := ⟨_, rfl⟩
  rw [show mid5.length = 5 from rfl, ← hs4] at h4
  have h4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 833) := by
    simp only [hs4, mid5, List.foldl, execInstrBr, setPC_pc', h3_pc, Rv64Slice.pc_add_four]
  have h4_mem : s4.mem = s3.mem := by simp only [hs4, mid5, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have h4_reg : ∀ r, r ≠ .x6 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 → r ≠ .x28 → s4.getReg r = s.getReg r := by
    intro r h6 h20 h23 h25 h28
    simp only [hs4, mid5, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
      h20, h25, h28, not_false_eq_true, h3_reg r h6, h2_reg r h6 h20 h23]
  have h4_x20 : s4.getReg .x20 = BitVec.ofNat 64 (LENGTH + pos) := by
    have h2_x20 : s2.getReg .x20 = BitVec.ofNat 64 pos := by
      simp only [hs2, mkSalt, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
        reduceCtorEq, not_false_eq_true, h1_x20]
    simp only [hs4, mid5, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, h3_reg .x20 (by decide), h3_reg .x19 (by decide),
      h2_reg .x19 (by decide) (by decide) (by decide), h2_x20, hx19, Rv64Macros.add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have h4_x25 : s4.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) := by
    simp only [hs4, mid5, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, h3_reg .x25 (by decide),
      h2_reg .x25 (by decide) (by decide) (by decide), hx25,
      signExtend12_ofNat_lt 32 (by omega), Rv64Macros.add_ofNat_eq]
  have h4_x28 : s4.getReg .x28 = BitVec.ofNat 64 20 := by
    simp only [hs4, mid5, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true]; decide
  -- [833]: BEQ x28, x0, skip (not taken since 20 != 0)
  have hf833 : fetch (submission.image .opening) s4 = some (.base (.BEQ .x28 .x0 0x0040#13)) :=
    fetch_of_chunk hasSlice_chunkBottom 16 _ s4 (by decide) (by decide) h4_pc
  have h5 := execute_step_base (submission.image .opening) s4 false (.BEQ .x28 .x0 0x0040#13) hf833 rfl rfl
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = execInstrBr s4 (.BEQ .x28 .x0 0x0040#13) := ⟨_, rfl⟩; rw [← hs5] at h5
  have h5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 834) := by
    rw [hs5]; simp only [execInstrBr, h4_x28, getReg_x0', show ((20#64 : Word) == 0#64) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, setPC_pc', h4_pc, Rv64Slice.pc_add_four]
  have h5_mem : s5.mem = s3.mem := by rw [hs5, execInstrBr_br_mem s4 _ (Or.inr ⟨.x28, .x0, 0x0040#13, rfl⟩), h4_mem]
  have h5_reg : ∀ r, s5.getReg r = s4.getReg r := fun r => by rw [hs5, execInstrBr_br_getReg s4 _ r (Or.inr ⟨.x28, .x0, 0x0040#13, rfl⟩)]
  -- [834 → 849]: 20-level bottom path loop
  rcases exec_bot_path_loop heap pos hpos 19 (by decide) (pPtr + 32) s5 (by omega)
    (Nat.le_trans hpLo (Nat.le_add_right _ _)) (by omega) h5_pc
    (by rw [h5_reg, h4_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide), hx9])
    (by rw [h5_reg, h4_x20]; simp) (by rw [h5_reg, h4_x25]) (by rw [h5_reg, h4_x28])
    (fun u hu1 hu2 => by
      rw [readDigest_congr s5 s _ (fun j hj => by
            simp only [MachineState.getMem, h5_mem]
            have hlt : openTrapdoorAddr + 32 * u + 8 * j < openProofAddr := by have := trap_lt_openProof; omega
            rw [show s3.mem _ = s3.getMem _ from rfl,
                h3_mem _ (Or.inl (by rw [ofNat_toNat_lt (Nat.lt_trans hlt openProof_lt_64)]; exact Nat.lt_of_lt_of_le hlt hpLo))]
            simp only [MachineState.getMem, h2_mem])]
      exact hheap u hu1 hu2) with ⟨s6, h6_pc, h6_x25, h6_sibs, h6_reg, h6_mem, h6_ex⟩
  -- [849..851]: ADDI x24, 8; ADDI x27, -1; BNE x27, x0, 817
  let tail2 : List Instr := [.ADDI .x24 .x24 0x008#12, .ADDI .x27 .x27 0xfff#12]
  have h7 := execute_linear_block (submission.image .opening) 849 tail2 s6 false
    (slice_of_chunk hasSlice_chunkBottom 32 (by decide) (by decide)) h6_pc
    (by intro i hi; simp only [tail2, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl)
    (by intro k hk; simp only [tail2, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = tail2.foldl execInstrBr s6 := ⟨_, rfl⟩
  rw [show tail2.length = 2 from rfl, ← hs7] at h7
  have h7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * 851) := by
    simp only [hs7, tail2, List.foldl, execInstrBr, setPC_pc', h6_pc, Rv64Slice.pc_add_four]
  have h7_mem : s7.mem = s6.mem := by simp only [hs7, tail2, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have h7_reg : ∀ r, r ≠ .x24 → r ≠ .x27 → s7.getReg r = s6.getReg r := fun r h24 h27 => by
    simp only [hs7, tail2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h24, h27, not_false_eq_true]
  have h7_x24 : s7.getReg .x24 = BitVec.ofNat 64 (idxAddr + 8) := by
    simp only [hs7, tail2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true,
      h6_reg .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h5_reg, h4_reg .x24 (by decide) (by decide) (by decide) (by decide) (by decide), hx24,
      signExtend12_ofNat_lt 8 (by omega), Rv64Macros.add_ofNat_eq]
  have h7_x27 : s7.getReg .x27 = BitVec.ofNat 64 (remLeft - 1) := by
    simp only [hs7, tail2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true,
      h6_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h5_reg, h4_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide), hx27,
      show signExtend12 0xfff#12 = -1 from by decide]
    rw [show remLeft = (remLeft - 1) + 1 by omega, ← Rv64Macros.add_ofNat_eq, add_assoc]; simp
  have hf851 : fetch (submission.image .opening) s7 = some (.base (.BNE .x27 .x0 0x1f78#13)) :=
    fetch_of_chunk hasSlice_chunkBottom 34 _ s7 (by decide) (by decide) h7_pc
  have h8 := execute_step_base (submission.image .opening) s7 false (.BNE .x27 .x0 0x1f78#13) hf851 rfl rfl
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = execInstrBr s7 (.BNE .x27 .x0 0x1f78#13) := ⟨_, rfl⟩; rw [← hs8] at h8
  have h8_mem : s8.mem = s6.mem := by rw [hs8, execInstrBr_br_mem s7 _ (Or.inl ⟨.x27, .x0, 0x1f78#13, rfl⟩), h7_mem]
  have h8_reg : ∀ r, s8.getReg r = s7.getReg r := fun r => by rw [hs8, execInstrBr_br_getReg s7 _ r (Or.inl ⟨.x27, .x0, 0x1f78#13, rfl⟩)]
  refine ⟨s8, ?_, by rw [h8_reg, h7_x24],
    by rw [h8_reg, h7_reg .x25 (by decide) (by decide), h6_x25]; exact congrArg (BitVec.ofNat 64) (by unfold bottomRecordBytes; omega),
    by rw [h8_reg, h7_x27], ?_, ?_, ?_, ?_⟩
  · rw [hs8]; simp only [execInstrBr, h7_x27, getReg_x0', h7_pc]
    by_cases h1r : remLeft = 1
    · subst h1r; simp only [Nat.sub_self, ↓reduceIte, show (BitVec.ofNat 64 0 != (0#64 : Word)) = false from rfl,
        Bool.false_eq_true, setPC_pc', Rv64Slice.pc_add_four]
    · have hne : (BitVec.ofNat 64 (remLeft - 1) != (0#64 : Word)) = true := by
        rw [bne_iff_ne]; exact ofNat_ne_of_ne (by omega) (by decide) (by omega)
      simp only [h1r, hne, ↓reduceIte, setPC_pc', se13_botPosBack]
  · simp only [readBottomRecord, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [readDigest_congr s8 s6 _ (fun _ _ => by simp only [MachineState.getMem, h8_mem]),
          readDigest_congr s6 s5 _ (fun j hj => h6_mem _ (Or.inl (by rw [ofNat_toNat_lt (by omega)]; omega))),
          readDigest_congr s5 s3 _ (fun _ _ => by simp only [MachineState.getMem, h5_mem]), h3_salt,
          readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, h2_mem]), hsalt]
    · apply List.map_congr_left; intro k hk; have hk20 : k < vcrBottomDepth := List.mem_range.mp hk
      rw [readDigest_congr s8 s6 _ (fun _ _ => by simp only [MachineState.getMem, h8_mem])]
      have hs := h6_sibs k (by unfold vcrBottomDepth at hk20; omega)
      simpa only [Nat.sub_self, Nat.zero_add] using hs
  · intro r h6 h7 h20 h23 h24 h25 h27 h28
    rw [h8_reg, h7_reg r h24 h27, h6_reg r h6 h7 h20 h23 h25 h28, h5_reg, h4_reg r h6 h20 h23 h25 h28]
  · intro w hw
    simp only [MachineState.getMem, h8_mem]
    rw [show s6.mem w = s6.getMem w from rfl, h6_mem w (by rcases hw with h | h; left; omega; right; unfold bottomRecordBytes at h; omega)]
    simp only [MachineState.getMem, h5_mem]
    rw [show s3.mem w = s3.getMem w from rfl, h3_mem w (by rcases hw with h | h; left; exact h; right; unfold bottomRecordBytes at h; omega)]
    simp only [MachineState.getMem, h2_mem]
  · rw [show openBottomPosSteps = 1 + (2 + (8 + (5 + (1 + (15 * (19 + 1) + (2 + 1)))))) from rfl,
        execute_compose_pure h1, execute_compose_pure h2, execute_compose_pure h3_ex,
        execute_compose_pure h4, execute_compose_pure h5, execute_compose_pure h6_ex,
        execute_compose_pure h7, h8]
    simp only [pure_bind, Execution.charge, instructionCycles]

private theorem exec_bot_loop (salts : Nat → Digest) (heap : Nat → Digest)
    (sortedPos : List Index) :
    ∀ (rem : Nat) (_hrem : rem < sortedPos.length) (pPtr : Nat) (s : MachineState),
      pPtr % 8 = 0 → openProofAddr ≤ pPtr →
      pPtr + bottomRecordBytes * (rem + 1) ≤ MEMORY_BYTES →
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 817) →
      s.getReg .x9 = BitVec.ofNat 64 openTrapdoorAddr →
      s.getReg .x18 = BitVec.ofNat 64 openSaltAddr →
      s.getReg .x19 = BitVec.ofNat 64 LENGTH →
      s.getReg .x24 = BitVec.ofNat 64 (openIndicesAddr + 8 * (sortedPos.length - 1 - rem)) →
      s.getReg .x25 = BitVec.ofNat 64 pPtr →
      s.getReg .x27 = BitVec.ofNat 64 (rem + 1) →
      sortedPos.length ≤ LENGTH →
      (∀ k (hk : k < sortedPos.length),
        s.getMem (BitVec.ofNat 64 (openIndicesAddr + 8 * k)) = BitVec.ofNat 64 (sortedPos[k]'hk).val) →
      (∀ i, i < LENGTH → readDigest s (openSaltAddr + 32 * i) = salts i) →
      (∀ u, 16 ≤ u → u < 2 * LENGTH → readDigest s (openTrapdoorAddr + 32 * u) = heap u) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 852) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (pPtr + bottomRecordBytes * (rem + 1)) ∧
        (∀ k (hk : k ≤ rem),
          let pos := (sortedPos[sortedPos.length - 1 - rem + k]'(by omega)).val
          readBottomRecord s' (pPtr + bottomRecordBytes * k) =
            (salts pos, (List.range vcrBottomDepth).map fun l => heap (((LENGTH + pos) / 2 ^ l) ^^^ 1))) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → r ≠ .x27 → r ≠ .x28 → s'.getReg r = s.getReg r) ∧
        (∀ w : Word, (w.toNat < pPtr ∨ pPtr + bottomRecordBytes * (rem + 1) ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
        execute (submission.image .opening) (openBottomPosSteps * (rem + 1)) s false =
          pure ⟨.unfinished, s', openBottomPosSteps * (rem + 1), 0⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro hrem pPtr s hpA hpLo hpHi hpc hx9 hx18 hx19 hx24 hx25 hx27 hlen hidx hsalt hheap
    have hmul1 : bottomRecordBytes * (0 + 1) = bottomRecordBytes := by omega
    set i := sortedPos.length - 1
    have hi : i < sortedPos.length := by omega
    set pos := (sortedPos[i]'hi).val
    have hpos : pos < LENGTH := (sortedPos[i]'hi).isLt
    rcases exec_bot_position salts heap pos (openIndicesAddr + 8 * i) pPtr 1 hpos (by omega) (by decide)
      (by unfold openIndicesAddr; omega) (by have := idx_lt_openProof; omega)
      hpA hpLo (by rw [← hmul1]; exact hpHi) s hpc hx9 hx18 hx19 hx24 hx25 hx27
      (hidx i hi) (hsalt pos hpos) hheap with ⟨s1, h1_pc, _, h1_x25, _, h1_rec, h1_reg, h1_mem, h1_ex⟩
    simp only [↓reduceIte] at h1_pc
    have hst1 : openBottomPosSteps * (0 + 1) = openBottomPosSteps := by omega
    refine ⟨s1, h1_pc, by rw [hmul1]; exact h1_x25, ?_, h1_reg, by rw [hmul1]; exact h1_mem,
      by rw [hst1]; exact h1_ex⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    dsimp only
    have hpos_eq : (sortedPos[sortedPos.length - 1 - 0 + 0]'(by omega)).val = pos := by
      dsimp only [pos, i]; congr 1
    rw [Nat.mul_zero, Nat.add_zero, hpos_eq]
    exact h1_rec
  | succ rem' ih =>
    intro hrem pPtr s hpA hpLo hpHi hpc hx9 hx18 hx19 hx24 hx25 hx27 hlen hidx hsalt hheap
    have hmul : bottomRecordBytes * (rem' + 1 + 1) = bottomRecordBytes + bottomRecordBytes * (rem' + 1) := by ring
    set i := sortedPos.length - 1 - (rem' + 1)
    have hi : i < sortedPos.length := by omega
    have hnxt : i + 1 = sortedPos.length - 1 - rem' := by omega
    set pos := (sortedPos[i]'hi).val
    have hpos : pos < LENGTH := (sortedPos[i]'hi).isLt
    have hpHi1 : pPtr + bottomRecordBytes ≤ MEMORY_BYTES :=
      Nat.le_trans (by rw [hmul]; exact Nat.add_le_add_left (Nat.le_add_right _ _) pPtr) hpHi
    have hpLt64 : pPtr + bottomRecordBytes < 2 ^ 64 := Nat.lt_of_le_of_lt hpHi1 mem_bytes_lt64
    rcases exec_bot_position salts heap pos (openIndicesAddr + 8 * i) pPtr (rem' + 1 + 1) hpos (by omega)
      (Nat.lt_of_le_of_lt (by omega : rem' + 1 + 1 ≤ LENGTH) (by decide))
      (by unfold openIndicesAddr; omega) (by have := idx_lt_openProof; omega)
      hpA hpLo hpHi1 s hpc hx9 hx18 hx19 hx24 hx25 hx27
      (hidx i hi) (hsalt pos hpos) hheap with ⟨s1, h1_pc, h1_x24, h1_x25, h1_x27, h1_rec, h1_reg, h1_mem, h1_ex⟩
    simp only [show ¬(rem' + 1 + 1 = 1) by omega, ↓reduceIte, Nat.add_sub_cancel] at h1_pc h1_x27
    have h1_lo : ∀ addr, addr < openProofAddr → s1.getMem (BitVec.ofNat 64 addr) = s.getMem (BitVec.ofNat 64 addr) :=
      fun addr hlt => h1_mem _ (Or.inl (by rw [ofNat_toNat_lt (Nat.lt_trans hlt openProof_lt_64)]; exact Nat.lt_of_lt_of_le hlt hpLo))
    rcases ih (by omega) (pPtr + bottomRecordBytes) s1 (by unfold bottomRecordBytes; omega)
      (Nat.le_trans hpLo (Nat.le_add_right _ _)) (by rw [Nat.add_assoc, ← hmul]; exact hpHi) h1_pc
      (by rw [h1_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx9])
      (by rw [h1_reg .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx18])
      (by rw [h1_reg .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx19])
      (by rw [h1_x24]; exact congrArg (BitVec.ofNat 64) (by omega)) h1_x25 h1_x27 hlen
      (fun k hk => by rw [h1_lo _ (by have := idx_lt_openProof; omega)]; exact hidx k hk)
      (fun u hu => by rw [readDigest_congr s1 s _ (fun j hj => h1_lo _ (by have h := (by decide : openSaltAddr + 32 * LENGTH < openProofAddr); omega))]; exact hsalt u hu)
      (fun u hu1 hu2 => by rw [readDigest_congr s1 s _ (fun j hj => h1_lo _ (by have := trap_lt_openProof; omega))]; exact hheap u hu1 hu2) with
      ⟨s2, h2_pc, h2_x25, h2_recs, h2_reg, h2_mem, h2_ex⟩
    refine ⟨s2, h2_pc, by rw [h2_x25, Nat.add_assoc, ← hmul], ?_,
      fun r h6 h7 h20 h23 h24 h25 h27 h28 => by rw [h2_reg r h6 h7 h20 h23 h24 h25 h27 h28, h1_reg r h6 h7 h20 h23 h24 h25 h27 h28], ?_, ?_⟩
    · intro k hk
      rcases k with _ | k'
      · simp only [Nat.mul_zero, Nat.add_zero]
        have hrec_eq : readBottomRecord s2 pPtr = readBottomRecord s1 pPtr := by
          simp only [readBottomRecord, Prod.mk.injEq]
          refine ⟨?_, ?_⟩
          · exact readDigest_congr s2 s1 pPtr (fun j hj => h2_mem _ (Or.inl (by
              have h672 : pPtr + 672 < 2 ^ 64 := hpLt64
              rw [ofNat_toNat_lt (by omega)]; unfold bottomRecordBytes; omega)))
          · apply List.map_congr_left; intro l hl; have hl20 := List.mem_range.mp hl
            exact readDigest_congr s2 s1 _ (fun j hj => h2_mem _ (Or.inl (by
              have h672 : pPtr + 672 < 2 ^ 64 := hpLt64
              have hl' : l < 20 := by unfold vcrBottomDepth at hl20; exact hl20
              rw [ofNat_toNat_lt (by omega)]; unfold bottomRecordBytes; omega)))
        rw [hrec_eq]
        have hpos_eq : (sortedPos[sortedPos.length - 1 - (rem' + 1)]'(by omega)).val = pos := rfl
        exact h1_rec
      · have hr := h2_recs k' (by omega)
        rw [show pPtr + bottomRecordBytes * (k' + 1) = (pPtr + bottomRecordBytes) + bottomRecordBytes * k' by ring]
        dsimp only at hr ⊢
        have hpos_eq : (sortedPos[sortedPos.length - 1 - (rem' + 1) + (k' + 1)]'(by omega)).val =
            (sortedPos[sortedPos.length - 1 - rem' + k']'(by omega)).val := by
          congr 1; exact getElem_congr_idx (by omega)
        rw [hpos_eq]
        exact hr
    · intro w hw
      rw [h2_mem w (by rcases hw with h | h; left; omega; right; rw [Nat.add_assoc, ← hmul]; exact h),
          h1_mem w (by rcases hw with h | h; left; exact h; right; rw [hmul] at h; omega)]
    · rw [show openBottomPosSteps * (rem' + 1 + 1) = openBottomPosSteps + openBottomPosSteps * (rem' + 1) by ring,
          execute_compose_pure h1_ex, h2_ex]
      simp only [pure_bind, Execution.charge]

/-- Execute shared bottom records (`idx 817 → 852`), compute `x11 = x25 - openProofAddr`, and halt (`Exit.success`). -/
theorem execute_open_bottom_halt (salts : Nat → Digest) (heap : Nat → Digest)
    (sortedPos : List Index) (hne : 0 < sortedPos.length) (hlen : sortedPos.length ≤ LENGTH)
    (hdrBytes : Nat) (hHdrA : hdrBytes % 8 = 0)
    (hpHi : openProofAddr + hdrBytes + bottomRecordBytes * sortedPos.length ≤ MEMORY_BYTES)
    (s : MachineState) (fuel : Nat)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 817))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 openTrapdoorAddr)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 openSaltAddr)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 LENGTH)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 openIndicesAddr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 (openProofAddr + hdrBytes))
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 sortedPos.length)
    (hpb : s.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase)) = BitVec.ofNat 64 openProofAddr)
    (hidx : ∀ k (hk : k < sortedPos.length),
      s.getMem (BitVec.ofNat 64 (openIndicesAddr + 8 * k)) = BitVec.ofNat 64 (sortedPos[k]'hk).val)
    (hsalt : ∀ i, i < LENGTH → readDigest s (openSaltAddr + 32 * i) = salts i)
    (hheap : ∀ u, 16 ≤ u → u < 2 * LENGTH → readDigest s (openTrapdoorAddr + 32 * u) = heap u) :
    ∃ s',
      s'.getReg .x11 = BitVec.ofNat 64 (hdrBytes + bottomRecordBytes * sortedPos.length) ∧
      (∀ k (hk : k < sortedPos.length),
        let pos := (sortedPos[k]'hk).val
        readBottomRecord s' (openProofAddr + hdrBytes + bottomRecordBytes * k) =
          (salts pos, (List.range vcrBottomDepth).map fun l => heap (((LENGTH + pos) / 2 ^ l) ^^^ 1))) ∧
      (∀ w : Word, (w.toNat < openProofAddr + hdrBytes ∨ openProofAddr + hdrBytes + bottomRecordBytes * sortedPos.length ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) (openBottomHaltSteps sortedPos.length + fuel) s false =
        pure ⟨.success, s', openBottomHaltSteps sortedPos.length, 0⟩ := by
  have hsub : sortedPos.length - 1 + 1 = sortedPos.length := by omega
  rcases exec_bot_loop salts heap sortedPos (sortedPos.length - 1) (by omega)
    (openProofAddr + hdrBytes) s (by unfold openProofAddr; omega) (Nat.le_add_right _ _)
    (by rw [hsub]; exact hpHi) hpc hx9 hx18 hx19
    (by simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hx24) hx25
    (by rw [hsub]; exact hx27) hlen hidx hsalt hheap with
    ⟨s1, h1_pc, h1_x25, h1_recs, h1_reg, h1_mem, h1_ex⟩
  rw [hsub] at h1_x25 h1_mem h1_ex
  have h1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
  -- [852]: LD x6, x3, offSavedProofBase
  rcases step_ld_x3 (idx := 852) (off := offSavedProofBase) (rd := .x6) (by decide) (by decide) (by decide) s1 h1_pc h1_x3
    (fetch_of_chunk hasSlice_chunkBottom 35 _ s1 (by decide) (by decide) h1_pc) with
    ⟨s2, h2_pc, h2_x6_raw, h2_reg, h2_mem, h2_ex⟩
  have h2_x6 : s2.getReg .x6 = BitVec.ofNat 64 openProofAddr := by
    rw [h2_x6_raw, h1_mem _ (Or.inl (by rw [ofNat_toNat_lt proofBase_lt_64]; exact Nat.lt_of_lt_of_le proofBase_lt_openProof (Nat.le_add_right _ _))), hpb]
  -- [853]: SUB x11, x25, x6
  have hf853 : fetch (submission.image .opening) s2 = some (.base (.SUB .x11 .x25 .x6)) :=
    fetch_of_chunk hasSlice_chunkBottom 36 _ s2 (by decide) (by decide) h2_pc
  have h3 := execute_step_base (submission.image .opening) s2 false (.SUB .x11 .x25 .x6) hf853 rfl rfl
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = execInstrBr s2 (.SUB .x11 .x25 .x6) := ⟨_, rfl⟩; rw [← hs3] at h3
  have h3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 854) := by
    rw [hs3]; simp only [execInstrBr, setPC_pc', h2_pc, Rv64Slice.pc_add_four]
  have h3_mem : s3.mem = s1.mem := by rw [hs3]; simp only [execInstrBr, setPC_mem', setReg_mem', h2_mem]
  have h3_x11 : s3.getReg .x11 = BitVec.ofNat 64 (hdrBytes + bottomRecordBytes * sortedPos.length) := by
    rw [hs3]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
      h2_reg .x25 (by decide), h1_x25, h2_x6]
    rw [show openProofAddr + hdrBytes + bottomRecordBytes * sortedPos.length =
          openProofAddr + (hdrBytes + bottomRecordBytes * sortedPos.length) by omega,
        ← Rv64Macros.add_ofNat_eq, add_sub_cancel_left]
  -- [854..856]: halt true
  rcases execute_halt (submission.image .opening) 854 true s3 fuel false
    (slice_of_chunk hasSlice_chunkBottom 37 (by decide) (by decide)) h3_pc with
    ⟨s4, h4_mem, h4_reg, h4_ex⟩
  have h41 : s4.mem = s1.mem := by rw [h4_mem, h3_mem]
  refine ⟨s4, by rw [h4_reg .x11 (by decide) (by decide), h3_x11], ?_, ?_, ?_⟩
  · intro k hk
    have hr := h1_recs k (by omega)
    have hrec_eq : readBottomRecord s4 (openProofAddr + hdrBytes + bottomRecordBytes * k) =
        readBottomRecord s1 (openProofAddr + hdrBytes + bottomRecordBytes * k) := by
      simp only [readBottomRecord, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · exact readDigest_congr s4 s1 _ (fun _ _ => by simp only [MachineState.getMem, h41])
      · apply List.map_congr_left; intro _ _
        exact readDigest_congr s4 s1 _ (fun _ _ => by simp only [MachineState.getMem, h41])
    rw [hrec_eq]
    dsimp only at hr ⊢
    have hpos_eq : (sortedPos[k]'hk).val = (sortedPos[sortedPos.length - 1 - (sortedPos.length - 1) + k]'(by omega)).val := by
      congr 1; exact getElem_congr_idx (by omega)
    rw [hpos_eq]
    exact hr
  · intro w hw; simp only [MachineState.getMem, h41]; exact h1_mem w hw
  · rw [show openBottomHaltSteps sortedPos.length + fuel =
          openBottomPosSteps * sortedPos.length + (1 + (1 + (3 + fuel))) by unfold openBottomHaltSteps; omega,
        execute_compose_pure h1_ex, execute_compose_pure h2_ex, execute_compose_pure h3, h4_ex]
    simp only [pure_bind, Execution.charge, instructionCycles, ↓reduceIte]
    have hc : openBottomPosSteps * sortedPos.length + (1 + (1 + 3)) = openBottomHaltSteps sortedPos.length := by
      unfold openBottomHaltSteps; omega
    rw [hc]

end CommitGolfCandidate.OpeningDispatchBottom
