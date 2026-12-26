import CommitGolfCandidate.CheckChunks
import CommitGolfCandidate.Rv64Helpers

/-!
# RV64IM Verification of `checkCode` Entry, Empty Case, and Mode 0 (`0..67`, `910..911`)

Proves exact deterministic refinement under `simulateQ impl` for:
1. Entry prologue & dispatch (`0..15`):
   - `|Q| = 0` → `check-empty` (`910..911`): accepts iff `proofBytes = 0`, else rejects.
   - `0 < |Q| < 128` → `pc = 16` (Mode 0).
   - `|Q| ≥ 128` → `pc = 68` (Mode 1).
2. Mode 0 upper check (`16..67`):
   - `proofBytes ≠ 512 + 672 * |Q|` → rejects (`.failure`).
   - `proofBytes = 512 + 672 * |Q|` and `cosetTreeRoot compress 0 _ (bfEncode 0 y) ≠ root` → rejects.
   - `proofBytes = 512 + 672 * |Q|` and `cosetTreeRoot compress 0 _ (bfEncode 0 y) = root` → reaches
     `check-bottom` (`pc = 871`) with `scratchY0[c] = (y c).bits`, `x25 = proofAddr + 512`,
     and `63` oracle calls.
-/

namespace CommitGolfCandidate.CheckMode0

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.VcrMacrosExtra CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubCoset CommitGolfCandidate.VcrSubEncode
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.CheckSlices CommitGolfCandidate.CheckChunks

/-! ## 1. Prologue (`0..12`) and Empty Check (`910..911`) -/

private def prologueInstrs : List Instr :=
  [ .ADDI .x26 .x11 0x0#12
  , .ADDI .x24 .x13 0x0#12
  , .ADDI .x8  .x14 0x0#12
  , .ADDI .x25 .x15 0x0#12
  , .ADDI .x27 .x16 0x0#12
  , .ADDI .x3  .x0  0x0#12
  , .SLLI .x3  .x3  0xb#6
  , .ADDI .x3  .x3  0x5#12
  , .SLLI .x3  .x3  0xb#6
  , .ADDI .x3  .x3  0x0#12
  , .ADDI .x21 .x0  0x0#12
  , .SLLI .x21 .x21 0xb#6
  , .ADDI .x21 .x21 0x100#12 ]

private theorem check_has_prologue : HasSlice (submission.image .check) 0 prologueInstrs :=
  check_slice_of_chunk hasSlice_chunkEntryMode0 0 (by decide) (by decide)

private theorem check_dataBase_eq : dataBase (submission.image .check) = MEMORY_BYTES - 480 := by
  unfold dataBase
  have hlen : (submission.image .check).data.length = 480 := twiddleData_length
  rw [hlen]; rfl

/-- Helper to compose two pure `execute` runs (no oracle calls) without `<$>` typeclass search. -/
private theorem exec_comp_pure (n1 n2 : Nat) (s0 s1 s2 : MachineState) (ex : Exit) (c1 c2 : Nat)
    (h1 : execute (submission.image .check) n1 s0 false = pure ⟨.unfinished, s1, c1, 0⟩)
    (h2 : execute (submission.image .check) n2 s1 false = pure ⟨ex, s2, c2, 0⟩) :
    execute (submission.image .check) (n1 + n2) s0 false = pure ⟨ex, s2, c1 + c2, 0⟩ := by
  rw [execute_add, h1, pure_bind]
  change (execute (submission.image .check) n2 s1 false >>= fun e => pure (e.charge c1 0)) = _
  rw [h2, pure_bind]; rfl


private theorem execBr_BEQ_mem (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BEQ r1 r2 imm)).mem = s.mem := by
  simp only [execInstrBr]; split <;> rfl
private theorem execBr_BEQ_reg (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ r1 r2 imm)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split <;> rfl
private theorem execBr_BNE_mem (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 imm)).mem = s.mem := by
  simp only [execInstrBr]; split <;> rfl
private theorem execBr_BNE_reg (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE r1 r2 imm)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split <;> rfl
private theorem execBr_BGEU_mem (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BGEU r1 r2 imm)).mem = s.mem := by
  simp only [execInstrBr]; split <;> rfl
private theorem execBr_BGEU_reg (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BGEU r1 r2 imm)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split <;> rfl
private theorem execBr_BEQ_pc_t (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1 == s.getReg r2) = true) :
    (execInstrBr s (.BEQ r1 r2 imm)).pc = s.pc + signExtend13 imm := by
  simp only [execInstrBr, h, ↓reduceIte, setPC_pc']
private theorem execBr_BEQ_pc_f (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1 == s.getReg r2) = false) :
    (execInstrBr s (.BEQ r1 r2 imm)).pc = s.pc + 4 := by
  simp only [execInstrBr, h, Bool.false_eq_true, ↓reduceIte, setPC_pc']
private theorem execBr_BNE_pc_t (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1 != s.getReg r2) = true) :
    (execInstrBr s (.BNE r1 r2 imm)).pc = s.pc + signExtend13 imm := by
  simp only [execInstrBr, h, ↓reduceIte, setPC_pc']
private theorem execBr_BNE_pc_f (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1 != s.getReg r2) = false) :
    (execInstrBr s (.BNE r1 r2 imm)).pc = s.pc + 4 := by
  simp only [execInstrBr, h, Bool.false_eq_true, ↓reduceIte, setPC_pc']
private theorem execBr_BGEU_pc_t (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1).ult (s.getReg r2) = false) :
    (execInstrBr s (.BGEU r1 r2 imm)).pc = s.pc + signExtend13 imm := by
  simp only [execInstrBr, h, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc']
private theorem execBr_BGEU_pc_f (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1).ult (s.getReg r2) = true) :
    (execInstrBr s (.BGEU r1 r2 imm)).pc = s.pc + 4 := by
  simp only [execInstrBr, h, not_true_eq_false, ↓reduceIte, setPC_pc']


theorem execute_check_empty (s : MachineState) (fuel proofBytes : Nat)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 910))
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofBytes)
    (hpb : proofBytes < 2 ^ 64) :
    (proofBytes = 0 →
      ∃ s', s'.mem = s.mem ∧
        execute (submission.image .check) (4 + fuel) s false = pure ⟨.success, s', 4, 0⟩) ∧
    (proofBytes ≠ 0 →
      ∃ s', s'.mem = s.mem ∧
        execute (submission.image .check) (5 + fuel) s false = pure ⟨.failure, s', 5, 0⟩) := by
  have hf910 : fetch (submission.image .check) s =
      some (.base (.BEQ .x17 .x0 0x1fe8#13)) :=
    check_fetch_of_chunk hasSlice_chunkBottom 39 _ s (by decide) (by decide) hpc
  have hstep1 := execute_step_base (submission.image .check) s false
    (.BEQ .x17 .x0 0x1fe8#13) hf910 rfl rfl
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = execInstrBr s (.BEQ .x17 .x0 0x1fe8#13) := ⟨_, rfl⟩
  rw [← hs1_def] at hstep1
  constructor
  · intro h0
    have hbeq : (s.getReg .x17 == s.getReg .x0) = true := by
      rw [hx17, h0, getReg_x0']; rfl
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 904) := by
      rw [hs1_def, execBr_BEQ_pc_t s .x17 .x0 0x1fe8#13 hbeq, hpc]; decide
    have hs1_mem : s1.mem = s.mem := by rw [hs1_def, execBr_BEQ_mem]
    rcases execute_check_accept s1 fuel hs1_pc with ⟨s2, hs2_mem, hacc⟩
    refine ⟨s2, hs2_mem.trans hs1_mem, ?_⟩
    have hc := exec_comp_pure 1 (3 + fuel) s s1 s2 .success 1 3 hstep1 hacc
    rw [show 1 + (3 + fuel) = 4 + fuel by omega] at hc; exact hc
  · intro hne
    have hbeq : (s.getReg .x17 == s.getReg .x0) = false := by
      rw [hx17, getReg_x0']
      apply beq_false_of_ne; intro heq
      have h := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpb, Nat.zero_mod] at h
      exact hne h
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 911) := by
      rw [hs1_def, execBr_BEQ_pc_f s .x17 .x0 0x1fe8#13 hbeq, hpc]; decide
    have hs1_mem : s1.mem = s.mem := by rw [hs1_def, execBr_BEQ_mem]
    have hf911 : fetch (submission.image .check) s1 =
        some (.base (.JAL .x0 0x1ffff0#21)) :=
      check_fetch_of_chunk hasSlice_chunkBottom 40 _ s1 (by decide) (by decide) hs1_pc
    have hstep2 := execute_step_base (submission.image .check) s1 false
      (.JAL .x0 0x1ffff0#21) hf911 rfl rfl
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.JAL .x0 0x1ffff0#21) := ⟨_, rfl⟩
    rw [← hs2_def] at hstep2
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 907) := by
      rw [hs2_def]; simp only [execInstrBr, setPC_pc', hs1_pc]; decide
    have hs2_mem : s2.mem = s.mem := by
      rw [hs2_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem', hs1_mem]
    rcases execute_check_reject s2 fuel hs2_pc with ⟨s3, hs3_mem, hrej⟩
    refine ⟨s3, hs3_mem.trans hs2_mem, ?_⟩
    have h12 : execute (submission.image .check) 2 s false = pure ⟨.unfinished, s2, 2, 0⟩ :=
      exec_comp_pure 1 1 s s1 s2 .unfinished 1 1 hstep1 hstep2
    have hc := exec_comp_pure 2 (3 + fuel) s s2 s3 .failure 2 3 h12 hrej
    rw [show 2 + (3 + fuel) = 5 + fuel by omega] at hc; exact hc

/-- Dispatch from entry `pc = 0x1000` (`0..15`). -/
theorem execute_check_entry (s : MachineState) (commitA idxA valA proofA nQ proofBytes : Nat)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 0))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 commitA)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 idxA)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 valA)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofA)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 nQ)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofBytes)
    (hnQLt : nQ < 2 ^ 64) :
    (nQ = 0 →
      ∃ s1, s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 910) ∧
        s1.mem = s.mem ∧ s1.getReg .x17 = BitVec.ofNat 64 proofBytes ∧
        execute (submission.image .check) 14 s false = pure ⟨.unfinished, s1, 14, 0⟩) ∧
    (0 < nQ → nQ < 128 →
      ∃ s1, s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 16) ∧
        s1.mem = s.mem ∧
        s1.getReg .x2  = s.getReg .x2 ∧
        s1.getReg .x26 = BitVec.ofNat 64 commitA ∧
        s1.getReg .x24 = BitVec.ofNat 64 idxA ∧
        s1.getReg .x8  = BitVec.ofNat 64 valA ∧
        s1.getReg .x25 = BitVec.ofNat 64 proofA ∧
        s1.getReg .x27 = BitVec.ofNat 64 nQ ∧
        s1.getReg .x17 = BitVec.ofNat 64 proofBytes ∧
        s1.getReg .x3  = BitVec.ofNat 64 scratchState ∧
        s1.getReg .x21 = BitVec.ofNat 64 scratchCompress ∧
        execute (submission.image .check) 16 s false = pure ⟨.unfinished, s1, 16, 0⟩) ∧
    (128 ≤ nQ →
      ∃ s1, s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 68) ∧
        s1.mem = s.mem ∧
        s1.getReg .x2  = s.getReg .x2 ∧
        s1.getReg .x26 = BitVec.ofNat 64 commitA ∧
        s1.getReg .x24 = BitVec.ofNat 64 idxA ∧
        s1.getReg .x8  = BitVec.ofNat 64 valA ∧
        s1.getReg .x25 = BitVec.ofNat 64 proofA ∧
        s1.getReg .x27 = BitVec.ofNat 64 nQ ∧
        s1.getReg .x17 = BitVec.ofNat 64 proofBytes ∧
        s1.getReg .x3  = BitVec.ofNat 64 scratchState ∧
        s1.getReg .x21 = BitVec.ofNat 64 scratchCompress ∧
        execute (submission.image .check) 16 s false = pure ⟨.unfinished, s1, 16, 0⟩) := by
  have hpro := execute_linear_block (submission.image .check) 0 prologueInstrs s false
    check_has_prologue hpc
    (by intro i hi; simp only [prologueInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [prologueInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s0, hs0_def⟩ : ∃ s0, s0 = prologueInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show prologueInstrs.length = 13 from rfl, ← hs0_def] at hpro
  have hs0_pc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 13) := by
    simp only [hs0_def, prologueInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs0_mem : s0.mem = s.mem := by
    simp only [hs0_def, prologueInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs0_x2 : s0.getReg .x2 = s.getReg .x2 := by
    simp only [hs0_def, prologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true]
  have hs0_x26 : s0.getReg .x26 = BitVec.ofNat 64 commitA := by
    simp only [hs0_def, prologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx11,
      signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq, Nat.add_zero]
  have hs0_x24 : s0.getReg .x24 = BitVec.ofNat 64 idxA := by
    simp only [hs0_def, prologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx13,
      signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq, Nat.add_zero]
  have hs0_x8 : s0.getReg .x8 = BitVec.ofNat 64 valA := by
    simp only [hs0_def, prologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx14,
      signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq, Nat.add_zero]
  have hs0_x25 : s0.getReg .x25 = BitVec.ofNat 64 proofA := by
    simp only [hs0_def, prologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx15,
      signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq, Nat.add_zero]
  have hs0_x27 : s0.getReg .x27 = BitVec.ofNat 64 nQ := by
    simp only [hs0_def, prologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx16,
      signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq, Nat.add_zero]
  have hs0_x17 : s0.getReg .x17 = BitVec.ofNat 64 proofBytes := by
    simp only [hs0_def, prologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hx17]
  have hs0_x3 : s0.getReg .x3 = BitVec.ofNat 64 scratchState := by
    simp only [hs0_def, prologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true, scratchState]
    decide
  have hs0_x21 : s0.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    simp only [hs0_def, prologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true, scratchCompress]
    decide
  have hf13 : fetch (submission.image .check) s0 = some (.base (.BEQ .x27 .x0 0xe04#13)) :=
    check_fetch_of_chunk hasSlice_chunkEntryMode0 13 _ s0 (by decide) (by decide) hs0_pc
  have h13 := execute_step_base (submission.image .check) s0 false
    (.BEQ .x27 .x0 0xe04#13) hf13 rfl rfl
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = execInstrBr s0 (.BEQ .x27 .x0 0xe04#13) := ⟨_, rfl⟩
  rw [← hs1_def] at h13
  have h014 : execute (submission.image .check) 14 s false = pure ⟨.unfinished, s1, 14, 0⟩ :=
    exec_comp_pure 13 1 s s0 s1 .unfinished 13 1 hpro h13
  -- Helper for nQ > 0 stepping through 14..15
  have hpos_step : ∀ (hpos : 0 < nQ),
      ∃ s2,
        s2.mem = s.mem ∧
        s2.getReg .x2  = s.getReg .x2 ∧
        s2.getReg .x26 = BitVec.ofNat 64 commitA ∧
        s2.getReg .x24 = BitVec.ofNat 64 idxA ∧
        s2.getReg .x8  = BitVec.ofNat 64 valA ∧
        s2.getReg .x25 = BitVec.ofNat 64 proofA ∧
        s2.getReg .x27 = BitVec.ofNat 64 nQ ∧
        s2.getReg .x17 = BitVec.ofNat 64 proofBytes ∧
        s2.getReg .x3  = BitVec.ofNat 64 scratchState ∧
        s2.getReg .x21 = BitVec.ofNat 64 scratchCompress ∧
        s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (if 128 ≤ nQ then 68 else 16)) ∧
        execute (submission.image .check) 16 s false = pure ⟨.unfinished, s2, 16, 0⟩ := by
    intro hpos
    have hne : (s0.getReg .x27 == s0.getReg .x0) = false := by
      rw [hs0_x27, getReg_x0']; apply beq_false_of_ne; intro heq
      have h := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnQLt, Nat.zero_mod] at h
      omega
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 14) := by
      rw [hs1_def, execBr_BEQ_pc_f s0 .x27 .x0 0xe04#13 hne, hs0_pc]; decide
    have hs1_regs : ∀ r, s1.getReg r = s0.getReg r := fun r => by rw [hs1_def, execBr_BEQ_reg]
    have hs1_mem : s1.mem = s.mem := by rw [hs1_def, execBr_BEQ_mem, hs0_mem]
    have hf14 : fetch (submission.image .check) s1 = some (.base (.ADDI .x6 .x0 0x80#12)) :=
      check_fetch_of_chunk hasSlice_chunkEntryMode0 14 _ s1 (by decide) (by decide) hs1_pc
    have h14 := execute_step_base _ s1 false (.ADDI .x6 .x0 0x80#12) hf14 rfl rfl
    obtain ⟨s1a, hs1a_def⟩ : ∃ s1a, s1a = execInstrBr s1 (.ADDI .x6 .x0 0x80#12) := ⟨_, rfl⟩
    rw [← hs1a_def] at h14
    have hs1a_pc : s1a.pc = BitVec.ofNat 64 (0x1000 + 4 * 15) := by
      rw [hs1a_def]; simp only [execInstrBr, setPC_pc', hs1_pc]; decide
    have hs1a_x6 : s1a.getReg .x6 = BitVec.ofNat 64 128 := by
      rw [hs1a_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
        ne_eq, reduceCtorEq, not_false_eq_true]; decide
    have hs1a_reg : ∀ r : Reg, r ≠ .x6 → s1a.getReg r = s0.getReg r := fun r hr => by
      rw [hs1a_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr, hs1_regs]
    have hs1a_mem : s1a.mem = s.mem := by
      rw [hs1a_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem', hs1_mem]
    have hf15 : fetch (submission.image .check) s1a = some (.base (.BGEU .x27 .x6 0xd4#13)) :=
      check_fetch_of_chunk hasSlice_chunkEntryMode0 15 _ s1a (by decide) (by decide) hs1a_pc
    have h15 := execute_step_base _ s1a false (.BGEU .x27 .x6 0xd4#13) hf15 rfl rfl
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1a (.BGEU .x27 .x6 0xd4#13) := ⟨_, rfl⟩
    rw [← hs2_def] at h15
    have h016 : execute (submission.image .check) 16 s false = pure ⟨.unfinished, s2, 16, 0⟩ := by
      have h015 : execute (submission.image .check) 15 s false = pure ⟨.unfinished, s1a, 15, 0⟩ :=
        exec_comp_pure 14 1 s s1 s1a .unfinished 14 1 h014 h14
      exact exec_comp_pure 15 1 s s1a s2 .unfinished 15 1 h015 h15
    have hs2_reg : ∀ r : Reg, r ≠ .x6 → s2.getReg r = s0.getReg r := fun r hr => by
      rw [hs2_def, execBr_BGEU_reg, hs1a_reg r hr]
    have hs2_mem : s2.mem = s.mem := by rw [hs2_def, execBr_BGEU_mem, hs1a_mem]
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (if 128 ≤ nQ then 68 else 16)) := by
      by_cases hge : 128 ≤ nQ
      · have hult : (s1a.getReg .x27).ult (s1a.getReg .x6) = false := by
          rw [hs1a_reg .x27 (by decide), hs0_x27, hs1a_x6]
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnQLt,
            Nat.mod_eq_of_lt (show 128 < 2 ^ 64 by omega), decide_eq_false_iff_not]
          omega
        simp only [hge, ↓reduceIte]
        rw [hs2_def, execBr_BGEU_pc_t s1a .x27 .x6 0xd4#13 hult, hs1a_pc]; decide
      · have hult : (s1a.getReg .x27).ult (s1a.getReg .x6) = true := by
          rw [hs1a_reg .x27 (by decide), hs0_x27, hs1a_x6]
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnQLt,
            Nat.mod_eq_of_lt (show 128 < 2 ^ 64 by omega), decide_eq_true_eq]
          omega
        simp only [hge, ↓reduceIte]
        rw [hs2_def, execBr_BGEU_pc_f s1a .x27 .x6 0xd4#13 hult, hs1a_pc]; decide
    exact ⟨s2, hs2_mem, by rw [hs2_reg .x2 (by decide), hs0_x2],
      by rw [hs2_reg .x26 (by decide), hs0_x26], by rw [hs2_reg .x24 (by decide), hs0_x24],
      by rw [hs2_reg .x8  (by decide), hs0_x8],  by rw [hs2_reg .x25 (by decide), hs0_x25],
      by rw [hs2_reg .x27 (by decide), hs0_x27], by rw [hs2_reg .x17 (by decide), hs0_x17],
      by rw [hs2_reg .x3  (by decide), hs0_x3],  by rw [hs2_reg .x21 (by decide), hs0_x21],
      hs2_pc, h016⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hn0
    have hbeq : (s0.getReg .x27 == s0.getReg .x0) = true := by
      rw [hs0_x27, hn0, getReg_x0']; rfl
    refine ⟨s1, ?_, ?_, ?_, h014⟩
    · rw [hs1_def, execBr_BEQ_pc_t s0 .x27 .x0 0xe04#13 hbeq, hs0_pc]; decide
    · rw [hs1_def, execBr_BEQ_mem, hs0_mem]
    · rw [hs1_def, execBr_BEQ_reg, hs0_x17]
  · intro hpos hlt
    rcases hpos_step hpos with ⟨s2, hm, h2, h26, h24, h8, h25, h27, h17, h3, h21, hpc2, hex⟩
    have hnotge : ¬ (128 ≤ nQ) := by omega
    simp only [hnotge, ↓reduceIte] at hpc2
    exact ⟨s2, hpc2, hm, h2, h26, h24, h8, h25, h27, h17, h3, h21, hex⟩
  · intro hge
    rcases hpos_step (by omega) with ⟨s2, hm, h2, h26, h24, h8, h25, h27, h17, h3, h21, hpc2, hex⟩
    simp only [hge, ↓reduceIte] at hpc2
    exact ⟨s2, hpc2, hm, h2, h26, h24, h8, h25, h27, h17, h3, h21, hex⟩

/-! ## 2. Mode 0 Length Check (`16..21`) and Header Copy (`24..36`) -/

private def m0Len3 : List Instr :=
  [ .ADDI .x6 .x0 0x0#12
  , .SLLI .x6 .x6 0xb#6
  , .ADDI .x6 .x6 0x2a0#12 ]

private theorem check_has_m0Len3 : HasSlice (submission.image .check) 16 m0Len3 :=
  check_slice_of_chunk hasSlice_chunkEntryMode0 16 (by decide) (by decide)

private theorem execute_m0_copy_loop (proofA : Nat)
    (hpA : proofA % 8 = 0) (hpB : proofA + 512 ≤ MEMORY_BYTES)
    (hdisj : scratchY0 + 512 ≤ proofA) :
    ∀ (rem k : Nat) (s : MachineState), k + rem = 16 → 0 < rem →
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 24) →
      s.getReg .x20 = BitVec.ofNat 64 k →
      s.getReg .x22 = BitVec.ofNat 64 (scratchY0 + 32 * k) →
      s.getReg .x25 = BitVec.ofNat 64 (proofA + 32 * k) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 37) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (proofA + 512) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x20 → r ≠ .x22 → r ≠ .x25 → s'.getReg r = s.getReg r) ∧
        (∀ c, k ≤ c → c < 16 → readDigest s' (scratchY0 + 32 * c) = readDigest s (proofA + 32 * c)) ∧
        (∀ w : Word, (w.toNat < scratchY0 + 32 * k ∨ scratchY0 + 512 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        execute (submission.image .check) (13 * rem) s false =
          pure ⟨.unfinished, s', 13 * rem, 0⟩ := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro k s hk16 _ hpc' hx20' hx22' hx25'
    have hcopy := execute_copyDigest_post (submission.image .check) 24 .x25 .x22 0 0
      (proofA + 32 * k) (scratchY0 + 32 * k) s
      (check_slice_of_chunk hasSlice_chunkEntryMode0 24 (by decide) (by decide))
      hpc' hx25' hx22' (by decide) (by decide)
      (by decide) (by decide)
      (by omega) (by unfold scratchY0; omega)
      (by decide) (by decide)
      (by omega) (by unfold scratchY0 MEMORY_BYTES; omega)
      (by right; left; omega)
    rcases hcopy with ⟨s1, hs1_pc, hs1_rd, hs1_reg, hs1_mem, hs1_ex⟩
    -- 32..35 linear tail
    let tail4 : List Instr :=
      [.ADDI .x25 .x25 0x20#12, .ADDI .x22 .x22 0x20#12,
       .ADDI .x20 .x20 0x1#12, .ADDI .x6 .x0 0x10#12]
    have htail4_sl : HasSlice (submission.image .check) 32 tail4 :=
      check_slice_of_chunk hasSlice_chunkEntryMode0 32 (by decide) (by decide)
    have ht4 := execute_linear_block _ 32 tail4 s1 false htail4_sl hs1_pc
      (by intro i hi; simp only [tail4, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> rfl)
      (by intro j hj; simp only [tail4, List.length_cons, List.length_nil] at hj
          interval_cases j <;> rfl)
    obtain ⟨s1a, hs1a_def⟩ : ∃ s1a, s1a = tail4.foldl execInstrBr s1 := ⟨_, rfl⟩
    rw [show tail4.length = 4 from rfl, ← hs1a_def] at ht4
    have hs1_x25 : s1.getReg .x25 = BitVec.ofNat 64 (proofA + 32 * k) := by
      rw [hs1_reg .x25 (by decide), hx25']
    have hs1_x22 : s1.getReg .x22 = BitVec.ofNat 64 (scratchY0 + 32 * k) := by
      rw [hs1_reg .x22 (by decide), hx22']
    have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 k := by
      rw [hs1_reg .x20 (by decide), hx20']
    have hs1a_pc : s1a.pc = BitVec.ofNat 64 (0x1000 + 4 * 36) := by
      simp only [hs1a_def, tail4, List.foldl, execInstrBr, setPC_pc', hs1_pc, pc_add_four]
    have hs1a_mem : s1a.mem = s1.mem := by
      simp only [hs1a_def, tail4, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs1a_x25 : s1a.getReg .x25 = BitVec.ofNat 64 (proofA + 32 * (k + 1)) := by
      simp only [hs1a_def, tail4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs1_x25,
        signExtend12_ofNat_lt 0x20 (by omega), add_ofNat_eq]
      congr 1
    have hs1a_x22 : s1a.getReg .x22 = BitVec.ofNat 64 (scratchY0 + 32 * (k + 1)) := by
      simp only [hs1a_def, tail4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs1_x22,
        signExtend12_ofNat_lt 0x20 (by omega), add_ofNat_eq]
      congr 1
    have hs1a_x20 : s1a.getReg .x20 = BitVec.ofNat 64 (k + 1) := by
      simp only [hs1a_def, tail4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs1_x20,
        signExtend12_ofNat_lt 0x1 (by omega), add_ofNat_eq]
    have hs1a_x6 : s1a.getReg .x6 = BitVec.ofNat 64 16 := by
      simp only [hs1a_def, tail4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
    have hs1a_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x20 → r ≠ .x22 → r ≠ .x25 →
        s1a.getReg r = s.getReg r := by
      intro r hr6 hr20 hr22 hr25
      have h' : s1a.getReg r = s1.getReg r := by
        simp only [hs1a_def, tail4, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
          ne_eq, hr6, hr20, hr22, hr25, not_false_eq_true]
      exact h'.trans (hs1_reg r hr6)
    -- 36: BNE x20 x6 0x1fd0#13
    have hf36 : fetch (submission.image .check) s1a = some (.base (.BNE .x20 .x6 0x1fd0#13)) :=
      check_fetch_of_chunk hasSlice_chunkEntryMode0 36 _ s1a (by decide) (by decide) hs1a_pc
    have h36 := execute_step_base _ s1a false (.BNE .x20 .x6 0x1fd0#13) hf36 rfl rfl
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1a (.BNE .x20 .x6 0x1fd0#13) := ⟨_, rfl⟩
    rw [← hs2_def] at h36
    have h12 : execute (submission.image .check) 13 s false = pure ⟨.unfinished, s2, 13, 0⟩ := by
      have ha : execute (submission.image .check) 12 s false = pure ⟨.unfinished, s1a, 12, 0⟩ :=
        exec_comp_pure 8 4 s s1 s1a .unfinished 8 4 hs1_ex ht4
      exact exec_comp_pure 12 1 s s1a s2 .unfinished 12 1 ha h36
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_def, execBr_BNE_mem, hs1a_mem]
    have hs2_reg_all : ∀ r : Reg, s2.getReg r = s1a.getReg r := fun r => by rw [hs2_def, execBr_BNE_reg]
    have hs2_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x20 → r ≠ .x22 → r ≠ .x25 →
        s2.getReg r = s.getReg r := fun r h6 h20 h22 h25 =>
      (hs2_reg_all r).trans (hs1a_reg r h6 h20 h22 h25)
    have hs2_rd_k : readDigest s2 (scratchY0 + 32 * k) = readDigest s (proofA + 32 * k) := by
      rw [readDigest_congr s2 s1 _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]
      simpa [Nat.add_zero] using hs1_rd
    have hs2_mem_out : ∀ w : Word,
        (w.toNat < scratchY0 + 32 * k ∨ scratchY0 + 32 * (k + 1) ≤ w.toNat) →
        s2.getMem w = s.getMem w := by
      intro w hw
      have h1 : s2.getMem w = s1.getMem w := by simp only [MachineState.getMem, hs2_mem]
      exact h1.trans (hs1_mem w (by simp only [Nat.add_zero]; omega))
    cases rem' with
    | zero =>
      have hk15 : k + 1 = 16 := by omega
      have hbne : (s1a.getReg .x20 != s1a.getReg .x6) = false := by
        rw [hs1a_x20, hs1a_x6, hk15]; rfl
      have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 37) := by
        rw [hs2_def, execBr_BNE_pc_f s1a .x20 .x6 0x1fd0#13 hbne, hs1a_pc]; decide
      refine ⟨s2, hs2_pc, by rw [hs2_reg_all .x25, hs1a_x25, hk15], hs2_reg, ?_, ?_, h12⟩
      · intro c hck hc16
        have hce : c = k := by omega
        subst hce; exact hs2_rd_k
      · intro w hw; exact hs2_mem_out w (by omega)
    | succ rem'' =>
      have hbne : (s1a.getReg .x20 != s1a.getReg .x6) = true := by
        rw [hs1a_x20, hs1a_x6]; apply bne_iff_ne.mpr; intro heq
        have h := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 16 < 2 ^ 64 by omega)] at h
        omega
      have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 24) := by
        rw [hs2_def, execBr_BNE_pc_t s1a .x20 .x6 0x1fd0#13 hbne, hs1a_pc]; decide
      rcases ih (k + 1) s2 (by omega) (by omega) hs2_pc
        (by rw [hs2_reg_all .x20, hs1a_x20])
        (by rw [hs2_reg_all .x22, hs1a_x22])
        (by rw [hs2_reg_all .x25, hs1a_x25]) with
        ⟨s3, hs3_pc, hs3_x25, hs3_reg, hs3_rd, hs3_mem, hs3_ex⟩
      refine ⟨s3, hs3_pc, hs3_x25, ?_, ?_, ?_, ?_⟩
      · intro r hr6 hr20 hr22 hr25
        exact (hs3_reg r hr6 hr20 hr22 hr25).trans (hs2_reg r hr6 hr20 hr22 hr25)
      · intro c hck hc16
        by_cases hck' : c = k
        · subst hck'
          have hpres : readDigest s3 (scratchY0 + 32 * c) = readDigest s2 (scratchY0 + 32 * c) :=
            readDigest_congr s3 s2 _ (fun j hj => hs3_mem _ (by
              left
              have hlt : scratchY0 + 32 * c + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega))
          exact hpres.trans hs2_rd_k
        · have hge : k + 1 ≤ c := by omega
          have hsrc : readDigest s2 (proofA + 32 * c) = readDigest s (proofA + 32 * c) :=
            readDigest_congr s2 s _ (fun j hj => hs2_mem_out _ (by
              right
              have hlt : proofA + 32 * c + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at hpB; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega))
          exact (hs3_rd c hge hc16).trans hsrc
      · intro w hw
        exact (hs3_mem w (by omega)).trans (hs2_mem_out w (by omega))
      · have hc := exec_comp_pure 13 (13 * (rem'' + 1)) s s2 s3 .unfinished 13 (13 * (rem'' + 1)) h12 hs3_ex
        rw [show 13 + 13 * (rem'' + 1) = 13 * (rem'' + 1 + 1) by omega] at hc; exact hc

/-! ## 3. Complete Mode 0 Upper Verification (`16..67`) -/

def checkMode0Steps : Nat :=
  8 + 208 + 1 + bfEncode0StepCount + 12 + cosetTreeStepCount 32 + 5 + 12 + 1

def checkMode0Cycles : Nat :=
  11 + 208 + 1 + bfEncode0StepCount + 12 + cosetTreeCycleCount 32 + 5 + 12 + 1

theorem execute_check_mode0 {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (s : MachineState) (fuel commitA idxA valA proofA nQ proofBytes : Nat)
    (hcommA : commitA % 8 = 0) (hcommB : commitA + 32 ≤ MEMORY_BYTES)
    (hcommHigh : scratchState + 0x1000 ≤ commitA)
    (hproofA : proofA % 8 = 0) (hproofB : proofA + 512 ≤ MEMORY_BYTES)
    (hproofHigh : scratchState + 0x1000 ≤ proofA)
    (hnQ : nQ < 128) (hpbLt : proofBytes < 2 ^ 64)
    (htw : HasTwiddles (submission.image .check) s)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 16))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 commitA)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 idxA)
    (hx8  : s.getReg .x8  = BitVec.ofNat 64 valA)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 proofA)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 nQ)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofBytes)
    (hx3  : s.getReg .x3  = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress) :
    let y : Fin 16 → GF256 := fun c => ⟨readDigest s (proofA + 32 * c.val)⟩
    let root : Digest := readDigest s commitA
    (proofBytes ≠ 512 + 672 * nQ →
      ∃ s' cy, cy ≤ 12 ∧
        simulateQ impl (execute (submission.image .check) (9 + fuel) s false) =
          pure ⟨.failure, s', cy, 0⟩) ∧
    (proofBytes = 512 + 672 * nQ →
      cosetTreeRoot compress 0 (by omega) (bfEncode 0 y) ≠ root →
      ∃ s' cy, cy ≤ checkMode0Cycles + 15 ∧
        simulateQ impl (execute (submission.image .check) (checkMode0Steps + 15 + fuel) s false) =
          pure ⟨.failure, s', cy, 63⟩) ∧
    (proofBytes = 512 + 672 * nQ →
      cosetTreeRoot compress 0 (by omega) (bfEncode 0 y) = root →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 871) ∧
        s'.getReg .x24 = BitVec.ofNat 64 idxA ∧
        s'.getReg .x8  = BitVec.ofNat 64 valA ∧
        s'.getReg .x25 = BitVec.ofNat 64 (proofA + 512) ∧
        s'.getReg .x27 = BitVec.ofNat 64 nQ ∧
        s'.getReg .x21 = BitVec.ofNat 64 scratchCompress ∧
        (∀ c : Fin 16, readDigest s' (scratchY0 + 32 * c.val) = (y c).bits) ∧
        (∀ w : Word, scratchState + 0x1000 ≤ w.toNat → s'.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .check) checkMode0Steps s false) =
          pure ⟨.unfinished, s', checkMode0Cycles, 63⟩) := by
  intro y root
  -- Execute 16..18 (x6 = 672), 19 (MUL x7 x27 x6), 20 (ADDI x7 x7 512)
  have hlen3 := execute_linear_block _ 16 m0Len3 s false check_has_m0Len3 hpc
    (by intro i hi; simp only [m0Len3, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro j hj; simp only [m0Len3, List.length_cons, List.length_nil] at hj
        interval_cases j <;> rfl)
  obtain ⟨sm0, hsm0_def⟩ : ∃ sm0, sm0 = m0Len3.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show m0Len3.length = 3 from rfl, ← hsm0_def] at hlen3
  have hsm0_pc : sm0.pc = BitVec.ofNat 64 (0x1000 + 4 * 19) := by
    simp only [hsm0_def, m0Len3, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hsm0_mem : sm0.mem = s.mem := by
    simp only [hsm0_def, m0Len3, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hsm0_reg : ∀ r : Reg, r ≠ .x6 → sm0.getReg r = s.getReg r := fun r h6 => by
    simp only [hsm0_def, m0Len3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h6, not_false_eq_true]
  have hsm0_x6 : sm0.getReg .x6 = BitVec.ofNat 64 672 := by
    simp only [hsm0_def, m0Len3, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  -- 19: MUL x7 x27 x6
  have hf19 : fetch (submission.image .check) sm0 = some (.base (.MUL .x7 .x27 .x6)) :=
    check_fetch_of_chunk hasSlice_chunkEntryMode0 19 _ sm0 (by decide) (by decide) hsm0_pc
  have h19 := execute_step_base _ sm0 false (.MUL .x7 .x27 .x6) hf19 rfl rfl
  obtain ⟨sm1, hsm1_def⟩ : ∃ sm1, sm1 = execInstrBr sm0 (.MUL .x7 .x27 .x6) := ⟨_, rfl⟩
  rw [← hsm1_def] at h19
  have hsm1_pc : sm1.pc = BitVec.ofNat 64 (0x1000 + 4 * 20) := by
    rw [hsm1_def]; simp only [execInstrBr, setPC_pc', hsm0_pc, pc_add_four]
  have hsm1_mem : sm1.mem = s.mem := by
    rw [hsm1_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem', hsm0_mem]
  have hsm1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → sm1.getReg r = s.getReg r := fun r h6 h7 => by
    rw [hsm1_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h7, hsm0_reg r h6]
  have hsm1_x7 : sm1.getReg .x7 = BitVec.ofNat 64 (672 * nQ) := by
    rw [hsm1_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hsm0_reg .x27 (by decide), hx27, hsm0_x6]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show nQ < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 672 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show nQ * 672 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 672 * nQ < 2 ^ 64 by omega)]
    omega
  -- 20: ADDI x7 x7 0x200#12
  have hf20 : fetch (submission.image .check) sm1 = some (.base (.ADDI .x7 .x7 0x200#12)) :=
    check_fetch_of_chunk hasSlice_chunkEntryMode0 20 _ sm1 (by decide) (by decide) hsm1_pc
  have h20 := execute_step_base _ sm1 false (.ADDI .x7 .x7 0x200#12) hf20 rfl rfl
  obtain ⟨s0a, hs0a_def⟩ : ∃ s0a, s0a = execInstrBr sm1 (.ADDI .x7 .x7 0x200#12) := ⟨_, rfl⟩
  rw [← hs0a_def] at h20
  have hs0a_pc : s0a.pc = BitVec.ofNat 64 (0x1000 + 4 * 21) := by
    rw [hs0a_def]; simp only [execInstrBr, setPC_pc', hsm1_pc, pc_add_four]
  have hs0a_mem : s0a.mem = s.mem := by
    rw [hs0a_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem', hsm1_mem]
  have hs0a_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s0a.getReg r = s.getReg r := fun r h6 h7 => by
    rw [hs0a_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h7, hsm1_reg r h6 h7]
  have hs0a_x7 : s0a.getReg .x7 = BitVec.ofNat 64 (512 + 672 * nQ) := by
    rw [hs0a_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hsm1_x7, signExtend12_ofNat_lt 0x200 (by omega),
      add_ofNat_eq]
    congr 1; omega
  have hlen5 : execute (submission.image .check) 5 s false = pure ⟨.unfinished, s0a, 8, 0⟩ := by
    have h4 : execute (submission.image .check) 4 s false = pure ⟨.unfinished, sm1, 7, 0⟩ :=
      exec_comp_pure 3 1 s sm0 sm1 .unfinished 3 4 hlen3 h19
    exact exec_comp_pure 4 1 s sm1 s0a .unfinished 7 1 h4 h20
  -- 21: BNE x7 x17 0xdd8#13
  have hf21 : fetch (submission.image .check) s0a = some (.base (.BNE .x7 .x17 0xdd8#13)) :=
    check_fetch_of_chunk hasSlice_chunkEntryMode0 21 _ s0a (by decide) (by decide) hs0a_pc
  have h21 := execute_step_base _ s0a false (.BNE .x7 .x17 0xdd8#13) hf21 rfl rfl
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = execInstrBr s0a (.BNE .x7 .x17 0xdd8#13) := ⟨_, rfl⟩
  rw [← hs1_def] at h21
  have hlen : execute (submission.image .check) 6 s false = pure ⟨.unfinished, s1, 9, 0⟩ :=
    exec_comp_pure 5 1 s s0a s1 .unfinished 8 1 hlen5 h21
  have hs1_mem : s1.mem = s.mem := by rw [hs1_def, execBr_BNE_mem, hs0a_mem]
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s1.getReg r = s.getReg r := fun r h6 h7 => by
    rw [hs1_def, execBr_BNE_reg, hs0a_reg r h6 h7]
  -- Shared setup for proofBytes = 512 + 672 * nQ reaching 55 (`cmpDigestOrReject`)
  have hreach55 : proofBytes = 512 + 672 * nQ →
      ∃ s5,
        s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 55) ∧
        s5.getReg .x22 = BitVec.ofNat 64 (scratchMT0 + 32) ∧
        s5.getReg .x26 = BitVec.ofNat 64 commitA ∧
        s5.getReg .x24 = BitVec.ofNat 64 idxA ∧
        s5.getReg .x8  = BitVec.ofNat 64 valA ∧
        s5.getReg .x25 = BitVec.ofNat 64 (proofA + 512) ∧
        s5.getReg .x27 = BitVec.ofNat 64 nQ ∧
        s5.getReg .x21 = BitVec.ofNat 64 scratchCompress ∧
        readDigest s5 (scratchMT0 + 32) = cosetTreeRoot compress 0 (by omega) (bfEncode 0 y) ∧
        readDigest s5 commitA = root ∧
        (∀ c : Fin 16, readDigest s5 (scratchY0 + 32 * c.val) = (y c).bits) ∧
        (∀ w : Word, scratchState + 0x1000 ≤ w.toNat → s5.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .check)
          (8 + 208 + 1 + bfEncode0StepCount + 12 + cosetTreeStepCount 32 + 5) s false) =
          pure ⟨.unfinished, s5,
            11 + 208 + 1 + bfEncode0StepCount + 12 + cosetTreeCycleCount 32 + 5, 63⟩ := by
    intro hpbEq
    have hbne : (s0a.getReg .x7 != s0a.getReg .x17) = false := by
      rw [hs0a_x7, hs0a_reg .x17 (by decide) (by decide), hx17, hpbEq]; exact bne_self_eq_false _
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 22) := by
      rw [hs1_def, execBr_BNE_pc_f s0a .x7 .x17 0xdd8#13 hbne, hs0a_pc]; decide
    -- 22..23: ADDI x20 x0 0; ADDI x22 x0 0x200
    let init2 : List Instr := [.ADDI .x20 .x0 0x0#12, .ADDI .x22 .x0 0x200#12]
    have h22_sl : HasSlice (submission.image .check) 22 init2 :=
      check_slice_of_chunk hasSlice_chunkEntryMode0 22 (by decide) (by decide)
    have h22 := execute_linear_block _ 22 init2 s1 false h22_sl hs1_pc
      (by intro i hi; simp only [init2, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> rfl)
      (by intro j hj; simp only [init2, List.length_cons, List.length_nil] at hj
          interval_cases j <;> rfl)
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = init2.foldl execInstrBr s1 := ⟨_, rfl⟩
    rw [show init2.length = 2 from rfl, ← hs2_def] at h22
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 24) := by
      simp only [hs2_def, init2, List.foldl, execInstrBr, setPC_pc', hs1_pc, pc_add_four]
    have hs2_x20 : s2.getReg .x20 = BitVec.ofNat 64 0 := by
      simp only [hs2_def, init2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
    have hs2_x22 : s2.getReg .x22 = BitVec.ofNat 64 (scratchY0 + 32 * 0) := by
      simp only [hs2_def, init2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true, scratchY0]; decide
    have hs2_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x22 →
        s2.getReg r = s.getReg r := fun r h6 h7 h20 h22' => by
      have h : s2.getReg r = s1.getReg r := by
        simp only [hs2_def, init2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
          ne_eq, h20, h22', not_false_eq_true]
      exact h.trans (hs1_reg r h6 h7)
    have hs2_mem : s2.mem = s.mem := by
      simp only [hs2_def, init2, List.foldl, execInstrBr, setPC_mem', setReg_mem', hs1_mem]
    have h0_24 : execute (submission.image .check) 8 s false = pure ⟨.unfinished, s2, 11, 0⟩ :=
      exec_comp_pure 6 2 s s1 s2 .unfinished 9 2 hlen h22
    -- 24..36: copy 16 cap roots to scratchY0
    have hdisjY0 : scratchY0 + 512 ≤ proofA := by unfold scratchY0; unfold scratchState at hproofHigh; omega
    rcases execute_m0_copy_loop proofA hproofA hproofB hdisjY0 16 0 s2 rfl (by omega)
      hs2_pc hs2_x20 hs2_x22
      (by rw [hs2_reg .x25 (by decide) (by decide) (by decide) (by decide), hx25]; simp) with
      ⟨s3, hs3_pc, hs3_x25, hs3_reg, hs3_rd, hs3_mem, hs3_ex⟩
    have h0_37 : execute (submission.image .check) (8 + 208) s false =
        pure ⟨.unfinished, s3, 11 + 208, 0⟩ :=
      exec_comp_pure 8 208 s s2 s3 .unfinished 11 208 h0_24 hs3_ex
    -- 37: JAL x1 -> 1018 = 931 + 87 (bfEncode0Sub), ret = 38
    have hf37 : fetch (submission.image .check) s3 = some (.base (.JAL .x1 0xf54#21)) :=
      check_fetch_of_chunk hasSlice_chunkEntryMode0 37 _ s3 (by decide) (by decide) hs3_pc
    have h37 := execute_step_base _ s3 false (.JAL .x1 0xf54#21) hf37 rfl rfl
    obtain ⟨s3a, hs3a_def⟩ : ∃ s3a, s3a = execInstrBr s3 (.JAL .x1 0xf54#21) := ⟨_, rfl⟩
    rw [← hs3a_def] at h37
    have hs3a_pc : s3a.pc = BitVec.ofNat 64 (0x1000 + 4 * (931 + 87)) := by
      rw [hs3a_def]; simp only [execInstrBr, setPC_pc', hs3_pc]; decide
    have hs3a_x1 : s3a.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 38) := by
      rw [hs3a_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
        ne_eq, reduceCtorEq, not_false_eq_true, hs3_pc, pc_add_four]
    have hs3a_mem : s3a.mem = s3.mem := by
      rw [hs3a_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem']
    have hs3a_reg : ∀ r : Reg, r ≠ .x1 → s3a.getReg r = s3.getReg r := fun r hr => by
      rw [hs3a_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
    have hs3a_tw : HasTwiddles (submission.image .check) s3a := by
      refine ⟨?_, ?_⟩
      · rw [hs3a_reg .x2 (by decide),
          hs3_reg .x2 (by decide) (by decide) (by decide) (by decide),
          hs2_reg .x2 (by decide) (by decide) (by decide) (by decide)]
        exact htw.1
      · intro k hk
        have h1 : s3a.getMem (BitVec.ofNat 64 (dataBase (submission.image .check) + 8 * k)) =
            s3.getMem (BitVec.ofNat 64 (dataBase (submission.image .check) + 8 * k)) := by
          simp only [MachineState.getMem, hs3a_mem]
        rw [h1, hs3_mem _ (by
          right
          rw [check_dataBase_eq]
          have hlt : MEMORY_BYTES - 480 + 8 * k < 2 ^ 64 := by unfold MEMORY_BYTES; omega
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          unfold scratchY0 MEMORY_BYTES; omega)]
        simp only [MachineState.getMem, hs2_mem]
        exact htw.2 k hk
    have hs3a_y0 : ∀ i (hi : i < 16), readDigest s3a (scratchY0 + 32 * i) = (y ⟨i, hi⟩).bits := by
      intro i hi
      rw [readDigest_congr s3a s3 _ (fun _ _ => by simp only [MachineState.getMem, hs3a_mem]),
        hs3_rd i (Nat.zero_le _) hi,
        readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]
    have hlib : HasVcrLibBasic (submission.image .check) 931 := check_hasVcrLibFull.toBasic
    have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
    rcases execute_bfEncode0Sub (submission.image .check) 931 38 s3a false hlib
      (by rw [check_dataBase_eq, hMB]; omega)
      (by rw [check_dataBase_eq, hMB]; omega)
      (by rw [check_dataBase_eq, hMB]; unfold scratchState; omega)
      hs3a_tw hs3a_pc hs3a_x1 (by omega)
      (by rw [hs3a_reg .x3 (by decide),
              hs3_reg .x3 (by decide) (by decide) (by decide) (by decide),
              hs2_reg .x3 (by decide) (by decide) (by decide) (by decide), hx3])
      y hs3a_y0 with
      ⟨s4, hs4_post, hs4_tw, hs4_ex⟩
    -- 38..48: set x14 = scratchC0, x15 = scratchMT0, x16 = 32
    let ctArgs : List Instr :=
      [ .ADDI .x14 .x0 0x0#12, .SLLI .x14 .x14 0xb#6, .ADDI .x14 .x14 0x1#12
      , .SLLI .x14 .x14 0xb#6, .ADDI .x14 .x14 0x0#12
      , .ADDI .x15 .x0 0x0#12, .SLLI .x15 .x15 0xb#6, .ADDI .x15 .x15 0x2#12
      , .SLLI .x15 .x15 0xb#6, .ADDI .x15 .x15 0x0#12
      , .ADDI .x16 .x0 0x20#12 ]
    have hctArgs_sl : HasSlice (submission.image .check) 38 ctArgs :=
      check_slice_of_chunk hasSlice_chunkEntryMode0 38 (by decide) (by decide)
    have hctArgs := execute_linear_block _ 38 ctArgs s4 false hctArgs_sl hs4_post.pc_eq
      (by intro i hi; simp only [ctArgs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by intro j hj; simp only [ctArgs, List.length_cons, List.length_nil] at hj
          interval_cases j <;> rfl)
    obtain ⟨s4a, hs4a_def⟩ : ∃ s4a, s4a = ctArgs.foldl execInstrBr s4 := ⟨_, rfl⟩
    rw [show ctArgs.length = 11 from rfl, ← hs4a_def] at hctArgs
    have hs4a_pc : s4a.pc = BitVec.ofNat 64 (0x1000 + 4 * 49) := by
      simp only [hs4a_def, ctArgs, List.foldl, execInstrBr, setPC_pc', hs4_post.pc_eq, pc_add_four]
    have hs4a_mem : s4a.mem = s4.mem := by
      simp only [hs4a_def, ctArgs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs4a_reg : ∀ r : Reg, r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → s4a.getReg r = s4.getReg r := by
      intro r h14 h15 h16
      simp only [hs4a_def, ctArgs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h14, h15, h16, not_false_eq_true]
    have hs4a_x14 : s4a.getReg .x14 = BitVec.ofNat 64 scratchC0 := by
      simp only [hs4a_def, ctArgs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
    have hs4a_x15 : s4a.getReg .x15 = BitVec.ofNat 64 scratchMT0 := by
      simp only [hs4a_def, ctArgs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
    have hs4a_x16 : s4a.getReg .x16 = BitVec.ofNat 64 (bfCodeLen 1) := by
      simp only [hs4a_def, ctArgs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
    -- 49: JAL x1 -> 975 = 931 + 44 (cosetTreeSub), ret = 50
    have hf49 : fetch (submission.image .check) s4a = some (.base (.JAL .x1 0xe78#21)) :=
      check_fetch_of_chunk hasSlice_chunkEntryMode0 49 _ s4a (by decide) (by decide) hs4a_pc
    have h49 := execute_step_base _ s4a false (.JAL .x1 0xe78#21) hf49 rfl rfl
    obtain ⟨s4b, hs4b_def⟩ : ∃ s4b, s4b = execInstrBr s4a (.JAL .x1 0xe78#21) := ⟨_, rfl⟩
    rw [← hs4b_def] at h49
    have hs4b_pc : s4b.pc = BitVec.ofNat 64 (0x1000 + 4 * (931 + 44)) := by
      rw [hs4b_def]; simp only [execInstrBr, setPC_pc', hs4a_pc]; decide
    have hs4b_x1 : s4b.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 50) := by
      rw [hs4b_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
        ne_eq, reduceCtorEq, not_false_eq_true, hs4a_pc, pc_add_four]
    have hs4b_mem : s4b.mem = s4.mem := by
      rw [hs4b_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem', hs4a_mem]
    have hs4b_reg : ∀ r : Reg, r ≠ .x1 → s4b.getReg r = s4a.getReg r := fun r hr => by
      rw [hs4b_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
    -- cosetTreeSub (j=0, m=32, 63 calls)
    rcases sim_execute_cosetTreeSub impl compress hcomp (submission.image .check) 931
      scratchC0 scratchMT0 0 50 (by omega) (bfEncode 0 y) s4b hlib hs4b_pc hs4b_x1 (by omega)
      (by rw [hs4b_reg .x14 (by decide), hs4a_x14])
      (by rw [hs4b_reg .x15 (by decide), hs4a_x15])
      (by rw [hs4b_reg .x16 (by decide), hs4a_x16])
      (by rw [hs4b_reg .x21 (by decide), hs4a_reg .x21 (by decide) (by decide) (by decide),
              hs4_post.reg_pres .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs3a_reg .x21 (by decide),
              hs3_reg .x21 (by decide) (by decide) (by decide) (by decide),
              hs2_reg .x21 (by decide) (by decide) (by decide) (by decide), hx21])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun i hi => by
        rw [readDigest_congr s4b s4 _ (fun _ _ => by simp only [MachineState.getMem, hs4b_mem])]
        exact hs4_post.code_eq i hi) with
      ⟨s4c, hs4c_pc, hs4c_mt, hs4c_reg, hs4c_mem, hs4c_ex⟩
    -- 50..54: li x22 (scratchMT0 + 32)
    let li22 : List Instr :=
      [ .ADDI .x22 .x0 0x0#12, .SLLI .x22 .x22 0xb#6, .ADDI .x22 .x22 0x2#12
      , .SLLI .x22 .x22 0xb#6, .ADDI .x22 .x22 0x20#12 ]
    have h50_sl : HasSlice (submission.image .check) 50 li22 :=
      check_slice_of_chunk hasSlice_chunkEntryMode0 50 (by decide) (by decide)
    have h50 := execute_linear_block _ 50 li22 s4c false h50_sl hs4c_pc
      (by intro i hi; simp only [li22, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by intro j hj; simp only [li22, List.length_cons, List.length_nil] at hj
          interval_cases j <;> rfl)
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = li22.foldl execInstrBr s4c := ⟨_, rfl⟩
    rw [show li22.length = 5 from rfl, ← hs5_def] at h50
    have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 55) := by
      simp only [hs5_def, li22, List.foldl, execInstrBr, setPC_pc', hs4c_pc, pc_add_four]
    have hs5_x22 : s5.getReg .x22 = BitVec.ofNat 64 (scratchMT0 + 32) := by
      simp only [hs5_def, li22, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true, scratchMT0]; decide
    have hs5_mem : s5.mem = s4c.mem := by
      simp only [hs5_def, li22, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs5_reg_ne22 : ∀ r : Reg, r ≠ .x22 → s5.getReg r = s4c.getReg r := fun r hr => by
      simp only [hs5_def, li22, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, hr, not_false_eq_true]
    have hreg_s5 : ∀ r : Reg, r = .x26 ∨ r = .x24 ∨ r = .x8 ∨ r = .x27 ∨ r = .x21 →
        s5.getReg r = s.getReg r := by
      intro r hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      · rw [hs5_reg_ne22 _ (by decide),
          hs4c_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4b_reg _ (by decide), hs4a_reg _ (by decide) (by decide) (by decide),
          hs4_post.reg_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide),
          hs3a_reg _ (by decide),
          hs3_reg _ (by decide) (by decide) (by decide) (by decide),
          hs2_reg _ (by decide) (by decide) (by decide) (by decide)]
    have hs5_x25 : s5.getReg .x25 = BitVec.ofNat 64 (proofA + 512) := by
      rw [hs5_reg_ne22 .x25 (by decide),
        hs4c_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        hs4b_reg .x25 (by decide), hs4a_reg .x25 (by decide) (by decide) (by decide),
        hs4_post.reg_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        hs3a_reg .x25 (by decide), hs3_x25]
    -- High memory preservation (scratchState + 0x1000 ≤ w)
    have hs5_high : ∀ w : Word, scratchState + 0x1000 ≤ w.toNat → s5.getMem w = s.getMem w := by
      intro w hwLo
      have h1 : s5.getMem w = s4c.getMem w := by simp only [MachineState.getMem, hs5_mem]
      have h2 : s4c.getMem w = s4b.getMem w :=
        hs4c_mem w
          (by right; unfold scratchCompress; unfold scratchState at hwLo; omega)
          (by right; unfold scratchMT0 bfCodeLen; unfold scratchState at hwLo; omega)
      have h3 : s4b.getMem w = s4.getMem w := by simp only [MachineState.getMem, hs4b_mem]
      have h4 : s4.getMem w = s3a.getMem w :=
        hs4_post.mem_pres w (by
          intro hwr; unfold BfEncode0Writable at hwr
          rcases hwr with h | h | h | h | h
          · unfold scratchC0 at h; unfold scratchState at hwLo; omega
          · unfold scratchState offTmpA at h; unfold scratchState at hwLo; omega
          · have ht := congrArg BitVec.toNat h
            have hlt : scratchState + offSavedRA < 2 ^ 64 := by unfold scratchState offSavedRA; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
            unfold offSavedRA at ht; omega
          · have ht := congrArg BitVec.toNat h
            have hlt : scratchState + offSavedL < 2 ^ 64 := by unfold scratchState offSavedL; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
            unfold offSavedL at ht; omega
          · have ht := congrArg BitVec.toNat h
            have hlt : scratchState + offSavedR < 2 ^ 64 := by unfold scratchState offSavedR; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
            unfold offSavedR at ht; omega)
      have h5 : s3a.getMem w = s3.getMem w := by simp only [MachineState.getMem, hs3a_mem]
      have h6 : s3.getMem w = s2.getMem w :=
        hs3_mem w (by right; unfold scratchY0; unfold scratchState at hwLo; omega)
      have h7 : s2.getMem w = s.getMem w := by simp only [MachineState.getMem, hs2_mem]
      rw [h1, h2, h3, h4, h5, h6, h7]
    -- `scratchY0` preserved
    have hs5_y0 : ∀ c : Fin 16, readDigest s5 (scratchY0 + 32 * c.val) = (y c).bits := by
      intro c
      have hpres : readDigest s5 (scratchY0 + 32 * c.val) = readDigest s3a (scratchY0 + 32 * c.val) := by
        apply readDigest_congr
        intro j hj
        let w : Word := BitVec.ofNat 64 (scratchY0 + 32 * c.val + 8 * j)
        have hlt : scratchY0 + 32 * c.val + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
        have hwn : w.toNat = scratchY0 + 32 * c.val + 8 * j := by
          simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        have h1 : s5.getMem w = s4c.getMem w := by simp only [MachineState.getMem, hs5_mem]
        have h2 : s4c.getMem w = s4b.getMem w :=
          hs4c_mem w (by right; rw [hwn]; unfold scratchCompress scratchY0; omega)
            (by left; rw [hwn]; unfold scratchMT0 scratchY0; omega)
        have h3 : s4b.getMem w = s4.getMem w := by simp only [MachineState.getMem, hs4b_mem]
        have h4 : s4.getMem w = s3a.getMem w :=
          hs4_post.mem_pres w (by
            intro hwr; unfold BfEncode0Writable at hwr
            rcases hwr with h | h | h | h | h
            · rw [hwn] at h; unfold scratchC0 scratchY0 at h; omega
            · rw [hwn] at h; unfold scratchState offTmpA scratchY0 at h; omega
            · have ht := congrArg BitVec.toNat h; rw [hwn] at ht
              have hlt2 : scratchState + offSavedRA < 2 ^ 64 := by unfold scratchState offSavedRA; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2] at ht
              unfold scratchState offSavedRA scratchY0 at ht; omega
            · have ht := congrArg BitVec.toNat h; rw [hwn] at ht
              have hlt2 : scratchState + offSavedL < 2 ^ 64 := by unfold scratchState offSavedL; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2] at ht
              unfold scratchState offSavedL scratchY0 at ht; omega
            · have ht := congrArg BitVec.toNat h; rw [hwn] at ht
              have hlt2 : scratchState + offSavedR < 2 ^ 64 := by unfold scratchState offSavedR; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2] at ht
              unfold scratchState offSavedR scratchY0 at ht; omega)
        exact h1.trans (h2.trans (h3.trans h4))
      exact hpres.trans (hs3a_y0 c.val c.isLt)
    -- `readDigest s5 (scratchMT0 + 32) = cosetTreeRoot compress 0 _ (bfEncode 0 y)`
    have hs5_root_eq :
        readDigest s5 (scratchMT0 + 32) = cosetTreeRoot compress 0 (by omega) (bfEncode 0 y) := by
      rw [readDigest_congr s5 s4c _ (fun _ _ => by simp only [MachineState.getMem, hs5_mem])]
      have hmt := hs4c_mt 1 (by decide) (by decide)
      exact hmt
    have hs5_comm : readDigest s5 commitA = root := by
      apply readDigest_congr
      intro j hj
      have hlt : commitA + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at hcommB; omega
      have hwn : (BitVec.ofNat 64 (commitA + 8 * j)).toNat = commitA + 8 * j := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hge : scratchState + 0x1000 ≤ commitA + 8 * j :=
        Nat.le_trans hcommHigh (Nat.le_add_right commitA (8 * j))
      exact hs5_high _ (by rw [hwn]; exact hge)
    -- Compose execution 16..55
    have hsim1 : simulateQ impl (execute (submission.image .check)
        (8 + 208 + 1 + bfEncode0StepCount + 12) s false) =
        pure ⟨.unfinished, s4b, 11 + 208 + 1 + bfEncode0StepCount + 12, 0⟩ := by
      have ha : execute (submission.image .check) (8 + 208 + 1) s false =
          pure ⟨.unfinished, s3a, 11 + 208 + 1, 0⟩ :=
        exec_comp_pure (8 + 208) 1 s s3 s3a .unfinished (11 + 208) 1 h0_37 h37
      have hb : execute (submission.image .check) (8 + 208 + 1 + bfEncode0StepCount) s false =
          pure ⟨.unfinished, s4, 11 + 208 + 1 + bfEncode0StepCount, 0⟩ :=
        exec_comp_pure (8 + 208 + 1) bfEncode0StepCount s s3a s4 .unfinished (11 + 208 + 1) bfEncode0StepCount ha hs4_ex
      have hc : execute (submission.image .check) (8 + 208 + 1 + bfEncode0StepCount + 11) s false =
          pure ⟨.unfinished, s4a, 11 + 208 + 1 + bfEncode0StepCount + 11, 0⟩ :=
        exec_comp_pure _ 11 s s4 s4a .unfinished _ 11 hb hctArgs
      have hd : execute (submission.image .check) (8 + 208 + 1 + bfEncode0StepCount + 12) s false =
          pure ⟨.unfinished, s4b, 11 + 208 + 1 + bfEncode0StepCount + 12, 0⟩ := by
        have h' := exec_comp_pure (8 + 208 + 1 + bfEncode0StepCount + 11) 1 s s4a s4b .unfinished
          (11 + 208 + 1 + bfEncode0StepCount + 11) 1 hc h49
        rw [show 8 + 208 + 1 + bfEncode0StepCount + 11 + 1 = 8 + 208 + 1 + bfEncode0StepCount + 12 by omega,
            show 11 + 208 + 1 + bfEncode0StepCount + 11 + 1 = 11 + 208 + 1 + bfEncode0StepCount + 12 by omega] at h'
        exact h'
      rw [hd]; simp only [simulateQ_pure]
    have hsim2 : simulateQ impl (execute (submission.image .check)
        (8 + 208 + 1 + bfEncode0StepCount + 12 + cosetTreeStepCount 32) s false) =
        pure ⟨.unfinished, s4c,
          11 + 208 + 1 + bfEncode0StepCount + 12 + cosetTreeCycleCount 32, 63⟩ := by
      rw [sim_execute_compose impl _ _ _ _ _ _ _ hsim1]
      have h32 : (32 : Nat) = bfCodeLen (0 + 1) := by decide
      rw [h32, hs4c_ex]
      simp only [map_pure, Execution.charge, Nat.zero_add]
      rfl
    have hsim3 : simulateQ impl (execute (submission.image .check)
        (8 + 208 + 1 + bfEncode0StepCount + 12 + cosetTreeStepCount 32 + 5) s false) =
        pure ⟨.unfinished, s5,
          11 + 208 + 1 + bfEncode0StepCount + 12 + cosetTreeCycleCount 32 + 5, 63⟩ := by
      rw [sim_execute_compose impl _ _ _ _ _ _ _ hsim2]
      have h50' : simulateQ impl (execute (submission.image .check) 5 s4c false) =
          pure ⟨.unfinished, s5, 5, 0⟩ := by rw [h50]; simp only [simulateQ_pure]
      rw [h50']; simp only [map_pure, Execution.charge, Nat.add_zero]
    exact ⟨s5, hs5_pc, hs5_x22, by rw [hreg_s5 .x26 (by simp), hx26],
      by rw [hreg_s5 .x24 (by simp), hx24], by rw [hreg_s5 .x8 (by simp), hx8],
      hs5_x25, by rw [hreg_s5 .x27 (by simp), hx27],
      by rw [hreg_s5 .x21 (by simp), hx21], hs5_root_eq, hs5_comm, hs5_y0, hs5_high, hsim3⟩
  -- Wait: `hs5_comm` above needs `commitA + 32 ≤ MEMORY_BYTES - 480` ONLY because we added `w < MEMORY_BYTES - 480` to `hs5_high`, which wasn't even used in `hs5_high`!
  -- Actually let's check the 3 branches!
  refine ⟨?_, ?_, ?_⟩
  · -- Branch 1: proofBytes ≠ 512 + 672 * nQ → reject
    intro hne
    have hbne : (s0a.getReg .x7 != s0a.getReg .x17) = true := by
      rw [hs0a_x7, hs0a_reg .x17 (by decide) (by decide), hx17]
      apply bne_iff_ne.mpr; intro heq
      have h := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 512 + 672 * nQ < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt hpbLt] at h
      exact hne h.symm
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 907) := by
      rw [hs1_def, execBr_BNE_pc_t s0a .x7 .x17 0xdd8#13 hbne, hs0a_pc]; decide
    rcases execute_check_reject s1 fuel hs1_pc with ⟨s2, _, hrej⟩
    refine ⟨s2, 12, le_refl 12, ?_⟩
    have hc := exec_comp_pure 6 (3 + fuel) s s1 s2 .failure 9 3 hlen hrej
    rw [show 6 + (3 + fuel) = 9 + fuel by omega] at hc
    rw [hc]; simp only [simulateQ_pure]
  · -- Branch 2: length ok, root mismatch → reject
    intro hpbEq hneq
    rcases hreach55 hpbEq with
      ⟨s5, hs5_pc, hs5_x22, hs5_x26, _, _, _, _, _, hs5_root, hs5_comm, _, _, hsim5⟩
    let imms : Fin 4 → BitVec 13 := ![0xd48#13, 0xd3c#13, 0xd30#13, 0xd24#13]
    have hcmp := execute_check_cmpDigest 55 .x22 .x26 0 0 (scratchMT0 + 32) commitA imms s5 fuel
      (check_slice_of_chunk hasSlice_chunkEntryMode0 55 (by decide) (by decide))
      hs5_pc hs5_x22 hs5_x26 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by unfold scratchMT0; decide) (by omega)
      (by decide) (by decide) (by unfold scratchMT0 MEMORY_BYTES; omega) (by omega)
      (by intro k; fin_cases k <;> decide)
    have hne_rd : readDigest s5 (scratchMT0 + 32 + 0) ≠ readDigest s5 (commitA + 0) := by
      simpa [Nat.add_zero, hs5_root, hs5_comm] using hneq
    rcases hcmp.2 hne_rd with ⟨s6, cy6, hcy6, hex6⟩
    have hsim6 : simulateQ impl (execute (submission.image .check) (15 + fuel) s5 false) =
        pure ⟨.failure, s6, cy6, 0⟩ := by rw [hex6]; simp only [simulateQ_pure]
    have htot := sim_execute_compose_fail impl _ _ (15 + fuel) s s5 s6 _ cy6 63 0 hsim5 hsim6
    have hfuel_eq :
        8 + 208 + 1 + bfEncode0StepCount + 12 + cosetTreeStepCount 32 + 5 + (15 + fuel) + 13 =
        checkMode0Steps + 15 + fuel := by
      unfold checkMode0Steps; omega
    have htot2 := sim_execute_done_add impl _ _ 13 s s6 .failure _ _ (by decide) htot
    rw [hfuel_eq] at htot2
    refine ⟨s6, _, ?_, htot2⟩
    unfold checkMode0Cycles
    omega
  · -- Branch 3: length ok, root matches → reaches `check-bottom` (871)
    intro hpbEq heq
    rcases hreach55 hpbEq with
      ⟨s5, hs5_pc, hs5_x22, hs5_x26, hs5_x24, hs5_x8, hs5_x25, hs5_x27, hs5_x21,
       hs5_root, hs5_comm, hs5_y0, hs5_high, hsim5⟩
    let imms : Fin 4 → BitVec 13 := ![0xd48#13, 0xd3c#13, 0xd30#13, 0xd24#13]
    have hcmp := execute_check_cmpDigest 55 .x22 .x26 0 0 (scratchMT0 + 32) commitA imms s5 0
      (check_slice_of_chunk hasSlice_chunkEntryMode0 55 (by decide) (by decide))
      hs5_pc hs5_x22 hs5_x26 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by unfold scratchMT0; decide) (by omega)
      (by decide) (by decide) (by unfold scratchMT0 MEMORY_BYTES; omega) (by omega)
      (by intro k; fin_cases k <;> decide)
    have heq_rd : readDigest s5 (scratchMT0 + 32 + 0) = readDigest s5 (commitA + 0) := by
      simpa [Nat.add_zero, hs5_root, hs5_comm] using heq
    rcases hcmp.1 heq_rd with ⟨s6, hs6_pc, hs6_mem, hs6_reg, hs6_ex⟩
    have hf67 : fetch (submission.image .check) s6 = some (.base (.JAL .x0 0xc90#21)) :=
      check_fetch_of_chunk hasSlice_chunkEntryMode0 67 _ s6 (by decide) (by decide) hs6_pc
    have h67 := execute_step_base _ s6 false (.JAL .x0 0xc90#21) hf67 rfl rfl
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = execInstrBr s6 (.JAL .x0 0xc90#21) := ⟨_, rfl⟩
    rw [← hs7_def] at h67
    have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * 871) := by
      rw [hs7_def]; simp only [execInstrBr, setPC_pc', hs6_pc]; decide
    have hs7_mem : s7.mem = s5.mem := by
      rw [hs7_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem', hs6_mem]
    have hs7_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s7.getReg r = s5.getReg r := fun r h6 h7 => by
      have h1 : s7.getReg r = s6.getReg r := by
        rw [hs7_def]; simp only [execInstrBr, getReg_setPC']
        cases r <;> simp [MachineState.setReg, MachineState.getReg]
      exact h1.trans (hs6_reg r h6 h7)
    have hsim67 : simulateQ impl (execute (submission.image .check) 13 s5 false) =
        pure ⟨.unfinished, s7, 13, 0⟩ := by
      have hc := exec_comp_pure 12 1 s5 s6 s7 .unfinished 12 1 hs6_ex h67
      rw [hc]; simp only [simulateQ_pure]
    have hsimAll : simulateQ impl (execute (submission.image .check) checkMode0Steps s false) =
        pure ⟨.unfinished, s7, checkMode0Cycles, 63⟩ := by
      unfold checkMode0Steps checkMode0Cycles
      rw [show 8 + 208 + 1 + bfEncode0StepCount + 12 + cosetTreeStepCount 32 + 5 + 12 + 1 =
            (8 + 208 + 1 + bfEncode0StepCount + 12 + cosetTreeStepCount 32 + 5) + 13 by omega]
      rw [sim_execute_compose impl _ _ 13 s s5 _ 63 hsim5, hsim67]
      simp only [map_pure, Execution.charge, Nat.add_zero]
    refine ⟨s7, hs7_pc,
      by rw [hs7_reg .x24 (by decide) (by decide), hs5_x24],
      by rw [hs7_reg .x8  (by decide) (by decide), hs5_x8],
      by rw [hs7_reg .x25 (by decide) (by decide), hs5_x25],
      by rw [hs7_reg .x27 (by decide) (by decide), hs5_x27],
      by rw [hs7_reg .x21 (by decide) (by decide), hs5_x21],
      fun c => by
        rw [readDigest_congr s7 s5 _ (fun _ _ => by simp only [MachineState.getMem, hs7_mem])]
        exact hs5_y0 c,
      fun w hwLo => by
        rw [show s7.getMem w = s5.getMem w from by simp only [MachineState.getMem, hs7_mem]]
        exact hs5_high w hwLo,
      hsimAll⟩

end CommitGolfCandidate.CheckMode0
