import CommitGolfCandidate.OpeningChunks
import CommitGolfCandidate.Rv64Helpers
import CommitGolfCandidate.VcrSubGfMul

/-! # Mode 1 Setup Phase 5: Randomizer Weights `W0` & Round State Initialization (`205 → 255`)

Executes `[205..254]` of `openingCode 24`:
1. Writes `1 : GF256` to `scratchState + offTmpD (0x1e0)` and sets `x20 = 0`.
2. Loops `cap = 0..15`: if `mask[cap] = 1`, copies `offTmpD` (`gamma ^ k`) to `scratchW0 + 32 * cap`,
   then multiplies `offTmpD := offTmpD * gamma` via `gfMulSub` (`JAL x1 -> 861`).
   Since `scratchW0` starts zeroed, afterwards `scratchW0[b] = rdxWeight claims gamma b` (by `rdxWeight_eq_capsBefore`).
3. Initializes round loop state in `scratchState`:
   `offSavedRound = 0`, `offSavedHalfMsg = 8`, `offSavedHalfCode = 32`,
   `offSavedCodeCur = 2048`, `offSavedCodeNext = 6144`, `offSavedMTNext = 7168`.

Total: `om1W0InitSteps t = 141 + (14 + gfMulStepCount) * t` steps/cycles, `0` oracle calls. -/

namespace CommitGolfCandidate.OpeningSetupWeight

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.CanopySumcheck
open CommitGolfCandidate.CanopyVCRSpec CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubGfMul CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.Rv64Helpers CommitGolfCandidate.OpeningChunks

private theorem capsBefore_length_le_capsOf (p : Fin 16 → Bool) :
    ∀ k, k ≤ 16 → (capsBefore p k).length ≤ (capsOf p).length := by
  intro k hk
  have h : ∀ d, d ≤ 16 → (capsBefore p (16 - d)).length ≤ (capsOf p).length := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.sub_zero, capsBefore_16]
    | succ d' ih =>
      intro hd
      have h1 := capsBefore_length_succ p (16 - (d' + 1)) (by omega)
      have h2 : 16 - (d' + 1) + 1 = 16 - d' := by omega
      rw [h2] at h1
      have h3 := ih (by omega)
      split_ifs at h1 <;> omega
  have heq : 16 - (16 - k) = k := by omega
  rw [← heq]; exact h (16 - k) (by omega)

private def om1W0PreInstrs : List Instr :=
  [.ADDI .x6 .x0 0x001#12, .SD .x3 .x6 0x1e0#12, .SD .x3 .x0 0x1e8#12,
   .SD .x3 .x0 0x1f0#12, .SD .x3 .x0 0x1f8#12, .ADDI .x20 .x0 0x000#12]

private def om1W0BitInstrs : List Instr :=
  [.LD .x6 .x3 0x308#12, .SRL .x6 .x6 .x20, .ANDI .x6 .x6 0x001#12]

private def om1W0AddrInstrs : List Instr :=
  [.SLLI .x6 .x20 0x05#6, .ADDI .x22 .x6 0x400#12]

private def om1W0MulArgsInstrs : List Instr :=
  [.ADDI .x10 .x3 0x1e0#12, .ADDI .x11 .x3 0x020#12, .ADDI .x12 .x3 0x1e0#12]

private def om1W0EndInstrs : List Instr :=
  [.ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x010#12]

private def om1RoundInitAInstrs : List Instr :=
  [.SD .x3 .x0 0x320#12, .ADDI .x6 .x0 0x008#12, .SD .x3 .x6 0x358#12,
   .ADDI .x6 .x0 0x020#12, .SD .x3 .x6 0x360#12]

private theorem se13_om1W0Skip : signExtend13 0x003c#13 = BitVec.ofNat 64 (4 * 15) := by decide
private theorem se13_om1W0Back : signExtend13 0x1fb0#13 = -BitVec.ofNat 64 (4 * 20) := by decide
private theorem se21_om1W0Mul : signExtend21 0x0009e4#21 = BitVec.ofNat 64 (4 * 633) := by decide

private theorem w0_imm_2048 :
    (((BitVec.ofNat 64 0 <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 1)
      <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 0 = BitVec.ofNat 64 2048 := by decide
private theorem w0_imm_6144 :
    (((BitVec.ofNat 64 0 <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 3)
      <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 0 = BitVec.ofNat 64 6144 := by decide
private theorem w0_imm_7168 :
    (((BitVec.ofNat 64 0 <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 3)
      <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 0x400 = BitVec.ofNat 64 7168 := by decide

private theorem execute_om1W0End (cap : Nat) (hcap : cap < 16) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 229))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 cap) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if cap + 1 = 16 then 232 else 211)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x20 = BitVec.ofNat 64 (cap + 1) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s'.getReg r = s.getReg r) ∧
      execute (submission.image .opening) 3 s false = pure ⟨.unfinished, s', 3, 0⟩ := by
  have hsl : HasSlice (submission.image .opening) 229 om1W0EndInstrs :=
    slice_of_chunk hasSlice_chunkWeight 24 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) 229 om1W0EndInstrs s false
    hsl hpc
    (by intro i hi; simp only [om1W0EndInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1W0EndInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = om1W0EndInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show om1W0EndInstrs.length = 2 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 231) := by
    simp only [hs1_def, om1W0EndInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, om1W0EndInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s1.getReg r = s.getReg r := by
    intro r h6 h20
    simp only [hs1_def, om1W0EndInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h20, not_false_eq_true]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 (cap + 1) := by
    simp only [hs1_def, om1W0EndInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
      hx20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 16 := by
    simp only [hs1_def, om1W0EndInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 16 (by omega), BitVec.zero_add]
  have hbne_f : fetch (submission.image .opening) s1 = some (.base (.BNE .x20 .x6 0x1fb0#13)) :=
    fetch_of_chunk hasSlice_chunkWeight 26 _ s1 (by decide) (by decide) hs1_pc
  have h2 := execute_step_base (submission.image .opening) s1 false (.BNE .x20 .x6 0x1fb0#13) hbne_f rfl rfl
  refine ⟨execInstrBr s1 (.BNE .x20 .x6 0x1fb0#13), ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hlast : cap + 1 = 16
    · have hne : (s1.getReg .x20 != s1.getReg .x6) = false := by rw [hs1_x20, hs1_x6, hlast]; decide
      simp only [execInstrBr, hne, Bool.false_eq_true, ↓reduceIte, setPC_pc', hs1_pc, pc_add_four, hlast]
    · have hne : (s1.getReg .x20 != s1.getReg .x6) = true := by
        rw [hs1_x20, hs1_x6, bne_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cap + 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show (16 : Nat) < 2 ^ 64 by omega)] at this
        omega
      simp only [execInstrBr, hne, ↓reduceIte, setPC_pc', hs1_pc, se13_om1W0Back,
        pc_sub_delta 231 20 (by omega), hlast]
  · rw [execInstrBr_br_mem _ _ (Or.inl ⟨_, _, _, rfl⟩), hs1_mem]
  · rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩), hs1_x20]
  · intro r h6 h20; rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩), hs1_reg r h6 h20]
  · rw [show (3 : Nat) = 2 + 1 from rfl, execute_compose_pure h1, h2]
    simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

private theorem execute_om1W0Iter (p : Fin 16 → Bool) (mask : Nat) (hmaskLt : mask < 2 ^ 16)
    (hmaskBit : ∀ v : Fin 16, (mask / 2 ^ v.val) &&& 1 = if p v then 1 else 0)
    (gamma : GF256) (cap : Nat) (hcap : cap < 16) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 211))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 cap)
    (hmaskM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 mask)
    (hgamM : readDigest s (scratchState + offGamma) = gamma.bits)
    (hpowM : readDigest s (scratchState + offTmpD) = (gamma ^ (capsBefore p cap).length).bits)
    (hw0Zero : readDigest s (scratchW0 + 32 * cap) = (0 : GF256).bits) :
    let hit := p ⟨cap, hcap⟩
    let steps := if hit then 21 + gfMulStepCount else 7
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if cap + 1 = 16 then 232 else 211)) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (cap + 1) ∧
      readDigest s' (scratchState + offTmpD) = (gamma ^ (capsBefore p (cap + 1)).length).bits ∧
      readDigest s' (scratchW0 + 32 * cap) =
        (if hit then gamma ^ (capsBefore p cap).length else 0).bits ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
        r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x20 → r ≠ .x22 →
        r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchW0 + 32 * cap ∨ scratchW0 + 32 * cap + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpD ∨ scratchState + offTmpD + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) steps s false = pure ⟨.unfinished, s', steps, 0⟩ := by
  intro hit steps
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hslBit : HasSlice (submission.image .opening) 211 om1W0BitInstrs :=
    slice_of_chunk hasSlice_chunkWeight 6 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) 211 om1W0BitInstrs s false
    hslBit hpc
    (by intro i hi; simp only [om1W0BitInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1W0BitInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, om1W0BitInstrs,
            memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x308 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = om1W0BitInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show om1W0BitInstrs.length = 3 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 214) := by
    simp only [hs1_def, om1W0BitInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, om1W0BitInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → s1.getReg r = s.getReg r := by
    intro r h6
    simp only [hs1_def, om1W0BitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, not_false_eq_true]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 (if hit then 1 else 0) := by
    simp only [hs1_def, om1W0BitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, hx20, signExtend12_ofNat_lt 0x308 (by omega), signExtend12_ofNat_lt 1 (by omega),
      add_ofNat_eq]
    rw [show (0x308 : Nat) = offSavedMask from rfl, hmaskM,
        bv_ushr_reg mask cap (by omega) (by omega),
        bv_and_one _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    exact congrArg (BitVec.ofNat 64) (hmaskBit ⟨cap, hcap⟩)
  have hbeq_f : fetch (submission.image .opening) s1 = some (.base (.BEQ .x6 .x0 0x003c#13)) :=
    fetch_of_chunk hasSlice_chunkWeight 9 _ s1 (by decide) (by decide) hs1_pc
  have h2 := execute_step_base (submission.image .opening) s1 false (.BEQ .x6 .x0 0x003c#13) hbeq_f rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BEQ .x6 .x0 0x003c#13) := ⟨_, rfl⟩
  rw [← hs2_def] at h2
  have hs2_mem : s2.mem = s.mem := by
    rw [hs2_def, execInstrBr_br_mem _ _ (Or.inr ⟨_, _, _, rfl⟩), hs1_mem]
  have hs2_reg : ∀ r : Reg, r ≠ .x6 → s2.getReg r = s.getReg r := by
    intro r h6; rw [hs2_def, execInstrBr_br_getReg _ _ _ (Or.inr ⟨_, _, _, rfl⟩), hs1_reg r h6]
  cases hhit : p ⟨cap, hcap⟩
  · have hst : steps = 7 := by simp [steps, hit, hhit]
    have hlen_succ : (capsBefore p (cap + 1)).length = (capsBefore p cap).length := by
      rw [capsBefore_succ p cap hcap, hhit]; simp
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 229) := by
      rw [hs2_def]; simp only [execInstrBr, hs1_x6, hit, hhit, Bool.false_eq_true, ↓reduceIte,
        getReg_x0', hs1_pc, show (BitVec.ofNat 64 0 == 0#64) = true by decide, setPC_pc',
        se13_om1W0Skip, add_ofNat_eq]
    rcases execute_om1W0End cap hcap s2 hs2_pc (by rw [hs2_reg .x20 (by decide), hx20]) with
      ⟨s3, hs3_pc, hs3_mem, hs3_x20, hs3_reg, hs3_ex⟩
    refine ⟨s3, hs3_pc, hs3_x20, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen_succ, readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem, hs2_mem])]
      exact hpowM
    · simp only [hit, hhit, Bool.false_eq_true, ↓reduceIte]
      rw [readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem, hs2_mem])]
      exact hw0Zero
    · intro r _ _ h6 _ _ _ _ _ _ _ _ _ h20 _ _ _ _ _
      rw [hs3_reg r h6 h20, hs2_reg r h6]
    · intro w _ _; simp only [MachineState.getMem, hs3_mem, hs2_mem]
    · rw [hst, show (7 : Nat) = 3 + (1 + 3) from rfl,
          execute_compose_pure h1, execute_compose_pure h2, hs3_ex]
      simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]
  · have hst : steps = 21 + gfMulStepCount := by simp [steps, hit, hhit]
    have hlen_succ : (capsBefore p (cap + 1)).length = (capsBefore p cap).length + 1 := by
      rw [capsBefore_succ p cap hcap, hhit]; simp
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 215) := by
      rw [hs2_def]; simp only [execInstrBr, hs1_x6, hit, hhit, ↓reduceIte, getReg_x0', hs1_pc,
        show (BitVec.ofNat 64 1 == 0#64) = false by decide, Bool.false_eq_true, setPC_pc', pc_add_four]
    -- [215..216]: x22 = scratchW0 + 32 * cap
    have hslAddr : HasSlice (submission.image .opening) 215 om1W0AddrInstrs :=
      slice_of_chunk hasSlice_chunkWeight 10 (by decide) (by decide)
    have h3 := execute_linear_block (submission.image .opening) 215 om1W0AddrInstrs s2 false
      hslAddr hs2_pc
      (by intro i hi; simp only [om1W0AddrInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> rfl)
      (by intro k hk; simp only [om1W0AddrInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k <;> rfl)
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = om1W0AddrInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
    rw [show om1W0AddrInstrs.length = 2 from rfl, ← hs3_def] at h3
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 217) := by
      simp only [hs3_def, om1W0AddrInstrs, List.foldl, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
    have hs3_mem : s3.mem = s.mem := by
      simp only [hs3_def, om1W0AddrInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem', hs2_mem]
    have hs3_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x22 → s3.getReg r = s.getReg r := by
      intro r h6 h22
      simp only [hs3_def, om1W0AddrInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h6, h22, not_false_eq_true]
      exact hs2_reg r h6
    have hs3_x22 : s3.getReg .x22 = BitVec.ofNat 64 (scratchW0 + 32 * cap) := by
      simp only [hs3_def, om1W0AddrInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
        hs2_reg .x20 (by decide), hx20, signExtend12_ofNat_lt 0x400 (by omega)]
      rw [show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k cap 5 (by omega), add_ofNat_eq]
      congr 1; unfold scratchW0; omega
    -- [217..224]: copyDigest x3 x22 0x1e0 0
    have hslCp : HasSlice (submission.image .opening) 217 (copyDigestInstrs .x3 .x22 offTmpD 0) :=
      slice_of_chunk hasSlice_chunkWeight 12 (by decide) (by decide)
    rcases execute_copyDigest_post (submission.image .opening) 217 .x3 .x22 offTmpD 0
      scratchState (scratchW0 + 32 * cap) s3 hslCp hs3_pc
      (by rw [hs3_reg .x3 (by decide) (by decide), hx3]) hs3_x22 (by decide) (by decide)
      (by unfold offTmpD; omega) (by omega) (by unfold scratchState offTmpD; omega)
      (by unfold scratchW0; omega) (by unfold offTmpD; omega) (by omega)
      (by unfold scratchState offTmpD; omega) (by unfold scratchW0; omega)
      (Or.inr (Or.inl (by unfold scratchState offTmpD scratchW0; omega))) with
      ⟨s4, hs4_pc, hs4_w0, hs4_reg, hs4_mem, hs4_ex⟩
    -- [225..227]: x10 = x3 + 0x1e0, x11 = x3 + 0x020, x12 = x3 + 0x1e0
    have hslArgs : HasSlice (submission.image .opening) 225 om1W0MulArgsInstrs :=
      slice_of_chunk hasSlice_chunkWeight 20 (by decide) (by decide)
    have h5 := execute_linear_block (submission.image .opening) 225 om1W0MulArgsInstrs s4 false
      hslArgs hs4_pc
      (by intro i hi; simp only [om1W0MulArgsInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [om1W0MulArgsInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k <;> rfl)
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = om1W0MulArgsInstrs.foldl execInstrBr s4 := ⟨_, rfl⟩
    rw [show om1W0MulArgsInstrs.length = 3 from rfl, ← hs5_def] at h5
    have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 228) := by
      simp only [hs5_def, om1W0MulArgsInstrs, List.foldl, execInstrBr, setPC_pc', hs4_pc, pc_add_four]
    have hs5_mem : s5.mem = s4.mem := by
      simp only [hs5_def, om1W0MulArgsInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs5_reg : ∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → s5.getReg r = s4.getReg r := by
      intro r h10 h11 h12
      simp only [hs5_def, om1W0MulArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h10, h11, h12, not_false_eq_true]
    have hs4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState := by
      rw [hs4_reg .x3 (by decide), hs3_reg .x3 (by decide) (by decide), hx3]
    have hs5_x10 : s5.getReg .x10 = BitVec.ofNat 64 (scratchState + offTmpD) := by
      simp only [hs5_def, om1W0MulArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
        hs4_x3, signExtend12_ofNat_lt 0x1e0 (by omega), add_ofNat_eq]; rfl
    have hs5_x11 : s5.getReg .x11 = BitVec.ofNat 64 (scratchState + offGamma) := by
      simp only [hs5_def, om1W0MulArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
        hs4_x3, signExtend12_ofNat_lt 0x020 (by omega), add_ofNat_eq]; rfl
    have hs5_x12 : s5.getReg .x12 = BitVec.ofNat 64 (scratchState + offTmpD) := by
      simp only [hs5_def, om1W0MulArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
        hs4_x3, signExtend12_ofNat_lt 0x1e0 (by omega), add_ofNat_eq]; rfl
    -- [228]: JAL x1 -> 861 (gfMulSub), ret = 229
    have hjal_f : fetch (submission.image .opening) s5 = some (.base (.JAL .x1 0x0009e4#21)) :=
      fetch_of_chunk hasSlice_chunkWeight 23 _ s5 (by decide) (by decide) hs5_pc
    have h6 := execute_step_base (submission.image .opening) s5 false (.JAL .x1 0x0009e4#21) hjal_f rfl rfl
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = execInstrBr s5 (.JAL .x1 0x0009e4#21) := ⟨_, rfl⟩
    rw [← hs6_def] at h6
    have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 861) := by
      rw [hs6_def]; simp only [execInstrBr, setPC_pc', hs5_pc, se21_om1W0Mul, add_ofNat_eq]
    have hs6_x1 : s6.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 229) := by
      rw [hs6_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
        ne_eq, reduceCtorEq, not_false_eq_true, hs5_pc, pc_add_four]
    have hs6_mem : s6.mem = s4.mem := by
      rw [hs6_def]; simp only [execInstrBr, setPC_mem', setReg_mem', hs5_mem]
    have hs6_reg : ∀ r : Reg, r ≠ .x1 → s6.getReg r = s5.getReg r := by
      intro r h1'; rw [hs6_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h1']
    rcases execute_gfMulSub (submission.image .opening) 861 (scratchState + offTmpD)
      (scratchState + offGamma) (scratchState + offTmpD) 229 s6 false
      opening_hasVcrLibFull.toBasic hs6_pc hs6_x1 (by omega)
      (by rw [hs6_reg .x10 (by decide), hs5_x10])
      (by rw [hs6_reg .x11 (by decide), hs5_x11])
      (by rw [hs6_reg .x12 (by decide), hs5_x12])
      (by unfold scratchState offTmpD; omega) (by unfold scratchState offTmpD; omega)
      (by unfold scratchState offGamma; omega) (by unfold scratchState offGamma; omega)
      (by unfold scratchState offTmpD; omega) (by unfold scratchState offTmpD; omega) with
      ⟨s7, hs7_post, hs7_ex⟩
    have hs6_a : readDigest s6 (scratchState + offTmpD) = (gamma ^ (capsBefore p cap).length).bits := by
      rw [readDigest_congr s6 s _ (fun j hj => by
        have h64 : s6.getMem (BitVec.ofNat 64 (scratchState + offTmpD + 8 * j)) =
            s4.getMem (BitVec.ofNat 64 (scratchState + offTmpD + 8 * j)) := by
          simp only [MachineState.getMem, hs6_mem]
        have h30 : s3.getMem (BitVec.ofNat 64 (scratchState + offTmpD + 8 * j)) =
            s.getMem (BitVec.ofNat 64 (scratchState + offTmpD + 8 * j)) := by
          simp only [MachineState.getMem, hs3_mem]
        rw [h64, hs4_mem (BitVec.ofNat 64 (scratchState + offTmpD + 8 * j))
          (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTmpD; omega)]; unfold scratchState offTmpD scratchW0; omega)), h30])]
      exact hpowM
    have hs6_b : readDigest s6 (scratchState + offGamma) = gamma.bits := by
      rw [readDigest_congr s6 s _ (fun j hj => by
        have h64 : s6.getMem (BitVec.ofNat 64 (scratchState + offGamma + 8 * j)) =
            s4.getMem (BitVec.ofNat 64 (scratchState + offGamma + 8 * j)) := by
          simp only [MachineState.getMem, hs6_mem]
        have h30 : s3.getMem (BitVec.ofNat 64 (scratchState + offGamma + 8 * j)) =
            s.getMem (BitVec.ofNat 64 (scratchState + offGamma + 8 * j)) := by
          simp only [MachineState.getMem, hs3_mem]
        rw [h64, hs4_mem (BitVec.ofNat 64 (scratchState + offGamma + 8 * j))
          (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offGamma; omega)]; unfold scratchState offGamma scratchW0; omega)), h30])]
      exact hgamM
    have hs7_x20 : s7.getReg .x20 = BitVec.ofNat 64 cap := by
      rw [hs7_post.reg_pres .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs6_reg .x20 (by decide), hs5_reg .x20 (by decide) (by decide) (by decide),
          hs4_reg .x20 (by decide), hs3_reg .x20 (by decide) (by decide), hx20]
    rcases execute_om1W0End cap hcap s7 hs7_post.pc_eq hs7_x20 with
      ⟨s8, hs8_pc, hs8_mem, hs8_x20, hs8_reg, hs8_ex⟩
    refine ⟨s8, hs8_pc, hs8_x20, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen_succ, pow_succ,
          readDigest_congr s8 s7 _ (fun _ _ => by simp only [MachineState.getMem, hs8_mem]),
          hs7_post.digest_eq, hs6_a, hs6_b]
    · simp only [hit, hhit, ↓reduceIte]
      rw [readDigest_congr s8 s4 _ (fun j hj => by
            have h87 : s8.getMem (BitVec.ofNat 64 (scratchW0 + 32 * cap + 8 * j)) =
                s7.getMem (BitVec.ofNat 64 (scratchW0 + 32 * cap + 8 * j)) := by
              simp only [MachineState.getMem, hs8_mem]
            have h64 : s6.getMem (BitVec.ofNat 64 (scratchW0 + 32 * cap + 8 * j)) =
                s4.getMem (BitVec.ofNat 64 (scratchW0 + 32 * cap + 8 * j)) := by
              simp only [MachineState.getMem, hs6_mem]
            rw [h87, hs7_post.mem_pres (BitVec.ofNat 64 (scratchW0 + 32 * cap + 8 * j))
              (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; unfold scratchState offTmpD scratchW0; omega)), h64]),
          show scratchW0 + 32 * cap = scratchW0 + 32 * cap + 0 from rfl, hs4_w0,
          readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem]), hpowM]
    · intro r h1' h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31
      rw [hs8_reg r h6 h20,
          hs7_post.reg_pres r h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
          hs6_reg r h1', hs5_reg r h10 h11 h12, hs4_reg r h6, hs3_reg r h6 h22]
    · intro w hwW hwD
      rw [show s8.getMem w = s7.getMem w by simp only [MachineState.getMem, hs8_mem],
          hs7_post.mem_pres w hwD,
          show s6.getMem w = s4.getMem w by simp only [MachineState.getMem, hs6_mem],
          hs4_mem w (by simpa only [Nat.add_zero] using hwW)]
      simp only [MachineState.getMem, hs3_mem]
    · rw [hst, show 21 + gfMulStepCount = 3 + (1 + (2 + (8 + (3 + (1 + (gfMulStepCount + 3)))))) by omega,
          execute_compose_pure h1, execute_compose_pure h2, execute_compose_pure h3,
          execute_compose_pure hs4_ex, execute_compose_pure h5, execute_compose_pure h6,
          execute_compose_pure hs7_ex, hs8_ex]
      simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

private theorem execute_om1W0Loop (p : Fin 16 → Bool) (mask : Nat) (hmaskLt : mask < 2 ^ 16)
    (hmaskBit : ∀ v : Fin 16, (mask / 2 ^ v.val) &&& 1 = if p v then 1 else 0)
    (gamma : GF256) :
    ∀ (rem : Nat) (_hrem : rem < 16) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 211) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x20 = BitVec.ofNat 64 (15 - rem) →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 mask →
      readDigest s (scratchState + offGamma) = gamma.bits →
      readDigest s (scratchState + offTmpD) = (gamma ^ (capsBefore p (15 - rem)).length).bits →
      (∀ cap (hc : cap < 16), 15 - rem ≤ cap → readDigest s (scratchW0 + 32 * cap) = (0 : GF256).bits) →
      let tRem := (capsOf p).length - (capsBefore p (15 - rem)).length
      let steps := 7 * (rem + 1) + (14 + gfMulStepCount) * tRem
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 232) ∧
        (∀ cap (hc : cap < 16), 15 - rem ≤ cap →
          readDigest s' (scratchW0 + 32 * cap) =
            (if p ⟨cap, hc⟩ then gamma ^ (capsBefore p cap).length else 0).bits) ∧
        (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
          r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x20 → r ≠ .x22 →
          r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
        (∀ w : Word,
          (w.toNat < scratchW0 + 32 * (15 - rem) ∨ scratchW0 + 512 ≤ w.toNat) →
          (w.toNat < scratchState + offTmpD ∨ scratchState + offTmpD + 32 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        execute (submission.image .opening) steps s false = pure ⟨.unfinished, s', steps, 0⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc hx3 hx20 hmaskM hgamM hpowM hw0Z
    have hrem_len : (capsOf p).length - (capsBefore p 15).length = if p ⟨15, by omega⟩ then 1 else 0 := by
      have h16 := congrArg List.length (capsBefore_16 p)
      have h15 := capsBefore_length_succ p 15 (by omega)
      rw [show 15 + 1 = 16 from rfl, h16] at h15
      split_ifs at h15 ⊢ <;> omega
    rcases execute_om1W0Iter p mask hmaskLt hmaskBit gamma 15 (by omega) s hpc hx3 hx20
      hmaskM hgamM hpowM (hw0Z 15 (by omega) (by omega)) with
      ⟨s', hs'_pc, _, _, hs'_w, hs'_reg, hs'_mem, hs'_ex⟩
    simp only [show 15 + 1 = 16 from rfl, ↓reduceIte] at hs'_pc
    refine ⟨s', hs'_pc, ?_, hs'_reg, ?_, ?_⟩
    · intro cap hc hge; have heq : cap = 15 := by omega
      subst heq; exact hs'_w
    · intro w hwW hwD
      have hwW' : w.toNat < scratchW0 + 32 * 15 ∨ scratchW0 + 32 * 15 + 32 ≤ w.toNat := by
        rcases hwW with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      exact hs'_mem w hwW' hwD
    · have hst : 7 * (0 + 1) + (14 + gfMulStepCount) * ((capsOf p).length - (capsBefore p (15 - 0)).length) =
          if p ⟨15, by omega⟩ then 21 + gfMulStepCount else 7 := by
        rw [Nat.sub_zero, hrem_len]; cases p ⟨15, by omega⟩ <;> simp <;> omega
      rw [hst]; exact hs'_ex
  | succ rem' ih =>
    intro hrem s hpc hx3 hx20 hmaskM hgamM hpowM hw0Z
    have hcap : 15 - (rem' + 1) < 16 := by omega
    have hcap1 : 15 - (rem' + 1) + 1 = 15 - rem' := by omega
    have hlen_step : (capsBefore p (15 - rem')).length =
        (capsBefore p (15 - (rem' + 1))).length + (if p ⟨15 - (rem' + 1), hcap⟩ then 1 else 0) := by
      rw [← hcap1, capsBefore_succ p (15 - (rem' + 1)) hcap]
      cases hp : p ⟨15 - (rem' + 1), hcap⟩ <;> simp [hp]
    have hle_tot : (capsBefore p (15 - rem')).length ≤ (capsOf p).length :=
      capsBefore_length_le_capsOf p (15 - rem') (by omega)
    rcases execute_om1W0Iter p mask hmaskLt hmaskBit gamma (15 - (rem' + 1)) hcap s
      hpc hx3 hx20 hmaskM hgamM hpowM (hw0Z (15 - (rem' + 1)) hcap (by omega)) with
      ⟨s1, hs1_pc, hs1_x20, hs1_pow, hs1_w, hs1_reg, hs1_mem, hs1_ex⟩
    have hnot16 : 15 - (rem' + 1) + 1 ≠ 16 := by omega
    simp only [hnot16, ↓reduceIte] at hs1_pc
    have hs1_mask : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 mask := by
      rw [hs1_mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedMask; omega)]; unfold scratchW0 scratchState offSavedMask; omega))
          (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedMask; omega)]; unfold scratchState offTmpD offSavedMask; omega)), hmaskM]
    have hs1_gam : readDigest s1 (scratchState + offGamma) = gamma.bits := by
      rw [readDigest_congr s1 s _ (fun j hj =>
        hs1_mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offGamma; omega)]; unfold scratchW0 scratchState offGamma; omega))
          (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offGamma; omega)]; unfold scratchState offTmpD offGamma; omega)))]
      exact hgamM
    have hs1_wZ : ∀ cap (hc : cap < 16), 15 - rem' ≤ cap → readDigest s1 (scratchW0 + 32 * cap) = (0 : GF256).bits := by
      intro cap hc hge
      rw [readDigest_congr s1 s _ (fun j hj =>
        hs1_mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; omega))
          (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; unfold scratchW0 scratchState offTmpD; omega)))]
      exact hw0Z cap hc (by omega)
    rcases ih (by omega) s1 hs1_pc
      (by rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide), hx3])
      (by rw [hs1_x20, hcap1]) hs1_mask hs1_gam (by rwa [hcap1] at hs1_pow) hs1_wZ with
      ⟨sf, hsf_pc, hsf_w, hsf_reg, hsf_mem, hsf_ex⟩
    refine ⟨sf, hsf_pc, ?_, ?_, ?_, ?_⟩
    · intro cap hc hge
      by_cases hcur : cap = 15 - (rem' + 1)
      · subst hcur
        rw [readDigest_congr sf s1 _ (fun j hj =>
          hsf_mem _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; omega))
            (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; unfold scratchW0 scratchState offTmpD; omega)))]
        exact hs1_w
      · exact hsf_w cap hc (by omega)
    · intro r h1' h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31
      rw [hsf_reg r h1' h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31,
          hs1_reg r h1' h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31]
    · intro w hwW hwD
      rw [hsf_mem w (by omega) hwD, hs1_mem w (by omega) hwD]
    · have hst : 7 * (rem' + 1 + 1) + (14 + gfMulStepCount) * ((capsOf p).length - (capsBefore p (15 - (rem' + 1))).length) =
          (if p ⟨15 - (rem' + 1), hcap⟩ then 21 + gfMulStepCount else 7) +
          (7 * (rem' + 1) + (14 + gfMulStepCount) * ((capsOf p).length - (capsBefore p (15 - rem')).length)) := by
        cases hp : p ⟨15 - (rem' + 1), hcap⟩ <;> simp only [hp, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hlen_step ⊢
        · rw [hlen_step]; omega
        · have hsub : (capsOf p).length - (capsBefore p (15 - (rem' + 1))).length =
              1 + ((capsOf p).length - (capsBefore p (15 - rem')).length) := by omega
          rw [hsub, Nat.mul_add (14 + gfMulStepCount), Nat.mul_one]; omega
      rw [hst, execute_compose_pure hs1_ex, hsf_ex]
      simp only [pure_bind, Execution.charge, Nat.add_zero]

private theorem execute_om1LoadStore32 (baseIdx chunkOff : Nat)
    (hi lo off val : Nat) (hhi : hi < 2048) (hlo : lo < 2048) (hoff : off < 2048) (hoff8 : off % 8 = 0)
    (hslice : HasSlice (submission.image .opening) baseIdx
      [.ADDI .x6 .x0 0x000#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 (BitVec.ofNat 12 hi),
       .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 (BitVec.ofNat 12 lo), .SD .x3 .x6 (BitVec.ofNat 12 off)])
    (hval : (((BitVec.ofNat 64 0 <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 hi)
      <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 lo = BitVec.ofNat 64 val)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 6)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + off)) = BitVec.ofNat 64 val ∧
      (∀ r : Reg, r ≠ .x6 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, w ≠ BitVec.ofNat 64 (scratchState + off) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 6 s false = pure ⟨.unfinished, s', 6, 0⟩ := by
  let _ := chunkOff
  let blk : List Instr :=
    [.ADDI .x6 .x0 0x000#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 (BitVec.ofNat 12 hi),
     .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 (BitVec.ofNat 12 lo), .SD .x3 .x6 (BitVec.ofNat 12 off)]
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have h1 := execute_linear_block (submission.image .opening) baseIdx blk s false hslice hpc
    (by intro i hi'; simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at hi'
        rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [blk, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, blk,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne',
            ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt off hoff, add_ofNat_eq]
          exact memValid_ld_sd scratchState off (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega))
  obtain ⟨s', hs'_def⟩ : ∃ s', s' = blk.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show blk.length = 6 from rfl, ← hs'_def] at h1
  refine ⟨s', ?_, ?_, ?_, ?_, h1⟩
  · simp only [hs'_def, blk, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  · simp only [hs'_def, blk, List.foldl, execInstrBr, getMem_setPC', getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, signExtend12_ofNat_lt 0 (by omega), signExtend12_ofNat_lt hi hhi,
      signExtend12_ofNat_lt lo hlo, signExtend12_ofNat_lt off hoff, add_ofNat_eq,
      BitVec.zero_add, getMem_setMem_eq', hval]
  · intro r h6
    simp only [hs'_def, blk, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      getReg_setMem', ne_eq, h6, not_false_eq_true]
  · intro w hw
    simp only [hs'_def, blk, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
      getReg_setPC', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, signExtend12_ofNat_lt off hoff, add_ofNat_eq, getMem_setMem_ne' _ _ hw]

private theorem execute_om1RoundInit (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 232))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 255) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 0 ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 8 ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 32 ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeCur)) = BitVec.ofNat 64 2048 ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 6144 ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedMTNext)) = BitVec.ofNat 64 7168 ∧
      (∀ r : Reg, r ≠ .x6 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        w ≠ BitVec.ofNat 64 (scratchState + offSavedRound) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedHalfMsg) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedHalfCode) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedCodeCur) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedCodeNext) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedMTNext) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 23 s false = pure ⟨.unfinished, s', 23, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hne_addr : ∀ a b : Nat, a ≠ b → a < 2 ^ 64 → b < 2 ^ 64 →
      BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
    intro a b hab ha hb heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact hab this
  -- A [232..236] (5 insns): Round=0, HalfMsg=8, HalfCode=32
  have hslA : HasSlice (submission.image .opening) 232 om1RoundInitAInstrs :=
    slice_of_chunk hasSlice_chunkWeight 27 (by decide) (by decide)
  have hA := execute_linear_block (submission.image .opening) 232 om1RoundInitAInstrs s false
    hslA hpc
    (by intro i hi; simp only [om1RoundInitAInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1RoundInitAInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, om1RoundInitAInstrs,
            memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt 0x320 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x320 (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, om1RoundInitAInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setMem',
            ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x358 (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, om1RoundInitAInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setMem',
            ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x360 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x360 (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega))
  obtain ⟨sA, hsA_def⟩ : ∃ sA, sA = om1RoundInitAInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show om1RoundInitAInstrs.length = 5 from rfl, ← hsA_def] at hA
  have hsA_pc : sA.pc = BitVec.ofNat 64 (0x1000 + 4 * 237) := by
    simp only [hsA_def, om1RoundInitAInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hsA_reg : ∀ r : Reg, r ≠ .x6 → sA.getReg r = s.getReg r := by
    intro r h6
    simp only [hsA_def, om1RoundInitAInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', getReg_setMem', ne_eq, h6, not_false_eq_true]
  have hsA_mem : ∀ w : Word,
      w ≠ BitVec.ofNat 64 (scratchState + offSavedRound) →
      w ≠ BitVec.ofNat 64 (scratchState + offSavedHalfMsg) →
      w ≠ BitVec.ofNat 64 (scratchState + offSavedHalfCode) →
      sA.getMem w = s.getMem w := by
    intro w hR hHM hHC
    have hR' : w ≠ BitVec.ofNat 64 (scratchState + 0x320) := hR
    have hHM' : w ≠ BitVec.ofNat 64 (scratchState + 0x358) := hHM
    have hHC' : w ≠ BitVec.ofNat 64 (scratchState + 0x360) := hHC
    simp only [hsA_def, om1RoundInitAInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
      getReg_setPC', getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, signExtend12_ofNat_lt 0x320 (by omega), signExtend12_ofNat_lt 0x358 (by omega),
      signExtend12_ofNat_lt 0x360 (by omega), add_ofNat_eq,
      getMem_setMem_ne' _ _ hHC', getMem_setMem_ne' _ _ hHM', getMem_setMem_ne' _ _ hR']
  have hsA_R : sA.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 0 := by
    have hRC : BitVec.ofNat 64 (scratchState + 0x320) ≠ BitVec.ofNat 64 (scratchState + 0x360) :=
      hne_addr (scratchState + 0x320) (scratchState + 0x360) (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
    have hRM : BitVec.ofNat 64 (scratchState + 0x320) ≠ BitVec.ofNat 64 (scratchState + 0x358) :=
      hne_addr (scratchState + 0x320) (scratchState + 0x358) (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
    change sA.getMem (BitVec.ofNat 64 (scratchState + 0x320)) = BitVec.ofNat 64 0
    simp only [hsA_def, om1RoundInitAInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
      getReg_setPC', getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq,
      not_false_eq_true, hx3, signExtend12_ofNat_lt 0x320 (by omega), signExtend12_ofNat_lt 0x358 (by omega),
      signExtend12_ofNat_lt 0x360 (by omega), add_ofNat_eq,
      getMem_setMem_ne' _ _ hRC, getMem_setMem_ne' _ _ hRM, getMem_setMem_eq']
  have hsA_HM : sA.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 8 := by
    have hMC : BitVec.ofNat 64 (scratchState + 0x358) ≠ BitVec.ofNat 64 (scratchState + 0x360) :=
      hne_addr (scratchState + 0x358) (scratchState + 0x360) (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
    change sA.getMem (BitVec.ofNat 64 (scratchState + 0x358)) = BitVec.ofNat 64 8
    simp only [hsA_def, om1RoundInitAInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
      getReg_setPC', getReg_setReg_eq', getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq,
      not_false_eq_true, hx3, signExtend12_ofNat_lt 8 (by omega), signExtend12_ofNat_lt 0x358 (by omega),
      signExtend12_ofNat_lt 0x360 (by omega), add_ofNat_eq, BitVec.zero_add,
      getMem_setMem_ne' _ _ hMC, getMem_setMem_eq']
  have hsA_HC : sA.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 32 := by
    simp only [hsA_def, om1RoundInitAInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
      getReg_setPC', getReg_setReg_eq', getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq,
      not_false_eq_true, hx3, signExtend12_ofNat_lt 32 (by omega), signExtend12_ofNat_lt 0x360 (by omega),
      add_ofNat_eq, BitVec.zero_add, show offSavedHalfCode = 0x360 from rfl, getMem_setMem_eq']
  -- B [237..242] (6 insns): CodeCur = 2048
  rcases execute_om1LoadStore32 237 32 1 0 offSavedCodeCur 2048 (by omega) (by omega)
    (by unfold offSavedCodeCur; omega) (by unfold offSavedCodeCur; omega)
    (slice_of_chunk hasSlice_chunkWeight 32 (by decide) (by decide)) w0_imm_2048
    sA hsA_pc (by rw [hsA_reg .x3 (by decide), hx3]) with
    ⟨sB, hsB_pc, hsB_CC, hsB_reg, hsB_mem, hsB_ex⟩
  -- C [243..248] (6 insns): CodeNext = 6144
  rcases execute_om1LoadStore32 243 38 3 0 offSavedCodeNext 6144 (by omega) (by omega)
    (by unfold offSavedCodeNext; omega) (by unfold offSavedCodeNext; omega)
    (slice_of_chunk hasSlice_chunkWeight 38 (by decide) (by decide)) w0_imm_6144
    sB hsB_pc (by rw [hsB_reg .x3 (by decide), hsA_reg .x3 (by decide), hx3]) with
    ⟨sC, hsC_pc, hsC_CN, hsC_reg, hsC_mem, hsC_ex⟩
  -- D [249..254] (6 insns): MTNext = 7168
  rcases execute_om1LoadStore32 249 44 3 0x400 offSavedMTNext 7168 (by omega) (by omega)
    (by unfold offSavedMTNext; omega) (by unfold offSavedMTNext; omega)
    (slice_of_chunk hasSlice_chunkWeight 44 (by decide) (by decide)) w0_imm_7168
    sC hsC_pc (by rw [hsC_reg .x3 (by decide), hsB_reg .x3 (by decide), hsA_reg .x3 (by decide), hx3]) with
    ⟨sD, hsD_pc, hsD_MN, hsD_reg, hsD_mem, hsD_ex⟩
  refine ⟨sD, hsD_pc, ?_, ?_, ?_, ?_, ?_, hsD_MN, ?_, ?_, ?_⟩
  · rw [hsD_mem _ (hne_addr _ _ (by unfold scratchState offSavedRound offSavedMTNext; omega) (by unfold scratchState offSavedRound; omega) (by unfold scratchState offSavedMTNext; omega)),
        hsC_mem _ (hne_addr _ _ (by unfold scratchState offSavedRound offSavedCodeNext; omega) (by unfold scratchState offSavedRound; omega) (by unfold scratchState offSavedCodeNext; omega)),
        hsB_mem _ (hne_addr _ _ (by unfold scratchState offSavedRound offSavedCodeCur; omega) (by unfold scratchState offSavedRound; omega) (by unfold scratchState offSavedCodeCur; omega)),
        hsA_R]
  · rw [hsD_mem _ (hne_addr _ _ (by unfold scratchState offSavedHalfMsg offSavedMTNext; omega) (by unfold scratchState offSavedHalfMsg; omega) (by unfold scratchState offSavedMTNext; omega)),
        hsC_mem _ (hne_addr _ _ (by unfold scratchState offSavedHalfMsg offSavedCodeNext; omega) (by unfold scratchState offSavedHalfMsg; omega) (by unfold scratchState offSavedCodeNext; omega)),
        hsB_mem _ (hne_addr _ _ (by unfold scratchState offSavedHalfMsg offSavedCodeCur; omega) (by unfold scratchState offSavedHalfMsg; omega) (by unfold scratchState offSavedCodeCur; omega)),
        hsA_HM]
  · rw [hsD_mem _ (hne_addr _ _ (by unfold scratchState offSavedHalfCode offSavedMTNext; omega) (by unfold scratchState offSavedHalfCode; omega) (by unfold scratchState offSavedMTNext; omega)),
        hsC_mem _ (hne_addr _ _ (by unfold scratchState offSavedHalfCode offSavedCodeNext; omega) (by unfold scratchState offSavedHalfCode; omega) (by unfold scratchState offSavedCodeNext; omega)),
        hsB_mem _ (hne_addr _ _ (by unfold scratchState offSavedHalfCode offSavedCodeCur; omega) (by unfold scratchState offSavedHalfCode; omega) (by unfold scratchState offSavedCodeCur; omega)),
        hsA_HC]
  · rw [hsD_mem _ (hne_addr _ _ (by unfold scratchState offSavedCodeCur offSavedMTNext; omega) (by unfold scratchState offSavedCodeCur; omega) (by unfold scratchState offSavedMTNext; omega)),
        hsC_mem _ (hne_addr _ _ (by unfold scratchState offSavedCodeCur offSavedCodeNext; omega) (by unfold scratchState offSavedCodeCur; omega) (by unfold scratchState offSavedCodeNext; omega)),
        hsB_CC]
  · rw [hsD_mem _ (hne_addr _ _ (by unfold scratchState offSavedCodeNext offSavedMTNext; omega) (by unfold scratchState offSavedCodeNext; omega) (by unfold scratchState offSavedMTNext; omega)),
        hsC_CN]
  · intro r h6; rw [hsD_reg r h6, hsC_reg r h6, hsB_reg r h6, hsA_reg r h6]
  · intro w hR hHM hHC hCC hCN hMN
    rw [hsD_mem w hMN, hsC_mem w hCN, hsB_mem w hCC, hsA_mem w hR hHM hHC]
  · rw [show (23 : Nat) = 5 + (6 + (6 + 6)) from rfl,
        execute_compose_pure hA, execute_compose_pure hsB_ex, execute_compose_pure hsC_ex, hsD_ex]
    simp only [pure_bind, Execution.charge, Nat.add_zero]

theorem execute_om1_phase5 (positions : Positions) (gamma : GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 205))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hmaskM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 (touchedMask positions))
    (hgamM : readDigest s (scratchState + offGamma) = gamma.bits)
    (hw0Zero : ∀ cap (hc : cap < 16), readDigest s (scratchW0 + 32 * cap) = (0 : GF256).bits) :
    let t := (touchedCaps positions).length
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 255) ∧
      (∀ (vals : List GF256), vals.length = t → ∀ b : Fin 16,
        readDigest s' (scratchW0 + 32 * b.val) = (rdxWeight ((touchedCaps positions).zip vals) gamma b).bits) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 0 ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 8 ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 32 ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeCur)) = BitVec.ofNat 64 2048 ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 6144 ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedMTNext)) = BitVec.ofNat 64 7168 ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
        r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x20 → r ≠ .x22 →
        r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchW0 ∨ scratchW0 + 512 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpD ∨ scratchState + offTmpD + 32 ≤ w.toNat) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedRound) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedHalfMsg) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedHalfCode) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedCodeCur) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedCodeNext) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedMTNext) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) (om1W0InitSteps t) s false =
        pure ⟨.unfinished, s', om1W0InitSteps t, 0⟩ := by
  intro t
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- [205..210] (6 insns): write 1 to offTmpD, x20 = 0
  have hslPre : HasSlice (submission.image .opening) 205 om1W0PreInstrs :=
    slice_of_chunk hasSlice_chunkWeight 0 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) 205 om1W0PreInstrs s false
    hslPre hpc
    (by intro i hi; simp only [om1W0PreInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1W0PreInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, om1W0PreInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne',
            ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x1e0 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x1e0 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, om1W0PreInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setMem',
            ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x1e8 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x1e8 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, om1W0PreInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setMem',
            ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x1f0 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x1f0 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, om1W0PreInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setMem',
            ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x1f8 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x1f8 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = om1W0PreInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show om1W0PreInstrs.length = 6 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 211) := by
    simp only [hs1_def, om1W0PreInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s1.getReg r = s.getReg r := by
    intro r h6 h20
    simp only [hs1_def, om1W0PreInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', getReg_setMem', ne_eq, h6, h20, not_false_eq_true]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 (15 - 15) := by
    simp only [hs1_def, om1W0PreInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]
  have hs1_mem : ∀ w : Word, (w.toNat < scratchState + offTmpD ∨ scratchState + offTmpD + 32 ≤ w.toNat) →
      s1.getMem w = s.getMem w := by
    intro w hw
    have hne : ∀ off ∈ ({0x1e0, 0x1e8, 0x1f0, 0x1f8} : Finset Nat), w ≠ BitVec.ofNat 64 (scratchState + off) := by
      intro off hoff heq; have htn := congrArg BitVec.toNat heq
      have hoff_r : 0x1e0 ≤ off ∧ off ≤ 0x1f8 := by fin_cases hoff <;> omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState; omega)] at htn
      unfold offTmpD at hw; omega
    simp only [hs1_def, om1W0PreInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
      getReg_setPC', getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, signExtend12_ofNat_lt 0x1e0 (by omega), signExtend12_ofNat_lt 0x1e8 (by omega),
      signExtend12_ofNat_lt 0x1f0 (by omega), signExtend12_ofNat_lt 0x1f8 (by omega), add_ofNat_eq,
      getMem_setMem_ne' _ _ (hne 0x1f8 (by decide)), getMem_setMem_ne' _ _ (hne 0x1f0 (by decide)),
      getMem_setMem_ne' _ _ (hne 0x1e8 (by decide)), getMem_setMem_ne' _ _ (hne 0x1e0 (by decide))]
  have hs1_one : readDigest s1 (scratchState + offTmpD) =
      (gamma ^ (capsBefore (touchedPred positions) (15 - 15)).length).bits := by
    rw [show 15 - 15 = 0 from rfl, capsBefore_zero, List.length_nil, pow_zero, GF256.one_eq]
    have hne_d : ∀ a b : Nat, a ≠ b → a < 2 ^ 64 → b < 2 ^ 64 →
        BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro a b hab ha hb h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact hab this
    have h0 : s1.getMem (BitVec.ofNat 64 (scratchState + offTmpD)) = BitVec.ofNat 64 1 := by
      change s1.getMem (BitVec.ofNat 64 (scratchState + 0x1e0)) = BitVec.ofNat 64 1
      have h03 := hne_d (scratchState + 0x1e0) (scratchState + 0x1f8) (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      have h02 := hne_d (scratchState + 0x1e0) (scratchState + 0x1f0) (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      have h01 := hne_d (scratchState + 0x1e0) (scratchState + 0x1e8) (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      simp only [hs1_def, om1W0PreInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
        getReg_setPC', getReg_setReg_eq', getReg_setReg_ne', getReg_setMem', getReg_x0',
        ne_eq, reduceCtorEq, not_false_eq_true, hx3,
        signExtend12_ofNat_lt 1 (by omega), signExtend12_ofNat_lt 0x1e0 (by omega),
        signExtend12_ofNat_lt 0x1e8 (by omega), signExtend12_ofNat_lt 0x1f0 (by omega),
        signExtend12_ofNat_lt 0x1f8 (by omega), add_ofNat_eq, BitVec.zero_add,
        getMem_setMem_ne' _ _ h03, getMem_setMem_ne' _ _ h02, getMem_setMem_ne' _ _ h01,
        getMem_setMem_eq']
    have h8 : s1.getMem (BitVec.ofNat 64 (scratchState + offTmpD + 8)) = 0 := by
      change s1.getMem (BitVec.ofNat 64 (scratchState + 0x1e8)) = 0
      have h13 := hne_d (scratchState + 0x1e8) (scratchState + 0x1f8) (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      have h12 := hne_d (scratchState + 0x1e8) (scratchState + 0x1f0) (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      simp only [hs1_def, om1W0PreInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
        getReg_setPC', getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq,
        not_false_eq_true, hx3, signExtend12_ofNat_lt 0x1e8 (by omega), signExtend12_ofNat_lt 0x1f0 (by omega),
        signExtend12_ofNat_lt 0x1f8 (by omega), add_ofNat_eq,
        getMem_setMem_ne' _ _ h13, getMem_setMem_ne' _ _ h12, getMem_setMem_eq']; rfl
    have h16 : s1.getMem (BitVec.ofNat 64 (scratchState + offTmpD + 16)) = 0 := by
      change s1.getMem (BitVec.ofNat 64 (scratchState + 0x1f0)) = 0
      have h23 := hne_d (scratchState + 0x1f0) (scratchState + 0x1f8) (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      simp only [hs1_def, om1W0PreInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
        getReg_setPC', getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq,
        not_false_eq_true, hx3, signExtend12_ofNat_lt 0x1f0 (by omega), signExtend12_ofNat_lt 0x1f8 (by omega), add_ofNat_eq,
        getMem_setMem_ne' _ _ h23, getMem_setMem_eq']; rfl
    have h24 : s1.getMem (BitVec.ofNat 64 (scratchState + offTmpD + 24)) = 0 := by
      change s1.getMem (BitVec.ofNat 64 (scratchState + 0x1f8)) = 0
      simp only [hs1_def, om1W0PreInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
        getReg_setPC', getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq,
        not_false_eq_true, hx3, signExtend12_ofNat_lt 0x1f8 (by omega), add_ofNat_eq,
        getMem_setMem_eq']; rfl
    unfold readDigest; rw [h0, h8, h16, h24]
    exact wordsToDigest_low64 1 (by omega)
  -- [211..231]: 16-iter loop
  rcases execute_om1W0Loop (touchedPred positions) (touchedMask positions)
    (touchedMask_lt positions) (testBit_touchedMask_pred positions) gamma 15 (by omega) s1
    hs1_pc (by rw [hs1_reg .x3 (by decide) (by decide), hx3]) hs1_x20
    (by rw [hs1_mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedMask; omega)]; unfold scratchState offTmpD offSavedMask; omega)), hmaskM])
    (by rw [readDigest_congr s1 s _ (fun j hj => hs1_mem _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offGamma; omega)]; unfold scratchState offTmpD offGamma; omega)))]; exact hgamM)
    hs1_one
    (fun cap hc _ => by
      rw [readDigest_congr s1 s _ (fun j hj => hs1_mem _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]; unfold scratchW0 scratchState offTmpD; omega)))]
      exact hw0Zero cap hc) with
    ⟨s2, hs2_pc, hs2_w0, hs2_reg, hs2_mem, hs2_ex⟩
  -- [232..254] (23 insns): initialize round state
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), hs1_reg .x3 (by decide) (by decide), hx3]
  rcases execute_om1RoundInit s2 hs2_pc hs2_x3 with
    ⟨s3, hs3_pc, hs3_R, hs3_HM, hs3_HC, hs3_CC, hs3_CN, hs3_MN, hs3_reg, hs3_mem, h3⟩
  have hne_addr : ∀ a b : Nat, a ≠ b → a < 2 ^ 64 → b < 2 ^ 64 →
      BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
    intro a b hab ha hb heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact hab this
  refine ⟨s3, hs3_pc, ?_, hs3_R, hs3_HM, hs3_HC, hs3_CC, hs3_CN, hs3_MN, ?_, ?_, ?_⟩
  · intro vals hvals b
    rw [readDigest_congr s3 s2 _ (fun j hj =>
          hs3_mem _ (hne_addr _ _ (by unfold scratchW0 scratchState offSavedRound; omega) (by unfold scratchW0; omega) (by unfold scratchState offSavedRound; omega))
            (hne_addr _ _ (by unfold scratchW0 scratchState offSavedHalfMsg; omega) (by unfold scratchW0; omega) (by unfold scratchState offSavedHalfMsg; omega))
            (hne_addr _ _ (by unfold scratchW0 scratchState offSavedHalfCode; omega) (by unfold scratchW0; omega) (by unfold scratchState offSavedHalfCode; omega))
            (hne_addr _ _ (by unfold scratchW0 scratchState offSavedCodeCur; omega) (by unfold scratchW0; omega) (by unfold scratchState offSavedCodeCur; omega))
            (hne_addr _ _ (by unfold scratchW0 scratchState offSavedCodeNext; omega) (by unfold scratchW0; omega) (by unfold scratchState offSavedCodeNext; omega))
            (hne_addr _ _ (by unfold scratchW0 scratchState offSavedMTNext; omega) (by unfold scratchW0; omega) (by unfold scratchState offSavedMTNext; omega))),
        hs2_w0 b.val b.isLt (by omega),
        ← capsOf_touchedPred positions,
        rdxWeight_eq_capsBefore (touchedPred positions) vals (by rw [capsOf_touchedPred]; exact hvals) gamma b]
  · intro r h1' h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31
    rw [hs3_reg r h6, hs2_reg r h1' h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31,
        hs1_reg r h6 h20]
  · intro w hwW hwD hR hHM hHC hCC hCN hMN
    rw [hs3_mem w hR hHM hHC hCC hCN hMN, hs2_mem w (by omega) hwD, hs1_mem w hwD]
  · have hlen_t : (capsOf (touchedPred positions)).length - (capsBefore (touchedPred positions) (15 - 15)).length = t := by
      rw [show 15 - 15 = 0 from rfl, capsBefore_zero, List.length_nil, Nat.sub_zero, capsOf_touchedPred]
    have hst : om1W0InitSteps t =
        6 + ((7 * (15 + 1) + (14 + gfMulStepCount) *
          ((capsOf (touchedPred positions)).length - (capsBefore (touchedPred positions) (15 - 15)).length)) + 23) := by
      rw [hlen_t]; unfold om1W0InitSteps; omega
    rw [hst, execute_compose_pure h1, execute_compose_pure hs2_ex, h3]
    simp only [pure_bind, Execution.charge, Nat.add_zero]

end CommitGolfCandidate.OpeningSetupWeight
