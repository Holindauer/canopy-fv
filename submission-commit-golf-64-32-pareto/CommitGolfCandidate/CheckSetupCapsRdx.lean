import CommitGolfCandidate.CheckChunks
import CommitGolfCandidate.Rv64Helpers
import CommitGolfCandidate.OpeningRoundHelpers
import CommitGolfCandidate.VcrSubGfMul

/-!
# RV64IM Verification of `checkCode` Mode 1 Cap Absorption & Rdx Setup (`152..262`)

1. `execute_check_m1_caps` (`152..207`):
   Reads `t = (touchedCaps positions).length` cap roots from `[x25]` into `scratchY0 + 32*c`,
   absorbs them sequentially into `[scratchState + offTR]` (`t` oracle calls), advances `x25`
   by `32 * t`, and copies `[scratchState + offTR]` to `[scratchState + offGamma]`.
2. `execute_check_m1_rdx` (`208..262`):
   Computes `scratchW0[b] = (rdxWeight claims gamma b).bits` and
   `[scratchState + offClaim] = (rdxTarget claims gamma).bits`, and initializes
   `offSavedRound = 0`, `offSavedHalfMsg = 8`. Reaches `pc = 263`.
-/

namespace CommitGolfCandidate.CheckSetupCapsRdx

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.CanopySumcheck
open CommitGolfCandidate.CanopyVCRSpec CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubGfMul CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.OpeningRoundHelpers CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.CheckSlices CommitGolfCandidate.CheckChunks

set_option maxRecDepth 2048

/-! ## 1. Pure Helpers (`rdxTarget` accumulation, `fsAbsorbList`) -/

theorem rdxTarget_append_singleton (l : List (Fin 16 × GF256)) (idx : Fin 16) (v gamma : GF256) :
    rdxTarget (l ++ [(idx, v)]) gamma = rdxTarget l gamma + v * gamma ^ l.length := by
  induction l with
  | nil => simp [rdxTarget]
  | cons hd tl ih =>
    rcases hd with ⟨_, v0⟩
    simp only [List.cons_append, rdxTarget, List.length_cons, ih, pow_succ']
    ring

private theorem wordsToDigest_one :
    wordsToDigest (BitVec.ofNat 64 1) 0#64 0#64 0#64 = (1 : GF256).bits := by
  rw [GF256.one_eq]; decide

private theorem wordsToDigest_zero :
    wordsToDigest 0#64 0#64 0#64 0#64 = (0 : GF256).bits := by
  rw [GF256.zero_eq]; decide

private theorem exec_comp3_pure (prog : Image) (n1 n2 n3 N : Nat) (s0 s1 s2 s3 : MachineState)
    (hN : n1 + n2 + n3 = N)
    (h1 : execute prog n1 s0 false = pure ⟨.unfinished, s1, n1, 0⟩)
    (h2 : execute prog n2 s1 false = pure ⟨.unfinished, s2, n2, 0⟩)
    (h3 : execute prog n3 s2 false = pure ⟨.unfinished, s3, n3, 0⟩) :
    execute prog N s0 false = pure ⟨.unfinished, s3, N, 0⟩ := by
  subst hN
  rw [execute_add, execute_add, h1, pure_bind]
  change ((execute prog n2 s1 false >>= fun e => pure (e.charge n1 0)) >>= fun e => _) = _
  rw [h2, pure_bind]
  change (execute prog n3 s2 false >>= fun e => pure (e.charge (n1 + n2) 0)) = _
  rw [h3, pure_bind]; rfl

private theorem sim_comp2_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (prog : Image) (n1 n2 N c1 c2 C q1 : Nat) (s0 s1 s2 : MachineState)
    (hN : n1 + n2 = N) (hC : c1 + c2 = C)
    (h1 : simulateQ impl (execute prog n1 s0 false) = pure ⟨.unfinished, s1, c1, q1⟩)
    (h2 : execute prog n2 s1 false = pure ⟨.unfinished, s2, c2, 0⟩) :
    simulateQ impl (execute prog N s0 false) = pure ⟨.unfinished, s2, C, q1⟩ := by
  subst hN; subst hC
  rw [sim_execute_compose impl prog n1 n2 s0 s1 c1 q1 h1, h2]
  simp only [simulateQ_pure, map_pure, Execution.charge, Nat.add_zero]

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
private theorem execBr_BEQ_pc_t (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1 == s.getReg r2) = true) :
    (execInstrBr s (.BEQ r1 r2 imm)).pc = s.pc + signExtend13 imm := by
  simp only [execInstrBr, h, ↓reduceIte, setPC_pc']
private theorem execBr_BEQ_pc_f (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1 == s.getReg r2) = false) :
    (execInstrBr s (.BEQ r1 r2 imm)).pc = s.pc + 4 := by
  simp only [execInstrBr, h, Bool.false_eq_true, ↓reduceIte, setPC_pc']

private theorem execBr_BNE_mem (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 imm)).mem = s.mem := by
  simp only [execInstrBr]; split <;> rfl
private theorem execBr_BNE_reg (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE r1 r2 imm)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split <;> rfl
private theorem execBr_BNE_pc_t (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1 != s.getReg r2) = true) :
    (execInstrBr s (.BNE r1 r2 imm)).pc = s.pc + signExtend13 imm := by
  simp only [execInstrBr, h, ↓reduceIte, setPC_pc']
private theorem execBr_BNE_pc_f (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1 != s.getReg r2) = false) :
    (execInstrBr s (.BNE r1 r2 imm)).pc = s.pc + 4 := by
  simp only [execInstrBr, h, Bool.false_eq_true, ↓reduceIte, setPC_pc']

private theorem word_ne_of_nat_ne (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    (BitVec.ofNat 64 a : Word) ≠ BitVec.ofNat 64 b := by
  intro h; have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
  exact hne ht

private theorem setMem_mem_eq (st : MachineState) (a v w : Word) :
    (st.setMem a v).mem w = if w = a then v else st.mem w := by
  by_cases h : w = a
  · subst h; simp only [↓reduceIte]; exact getMem_setMem_eq' st w v
  · simp only [h, ↓reduceIte]; exact getMem_setMem_ne' st v h

/-! ## 2. Phase A: Cap-Root Reading & FS Absorption (`152..207`) -/

private def cm1BitInstrs : List Instr :=
  [.LD .x6 .x3 0x308#12, .SRL .x6 .x6 .x20, .ANDI .x6 .x6 0x1#12]

private def cm1CapAddrInstrs : List Instr :=
  [.SLLI .x6 .x20 0x5#6, .ADDI .x22 .x6 0x200#12]

private def cm1LoopEndInstrs : List Instr :=
  [.ADDI .x20 .x20 0x1#12, .ADDI .x6 .x0 0x10#12]

private def fsAbsorbCapList (compress : Compression) (st0 : Digest) (capVal : Nat → Digest) :
    List (Fin 16) → Digest
  | [] => st0
  | caps => (List.range caps.length).foldl (fun acc k => combine compress acc (capVal k)) st0

private theorem fsAbsorbCapList_eq_foldl (compress : Compression) (st0 : Digest)
    (capVal : Nat → Digest) (n : Nat) :
    (List.range (n + 1)).foldl (fun acc k => combine compress acc (capVal k)) st0 =
      combine compress ((List.range n).foldl (fun acc k => combine compress acc (capVal k)) st0)
        (capVal n) := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem execute_cm1CapEnd (cap : Nat) (hcap : cap < 16) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 197))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 cap) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if cap + 1 = 16 then 200 else 152)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x20 = BitVec.ofNat 64 (cap + 1) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s'.getReg r = s.getReg r) ∧
      execute (submission.image .check) 3 s false = pure ⟨.unfinished, s', 3, 0⟩ := by
  have h1 := execute_linear_block _ 197 cm1LoopEndInstrs s false
    (check_slice_of_chunk hasSlice_chunkM1Caps 45 (by decide) (by decide)) hpc
    (by intro i hi; simp only [cm1LoopEndInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1LoopEndInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cm1LoopEndInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show cm1LoopEndInstrs.length = 2 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 199) := by
    simp only [hs1_def, cm1LoopEndInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, cm1LoopEndInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s1.getReg r = s.getReg r := fun r h6 h20 => by
    simp only [hs1_def, cm1LoopEndInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h20, not_false_eq_true]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 (cap + 1) := by
    simp only [hs1_def, cm1LoopEndInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hx20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 16 := by
    simp only [hs1_def, cm1LoopEndInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 16 (by omega), BitVec.zero_add]
  have hf199 := check_fetch_of_chunk hasSlice_chunkM1Caps 47 (.BNE .x20 .x6 0x1f44#13) s1
    (by decide) (by decide) hs1_pc
  have h2 := execute_step_base _ s1 false (.BNE .x20 .x6 0x1f44#13) hf199 rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BNE .x20 .x6 0x1f44#13) := ⟨_, rfl⟩
  rw [← hs2_def] at h2
  refine ⟨s2, ?_, ?_, ?_, ?_, exec_comp_pure 2 1 s s1 s2 .unfinished 2 1 h1 h2⟩
  · by_cases h16 : cap + 1 = 16
    · simp only [h16, ↓reduceIte]
      have hbne : (s1.getReg .x20 != s1.getReg .x6) = false := by rw [hs1_x20, h16, hs1_x6]; rfl
      rw [hs2_def, execBr_BNE_pc_f s1 .x20 .x6 0x1f44#13 hbne, hs1_pc]; decide
    · simp only [h16, ↓reduceIte]
      have hbne : (s1.getReg .x20 != s1.getReg .x6) = true := by
        rw [hs1_x20, hs1_x6]; apply bne_iff_ne.mpr
        exact word_ne_of_nat_ne _ _ (by omega) (by omega) h16
      rw [hs2_def, execBr_BNE_pc_t s1 .x20 .x6 0x1f44#13 hbne, hs1_pc]; decide
  · rw [hs2_def, execBr_BNE_mem, hs1_mem]
  · rw [hs2_def, execBr_BNE_reg, hs1_x20]
  · intro r h6 h20; rw [hs2_def, execBr_BNE_reg, hs1_reg r h6 h20]

private theorem execute_cm1CapIter {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (p : Fin 16 → Bool) (mask : Nat) (hmaskLt : mask < 2 ^ 16)
    (hmaskBit : ∀ v : Fin 16, (mask / 2 ^ v.val) &&& 1 = if p v then 1 else 0)
    (cap : Nat) (hcap : cap < 16) (trCur : Digest) (proofCur : Nat)
    (hpfA : proofCur % 8 = 0) (hpfLo : scratchState + 1024 ≤ proofCur)
    (hpfHi : proofCur + 32 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 152))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 cap)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 proofCur)
    (hmaskM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 mask)
    (htrM : readDigest s (scratchState + offTR) = trCur) :
    let bit := p ⟨cap, hcap⟩
    let d := readDigest s proofCur
    let trNext := if bit then combine compress trCur d else trCur
    let pfNext := if bit then proofCur + 32 else proofCur
    let steps := if bit then 48 else 7
    let cycles := if bit then 47 + COMPRESSION_CYCLES else 7
    let calls := if bit then 1 else 0
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if cap + 1 = 16 then 200 else 152)) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (cap + 1) ∧
      s'.getReg .x25 = BitVec.ofNat 64 pfNext ∧
      readDigest s' (scratchState + offTR) = trNext ∧
      (bit = true → readDigest s' (scratchY0 + 32 * cap) = d) ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x20 → r ≠ .x22 → r ≠ .x25 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        (w.toNat < scratchY0 + 32 * cap ∨ scratchY0 + 32 * cap + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .check) steps s false) =
        pure ⟨.unfinished, s', cycles, calls⟩ := by
  intro bit d trNext pfNext steps cycles calls
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 152..154: cm1BitInstrs
  have hbit_ex := execute_linear_block _ 152 cm1BitInstrs s false
    (check_slice_of_chunk hasSlice_chunkM1Caps 0 (by decide) (by decide)) hpc
    (by intro i hi; simp only [cm1BitInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1BitInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, cm1BitInstrs,
            memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x308
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
            (by unfold scratchState; omega)
        · rfl
        · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cm1BitInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show cm1BitInstrs.length = 3 from rfl, ← hs1_def] at hbit_ex
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 155) := by
    simp only [hs1_def, cm1BitInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, cm1BitInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → s1.getReg r = s.getReg r := fun r h6 => by
    simp only [hs1_def, cm1BitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, not_false_eq_true]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 (if bit then 1 else 0) := by
    have hdiv_lt : mask / 2 ^ cap < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    simp only [hs1_def, cm1BitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, hx20, signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq,
      show s.getMem (BitVec.ofNat 64 (scratchState + 0x308)) = BitVec.ofNat 64 mask from hmaskM,
      bv_ushr_reg mask cap (by omega) (by omega),
      signExtend12_ofNat_lt 1 (by omega),
      bv_and_one (mask / 2 ^ cap) hdiv_lt]
    rw [hmaskBit ⟨cap, hcap⟩]
  -- 155: BEQ x6 x0 0xa8#13 (+42 -> 197 if bit=false, 156 if bit=true)
  have hf155 := check_fetch_of_chunk hasSlice_chunkM1Caps 3 (.BEQ .x6 .x0 0xa8#13) s1
    (by decide) (by decide) hs1_pc
  have h155 := execute_step_base _ s1 false (.BEQ .x6 .x0 0xa8#13) hf155 rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BEQ .x6 .x0 0xa8#13) := ⟨_, rfl⟩
  rw [← hs2_def] at h155
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def, execBr_BEQ_mem, hs1_mem]
  have hs2_reg : ∀ r : Reg, r ≠ .x6 → s2.getReg r = s.getReg r := fun r h6 => by
    rw [hs2_def, execBr_BEQ_reg, hs1_reg r h6]
  have hpre4 : execute (submission.image .check) 4 s false = pure ⟨.unfinished, s2, 4, 0⟩ :=
    exec_comp_pure 3 1 s s1 s2 .unfinished 3 1 hbit_ex h155
  cases hbit : bit
  · -- bit = false: branch to 197, execute 3-step end
    have hbeq : (s1.getReg .x6 == s1.getReg .x0) = true := by
      rw [hs1_x6, hbit, getReg_x0']; rfl
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 197) := by
      rw [hs2_def, execBr_BEQ_pc_t s1 .x6 .x0 0xa8#13 hbeq, hs1_pc]; decide
    rcases execute_cm1CapEnd cap hcap s2 hs2_pc (by rw [hs2_reg .x20 (by decide), hx20]) with
      ⟨s3, hs3_pc, hs3_mem, hs3_x20, hs3_reg, hs3_ex⟩
    have htot := exec_comp_pure 4 3 s s2 s3 .unfinished 4 3 hpre4 hs3_ex
    refine ⟨s3, hs3_pc, hs3_x20, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [pfNext, hbit, Bool.false_eq_true, ↓reduceIte]
      rw [hs3_reg .x25 (by decide) (by decide), hs2_reg .x25 (by decide), hx25]
    · simp only [trNext, hbit, Bool.false_eq_true, ↓reduceIte]
      rw [readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem, hs2_mem]), htrM]
    · intro hc; simp at hc
    · intro r _ h6 _ _ _ _ h20 _ _
      rw [hs3_reg r h6 h20, hs2_reg r h6]
    · intro w _ _ _; simp only [MachineState.getMem, hs3_mem, hs2_mem]
    · simp only [steps, cycles, calls, hbit, Bool.false_eq_true, ↓reduceIte]
      rw [htot]; simp only [simulateQ_pure]
  · -- bit = true: fall through to 156..196 (41 steps, 1 oracle call), then 197..199 (3 steps)
    have hbeq : (s1.getReg .x6 == s1.getReg .x0) = false := by
      rw [hs1_x6, hbit, getReg_x0']; rfl
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 156) := by
      rw [hs2_def, execBr_BEQ_pc_f s1 .x6 .x0 0xa8#13 hbeq, hs1_pc]; decide
    -- 156..157: x22 := scratchY0 + 32 * cap
    have h156 := execute_linear_block _ 156 cm1CapAddrInstrs s2 false
      (check_slice_of_chunk hasSlice_chunkM1Caps 4 (by decide) (by decide)) hs2_pc
      (by intro i hi; simp only [cm1CapAddrInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> rfl)
      (by intro k hk; simp only [cm1CapAddrInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k <;> rfl)
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cm1CapAddrInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
    rw [show cm1CapAddrInstrs.length = 2 from rfl, ← hs3_def] at h156
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 158) := by
      simp only [hs3_def, cm1CapAddrInstrs, List.foldl, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
    have hs3_mem : s3.mem = s.mem := by
      simp only [hs3_def, cm1CapAddrInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem', hs2_mem]
    have hs3_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x22 → s3.getReg r = s.getReg r := fun r h6 h22 => by
      have h1 : s3.getReg r = s2.getReg r := by
        simp only [hs3_def, cm1CapAddrInstrs, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_ne', ne_eq, h6, h22, not_false_eq_true]
      rw [h1, hs2_reg r h6]
    have hs3_x22 : s3.getReg .x22 = BitVec.ofNat 64 (scratchY0 + 32 * cap) := by
      have hx20_2 : s2.getReg .x20 = BitVec.ofNat 64 cap := by rw [hs2_reg .x20 (by decide), hx20]
      simp only [hs3_def, cm1CapAddrInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hx20_2, bv_shl_k cap 5 (by omega), show 2 ^ 5 = 32 from rfl,
        signExtend12_ofNat_lt 0x200 (by omega), add_ofNat_eq]
      rw [show cap * 32 + 0x200 = scratchY0 + 32 * cap by unfold scratchY0; omega]
    -- 158..165: copyDigest x25 x22 0 0 ([proofCur] -> [scratchY0 + 32 * cap])
    rcases execute_copyDigest_post (submission.image .check) 158 .x25 .x22 0 0
      proofCur (scratchY0 + 32 * cap) s3
      (check_slice_of_chunk hasSlice_chunkM1Caps 6 (by decide) (by decide)) hs3_pc
      (by rw [hs3_reg .x25 (by decide) (by decide), hx25]) hs3_x22
      (by decide) (by decide) (by decide) (by decide)
      (by omega) (by unfold scratchY0; omega)
      (by decide) (by decide) (by omega) (by rw [hMB]; unfold scratchY0; omega)
      (by right; left; unfold scratchY0 scratchState at *; omega) with
      ⟨s4, hs4_pc, hs4_rd_raw, hs4_reg, hs4_mem, hs4_ex⟩
    have hs4_y : readDigest s4 (scratchY0 + 32 * cap) = d := by
      rw [show scratchY0 + 32 * cap = scratchY0 + 32 * cap + 0 from rfl, hs4_rd_raw, Nat.add_zero]
      exact readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem])
    -- 166: ADDI x25 x25 0x20
    have hf166 := check_fetch_of_chunk hasSlice_chunkM1Caps 14 (.ADDI .x25 .x25 0x20#12) s4
      (by decide) (by decide) hs4_pc
    have h166 := execute_step_base _ s4 false (.ADDI .x25 .x25 0x20#12) hf166 rfl rfl
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = execInstrBr s4 (.ADDI .x25 .x25 0x20#12) := ⟨_, rfl⟩
    rw [← hs5_def] at h166
    have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 167) := by
      rw [hs5_def]; simp only [execInstrBr, setPC_pc', hs4_pc, pc_add_four]
    have hs5_mem : s5.mem = s4.mem := by
      rw [hs5_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem']
    have hs5_reg : ∀ r : Reg, r ≠ .x25 → s5.getReg r = s4.getReg r := fun r h25 => by
      rw [hs5_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h25]
    have hs5_x25 : s5.getReg .x25 = BitVec.ofNat 64 (proofCur + 32) := by
      rw [hs5_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
        ne_eq, reduceCtorEq, not_false_eq_true,
        hs4_reg .x25 (by decide), hs3_reg .x25 (by decide) (by decide), hx25,
        signExtend12_ofNat_lt 32 (by omega), add_ofNat_eq]
    -- 167..174: copyDigest x3 x21 0xc0 0 (offTR -> scratchCompress)
    rcases execute_copyDigest_post (submission.image .check) 167 .x3 .x21 0xc0 0
      scratchState scratchCompress s5
      (check_slice_of_chunk hasSlice_chunkM1Caps 15 (by decide) (by decide)) hs5_pc
      (by rw [hs5_reg .x3 (by decide), hs4_reg .x3 (by decide), hs3_reg .x3 (by decide) (by decide), hx3])
      (by rw [hs5_reg .x21 (by decide), hs4_reg .x21 (by decide), hs3_reg .x21 (by decide) (by decide), hx21])
      (by decide) (by decide) (by decide) (by decide)
      (by unfold scratchState; omega) (by unfold scratchCompress; omega)
      (by decide) (by decide) (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchCompress; omega)
      (by right; left; unfold scratchState scratchCompress; omega) with
      ⟨s6, hs6_pc, hs6_rd_raw, hs6_reg, hs6_mem, hs6_ex⟩
    have hs6_lo : readDigest s6 scratchCompress = trCur := by
      rw [show scratchCompress = scratchCompress + 0 from rfl, hs6_rd_raw]
      have hpres : readDigest s5 (scratchState + 0xc0) = readDigest s (scratchState + offTR) := by
        apply readDigest_congr; intro j hj
        have h1 : s5.getMem (BitVec.ofNat 64 (scratchState + 0xc0 + 8 * j)) =
            s4.getMem (BitVec.ofNat 64 (scratchState + 0xc0 + 8 * j)) := by
          simp only [MachineState.getMem, hs5_mem]
        have h2 : s4.getMem (BitVec.ofNat 64 (scratchState + 0xc0 + 8 * j)) =
            s3.getMem (BitVec.ofNat 64 (scratchState + 0xc0 + 8 * j)) :=
          hs4_mem _ (by right; have hlt : scratchState + 0xc0 + 8 * j < 2 ^ 64 := by unfold scratchState; omega
                        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchState scratchY0; omega)
        rw [h1, h2]; simp only [MachineState.getMem, hs3_mem]
      rw [hpres, htrM]
    -- 175..182: copyDigest x22 x21 0 32 (scratchY0 + 32*cap -> scratchCompress + 32)
    rcases execute_copyDigest_post (submission.image .check) 175 .x22 .x21 0 32
      (scratchY0 + 32 * cap) scratchCompress s6
      (check_slice_of_chunk hasSlice_chunkM1Caps 23 (by decide) (by decide)) hs6_pc
      (by rw [hs6_reg .x22 (by decide), hs5_reg .x22 (by decide), hs4_reg .x22 (by decide), hs3_x22])
      (by rw [hs6_reg .x21 (by decide), hs5_reg .x21 (by decide), hs4_reg .x21 (by decide),
              hs3_reg .x21 (by decide) (by decide), hx21])
      (by decide) (by decide) (by decide) (by decide)
      (by unfold scratchY0; omega) (by unfold scratchCompress; omega)
      (by decide) (by decide) (by rw [hMB]; unfold scratchY0; omega) (by rw [hMB]; unfold scratchCompress; omega)
      (by right; left; unfold scratchY0 scratchCompress; omega) with
      ⟨s7, hs7_pc, hs7_rd_raw, hs7_reg, hs7_mem, hs7_ex⟩
    have hs7_lo : readDigest s7 scratchCompress = trCur := by
      have hpres : readDigest s7 scratchCompress = readDigest s6 scratchCompress :=
        readDigest_congr _ _ _ (fun j hj => hs7_mem _ (by
          left; have hlt : scratchCompress + 8 * j < 2 ^ 64 := by unfold scratchCompress; omega
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega))
      rw [hpres, hs6_lo]
    have hs7_hi : readDigest s7 (scratchCompress + 32) = d := by
      rw [hs7_rd_raw, Nat.add_zero]
      have hpres : readDigest s6 (scratchY0 + 32 * cap) = readDigest s4 (scratchY0 + 32 * cap) :=
        readDigest_congr _ _ _ (fun j hj => by
          rw [hs6_mem _ (by right; have hlt : scratchY0 + 32 * cap + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
                            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchY0 scratchCompress; omega)]
          simp only [MachineState.getMem, hs5_mem])
      rw [hpres, hs4_y]
    -- 183..188: compressScratch (6 steps, 5 + COMPRESSION_CYCLES, 1 call)
    rcases sim_execute_compressScratch impl compress hcomp (submission.image .check) 183 s7
      (check_slice_of_chunk hasSlice_chunkM1Caps 31 (by decide) (by decide)) hs7_pc
      (by rw [hs7_reg .x21 (by decide), hs6_reg .x21 (by decide), hs5_reg .x21 (by decide),
              hs4_reg .x21 (by decide), hs3_reg .x21 (by decide) (by decide), hx21]) with
      ⟨s8, hs8_pc, hs8_rd_raw, hs8_reg, hs8_mem, hs8_ex⟩
    have hs8_rd : readDigest s8 scratchCompress = combine compress trCur d := by
      rw [hs8_rd_raw, hs7_lo, hs7_hi]
    -- 189..196: copyDigest x21 x3 0 0xc0 (scratchCompress -> scratchState + offTR)
    rcases execute_copyDigest_post (submission.image .check) 189 .x21 .x3 0 0xc0
      scratchCompress scratchState s8
      (check_slice_of_chunk hasSlice_chunkM1Caps 37 (by decide) (by decide)) hs8_pc
      (by rw [hs8_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs7_reg .x21 (by decide), hs6_reg .x21 (by decide), hs5_reg .x21 (by decide),
              hs4_reg .x21 (by decide), hs3_reg .x21 (by decide) (by decide), hx21])
      (by rw [hs8_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs7_reg .x3 (by decide), hs6_reg .x3 (by decide), hs5_reg .x3 (by decide),
              hs4_reg .x3 (by decide), hs3_reg .x3 (by decide) (by decide), hx3])
      (by decide) (by decide) (by decide) (by decide)
      (by unfold scratchCompress; omega) (by unfold scratchState; omega)
      (by decide) (by decide) (by rw [hMB]; unfold scratchCompress; omega) (by rw [hMB]; unfold scratchState; omega)
      (by left; unfold scratchCompress scratchState; omega) with
      ⟨s9, hs9_pc, hs9_rd_raw, hs9_reg, hs9_mem, hs9_ex⟩
    -- 197..199: loop end (3 steps)
    rcases execute_cm1CapEnd cap hcap s9 hs9_pc
      (by rw [hs9_reg .x20 (by decide),
              hs8_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs7_reg .x20 (by decide), hs6_reg .x20 (by decide), hs5_reg .x20 (by decide),
              hs4_reg .x20 (by decide), hs3_reg .x20 (by decide) (by decide), hx20]) with
      ⟨s10, hs10_pc, hs10_mem, hs10_x20, hs10_reg, hs10_ex⟩
    -- Memory preservation helper
    have hs10_from_s4 : ∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        s10.getMem w = s4.getMem w := by
      intro w hwC hwT
      have h1 : s10.getMem w = s9.getMem w := by simp only [MachineState.getMem, hs10_mem]
      have h2 : s9.getMem w = s8.getMem w := hs9_mem w (by unfold offTR at hwT; exact hwT)
      have h3 : s8.getMem w = s7.getMem w := hs8_mem w (by omega)
      have h4 : s7.getMem w = s6.getMem w := hs7_mem w (by omega)
      have h5 : s6.getMem w = s5.getMem w := hs6_mem w (by simp only [Nat.add_zero]; omega)
      have h6 : s5.getMem w = s4.getMem w := by simp only [MachineState.getMem, hs5_mem]
      rw [h1, h2, h3, h4, h5, h6]
    -- Compose execution (31 + 6 + 11 = 48 steps, 31 + (5 + C) + 11 = 47 + C cycles, 1 call)
    have hsim : simulateQ impl (execute (submission.image .check) 48 s false) =
        pure ⟨.unfinished, s10, 47 + COMPRESSION_CYCLES, 1⟩ := by
      have ha : execute (submission.image .check) 31 s false = pure ⟨.unfinished, s7, 31, 0⟩ := by
        have h1 := exec_comp_pure 4 2 s s2 s3 .unfinished 4 2 hpre4 h156
        have h2 := exec_comp_pure 6 8 s s3 s4 .unfinished 6 8 h1 hs4_ex
        have h3 := exec_comp_pure 14 1 s s4 s5 .unfinished 14 1 h2 h166
        have h4 := exec_comp_pure 15 8 s s5 s6 .unfinished 15 8 h3 hs6_ex
        exact exec_comp_pure 23 8 s s6 s7 .unfinished 23 8 h4 hs7_ex
      have hb : execute (submission.image .check) 11 s8 false = pure ⟨.unfinished, s10, 11, 0⟩ :=
        exec_comp_pure 8 3 s8 s9 s10 .unfinished 8 3 hs9_ex hs10_ex
      have hasim : simulateQ impl (execute (submission.image .check) 31 s false) =
          pure ⟨.unfinished, s7, 31, 0⟩ := by rw [ha]; simp only [simulateQ_pure]
      have hab : simulateQ impl (execute (submission.image .check) 37 s false) =
          pure ⟨.unfinished, s8, 36 + COMPRESSION_CYCLES, 1⟩ := by
        rw [show (37 : Nat) = 31 + 6 from rfl,
            sim_execute_compose impl _ _ 6 s s7 31 0 hasim, hs8_ex]
        simp only [map_pure, Execution.charge, Nat.zero_add]
        rw [show 31 + (5 + COMPRESSION_CYCLES) = 36 + COMPRESSION_CYCLES by omega]
      rw [show (48 : Nat) = 37 + 11 from rfl,
          sim_execute_compose impl _ _ 11 s s8 (36 + COMPRESSION_CYCLES) 1 hab, hb]
      simp only [simulateQ_pure, map_pure, Execution.charge, Nat.add_zero]
      rw [show 36 + COMPRESSION_CYCLES + 11 = 47 + COMPRESSION_CYCLES by omega]
    refine ⟨s10, hs10_pc, hs10_x20, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [pfNext, hbit, ↓reduceIte]
      rw [hs10_reg .x25 (by decide) (by decide), hs9_reg .x25 (by decide),
          hs8_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide),
          hs7_reg .x25 (by decide), hs6_reg .x25 (by decide), hs5_x25]
    · simp only [trNext, hbit, ↓reduceIte]
      rw [readDigest_congr s10 s9 _ (fun _ _ => by simp only [MachineState.getMem, hs10_mem])]
      change readDigest s9 (scratchState + 0xc0) = _
      rw [hs9_rd_raw, Nat.add_zero, hs8_rd]
    · intro _
      rw [readDigest_congr s10 s4 _ (fun j hj => hs10_from_s4 _
        (by right; have hlt : scratchY0 + 32 * cap + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchY0 scratchCompress; omega)
        (by left; have hlt : scratchY0 + 32 * cap + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchY0 scratchState offTR; omega))]
      exact hs4_y
    · intro r h5 h6 h10 h11 h12 h13 h20 h22 h25
      rw [hs10_reg r h6 h20, hs9_reg r h6, hs8_reg r h5 h10 h11 h12 h13,
          hs7_reg r h6, hs6_reg r h6, hs5_reg r h25, hs4_reg r h6, hs3_reg r h6 h22]
    · intro w hwC hwT hwY
      rw [hs10_from_s4 w hwC hwT, hs4_mem w (by simp only [Nat.add_zero]; exact hwY)]
      simp only [MachineState.getMem, hs3_mem]
    · simp only [steps, cycles, calls, hbit, ↓reduceIte]; exact hsim

private theorem execute_cm1CapLoop {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (p : Fin 16 → Bool) (mask : Nat) (hmaskLt : mask < 2 ^ 16)
    (hmaskBit : ∀ v : Fin 16, (mask / 2 ^ v.val) &&& 1 = if p v then 1 else 0)
    (st0 : Digest)     (proofBase : Nat)
    (hpfA : proofBase % 8 = 0) (hpfLo : scratchState + 1024 ≤ proofBase)
    (hpfHi : proofBase + 544 ≤ MEMORY_BYTES)
    (capVal : Nat → Digest) :
    ∀ rem, rem < 16 →
    ∀ s : MachineState,
      let start := 15 - rem
      let k0 := (capsBefore p start).length
      let tr0 := (List.range k0).foldl (fun acc k => combine compress acc (capVal k)) st0
      let remT := (capsOf p).length - k0
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 152) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x20 = BitVec.ofNat 64 start →
      s.getReg .x21 = BitVec.ofNat 64 scratchCompress →
      s.getReg .x25 = BitVec.ofNat 64 (proofBase + 32 * k0) →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 mask →
      readDigest s (scratchState + offTR) = tr0 →
      (∀ k, k < (capsOf p).length → readDigest s (proofBase + 32 * k) = capVal k) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 200) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (proofBase + 32 * (capsOf p).length) ∧
        readDigest s' (scratchState + offTR) =
          (List.range (capsOf p).length).foldl (fun acc k => combine compress acc (capVal k)) st0 ∧
        (∀ c (hc : c < 16), start ≤ c → p ⟨c, hc⟩ = true →
          readDigest s' (scratchY0 + 32 * c) = capVal (capsBefore p c).length) ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
          r ≠ .x20 → r ≠ .x22 → r ≠ .x25 → s'.getReg r = s.getReg r) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
          (w.toNat < scratchY0 + 32 * start ∨ scratchY0 + 512 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .check) (7 * (rem + 1) + 41 * remT) s false) =
          pure ⟨.unfinished, s', 7 * (rem + 1) + (40 + COMPRESSION_CYCLES) * remT, remT⟩ := by
  intro rem
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  induction rem with
  | zero =>
    intro _ s start k0 tr0 remT hpc hx3 hx20 hx21 hx25 hmaskM htrM hcaps
    have hstart : start = 15 := rfl
    have hk0_eq : k0 = (capsBefore p 15).length := rfl
    have hlen16 := capsBefore_length_succ p 15 (by omega)
    rw [show (15 : Nat) + 1 = 16 from rfl, capsBefore_16] at hlen16
    have hk0_le : k0 ≤ 16 := Nat.le_trans (capsBefore_length_le p 15) (capsOf_length_le p)
    rcases execute_cm1CapIter impl compress hcomp p mask hmaskLt hmaskBit 15 (by omega) tr0
      (proofBase + 32 * k0) (by omega) (by omega) (by omega) s
      hpc hx3 (by rw [hx20, hstart]) hx21 hx25 hmaskM htrM with
      ⟨s1, hs1_pc, _, hs1_x25, hs1_tr, hs1_y, hs1_reg, hs1_mem, hs1_sim⟩
    simp only [show (15 : Nat) + 1 = 16 from rfl, ↓reduceIte] at hs1_pc
    refine ⟨s1, hs1_pc, ?_, ?_, ?_, hs1_reg, ?_, ?_⟩
    · cases hp : p ⟨15, by omega⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs1_x25 hlen16
        rw [hs1_x25, hk0_eq, hlen16]
      · simp only [hp, ↓reduceIte] at hs1_x25 hlen16
        rw [hs1_x25, hk0_eq, hlen16, show proofBase + 32 * (capsBefore p 15).length + 32 =
          proofBase + 32 * ((capsBefore p 15).length + 1) by omega]
    · cases hp : p ⟨15, by omega⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs1_tr hlen16
        rw [hs1_tr]; dsimp only [tr0]; rw [hk0_eq, hlen16]
      · simp only [hp, ↓reduceIte] at hs1_tr hlen16
        have hk0_lt : k0 < (capsOf p).length := by rw [hk0_eq]; omega
        rw [hs1_tr, hcaps k0 hk0_lt]; dsimp only [tr0]; rw [hk0_eq, hlen16, ← fsAbsorbCapList_eq_foldl]
    · intro c hc hge hp
      have hc15 : c = 15 := by dsimp only [start] at hge; omega
      rcases hc15 with rfl
      have hk0_lt : k0 < (capsOf p).length := by
        simp only [hp, ↓reduceIte] at hlen16; rw [hk0_eq]; omega
      rw [hs1_y hp, hcaps k0 hk0_lt]
    · intro w hwC hwT hwY
      exact hs1_mem w hwC hwT (by
        rcases hwY with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))
    · cases hp : p ⟨15, by omega⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs1_sim hlen16
        have hrt : remT = 0 := by dsimp only [remT]; rw [hk0_eq]; omega
        rw [hrt]; simpa using hs1_sim
      · simp only [hp, ↓reduceIte] at hs1_sim hlen16
        have hrt : remT = 1 := by dsimp only [remT]; rw [hk0_eq]; omega
        rw [hrt]; simpa [Nat.mul_one, show 7 + 41 = 48 from rfl,
          show 7 + (40 + COMPRESSION_CYCLES) = 47 + COMPRESSION_CYCLES by omega] using hs1_sim
  | succ rem' ih =>
    intro hrem s start k0 tr0 remT hpc hx3 hx20 hx21 hx25 hmaskM htrM hcaps
    have hstart_lt : start < 16 := by dsimp only [start]; omega
    have hstart_succ : start + 1 = 15 - rem' := by dsimp only [start]; omega
    have hlen_s := capsBefore_length_succ p start hstart_lt
    have hk0_le : k0 ≤ 16 := Nat.le_trans (capsBefore_length_le p start) (capsOf_length_le p)
    have hcaps_le : (capsOf p).length ≤ 16 := capsOf_length_le p
    have hk1_le : (capsBefore p (start + 1)).length ≤ (capsOf p).length :=
      capsBefore_length_le p (start + 1)
    rcases execute_cm1CapIter impl compress hcomp p mask hmaskLt hmaskBit start hstart_lt tr0
      (proofBase + 32 * k0) (by omega) (by omega) (by omega) s
      hpc hx3 hx20 hx21 hx25 hmaskM htrM with
      ⟨s1, hs1_pc, hs1_x20, hs1_x25, hs1_tr, hs1_y, hs1_reg, hs1_mem, hs1_sim⟩
    have hne16 : start + 1 ≠ 16 := by omega
    simp only [hne16, ↓reduceIte] at hs1_pc
    have hs1_x25' : s1.getReg .x25 = BitVec.ofNat 64 (proofBase + 32 * (capsBefore p (15 - rem')).length) := by
      rw [← hstart_succ, hlen_s]
      cases hp : p ⟨start, hstart_lt⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs1_x25 ⊢; exact hs1_x25
      · simp only [hp, ↓reduceIte] at hs1_x25 ⊢
        rw [hs1_x25, show proofBase + 32 * k0 + 32 = proofBase + 32 * (k0 + 1) by omega]
    have hs1_tr' : readDigest s1 (scratchState + offTR) =
        (List.range (capsBefore p (15 - rem')).length).foldl (fun acc k => combine compress acc (capVal k)) st0 := by
      rw [← hstart_succ, hlen_s]
      cases hp : p ⟨start, hstart_lt⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs1_tr ⊢; exact hs1_tr
      · simp only [hp, ↓reduceIte] at hs1_tr ⊢
        have hk0_lt : k0 < (capsOf p).length := by
          simp only [hp, ↓reduceIte] at hlen_s; omega
        rw [hs1_tr, hcaps k0 hk0_lt, ← fsAbsorbCapList_eq_foldl]
    have hs1_mask : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 mask := by
      have htn : (BitVec.ofNat 64 (scratchState + offSavedMask) : Word).toNat = scratchState + offSavedMask := by
        have hlt : scratchState + offSavedMask < 2 ^ 64 := by unfold scratchState offSavedMask; omega
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rw [hs1_mem _
        (by right; rw [htn]; unfold scratchState offSavedMask scratchCompress; omega)
        (by right; rw [htn]; unfold offSavedMask offTR; omega)
        (by right; rw [htn]; unfold scratchState offSavedMask scratchY0; omega), hmaskM]
    have hs1_caps : ∀ k, k < (capsOf p).length → readDigest s1 (proofBase + 32 * k) = capVal k := by
      intro k hk
      have hpf_lt : ∀ j, j < 4 → proofBase + 32 * k + 8 * j < 2 ^ 64 := fun j hj => by
        have h1 : proofBase + 544 ≤ 2 ^ 36 := by rw [← hMB]; exact hpfHi
        omega
      have hscC_le : scratchCompress + 64 ≤ proofBase :=
        Nat.le_trans (by unfold scratchCompress scratchState; omega) hpfLo
      have hscT_le : scratchState + offTR + 32 ≤ proofBase :=
        Nat.le_trans (by unfold scratchState offTR; omega) hpfLo
      have hscY_le : scratchY0 + 32 * start + 32 ≤ proofBase :=
        Nat.le_trans (by unfold scratchY0 scratchState; omega) hpfLo
      have hpres : readDigest s1 (proofBase + 32 * k) = readDigest s (proofBase + 32 * k) :=
        readDigest_congr _ _ _ (fun j hj => hs1_mem _
          (by right; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hpf_lt j hj)]; omega)
          (by right; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hpf_lt j hj)]; omega)
          (by right; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hpf_lt j hj)]; omega))
      rw [hpres, hcaps k hk]
    rcases ih (by omega) s1 hs1_pc
      (by rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide), hx3])
      (by rw [hs1_x20, hstart_succ])
      (by rw [hs1_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide), hx21])
      hs1_x25' hs1_mask hs1_tr' hs1_caps with
      ⟨sf, hsf_pc, hsf_x25, hsf_tr, hsf_y, hsf_reg, hsf_mem, hsf_sim⟩
    refine ⟨sf, hsf_pc, hsf_x25, hsf_tr, ?_, ?_, ?_, ?_⟩
    · intro c hc hge hp
      by_cases heq : c = start
      · have hfin : (⟨c, hc⟩ : Fin 16) = ⟨start, hstart_lt⟩ := Fin.ext heq
        have hp' : p ⟨start, hstart_lt⟩ = true := by rw [← hfin]; exact hp
        have hk0_lt : k0 < (capsOf p).length := by
          simp only [hp', ↓reduceIte] at hlen_s; omega
        rw [heq]
        have hpres : readDigest sf (scratchY0 + 32 * start) = readDigest s1 (scratchY0 + 32 * start) :=
          readDigest_congr _ _ _ (fun j hj => hsf_mem _
            (by right; have hlt : scratchY0 + 32 * start + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchY0 scratchCompress; omega)
            (by left; have hlt : scratchY0 + 32 * start + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchY0 scratchState offTR; omega)
            (by left; have hlt : scratchY0 + 32 * start + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega))
        rw [hpres, hs1_y hp', hcaps k0 hk0_lt]
      · exact hsf_y c hc (by omega) hp
    · intro r h5 h6 h10 h11 h12 h13 h20 h22 h25
      rw [hsf_reg r h5 h6 h10 h11 h12 h13 h20 h22 h25,
          hs1_reg r h5 h6 h10 h11 h12 h13 h20 h22 h25]
    · intro w hwC hwT hwY
      have hwY1 : w.toNat < scratchY0 + 32 * (15 - rem') ∨ scratchY0 + 512 ≤ w.toNat := by
        rcases hwY with h | h
        · left; omega
        · right; exact h
      have hwY2 : w.toNat < scratchY0 + 32 * start ∨ scratchY0 + 32 * start + 32 ≤ w.toNat := by
        rcases hwY with h | h
        · left; exact h
        · right; omega
      rw [hsf_mem w hwC hwT hwY1, hs1_mem w hwC hwT hwY2]
    · set remT1 := (capsOf p).length - (capsBefore p (15 - rem')).length
      have hk1_le' : (capsBefore p (start + 1)).length ≤ (capsOf p).length :=
        capsBefore_length_le p (start + 1)
      have hrt_eq : remT = (if p ⟨start, hstart_lt⟩ then 1 else 0) + remT1 := by
        dsimp only [remT, remT1, k0]; rw [← hstart_succ, hlen_s]
        rw [hlen_s] at hk1_le'
        cases hp : p ⟨start, hstart_lt⟩
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
        · simp only [hp, ↓reduceIte] at hk1_le' ⊢; omega
      have hst_eq : 7 * (rem' + 1 + 1) + 41 * remT =
          (if p ⟨start, hstart_lt⟩ then 48 else 7) + (7 * (rem' + 1) + 41 * remT1) := by
        rw [hrt_eq]; cases p ⟨start, hstart_lt⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add] <;> omega
      have hcy_eq : 7 * (rem' + 1 + 1) + (40 + COMPRESSION_CYCLES) * remT =
          (if p ⟨start, hstart_lt⟩ then 47 + COMPRESSION_CYCLES else 7) +
            (7 * (rem' + 1) + (40 + COMPRESSION_CYCLES) * remT1) := by
        rw [hrt_eq]; cases p ⟨start, hstart_lt⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
        · omega
        · rw [Nat.mul_add (40 + COMPRESSION_CYCLES) 1 remT1, Nat.mul_one]; omega
      rw [hst_eq, sim_execute_compose impl _ _ _ s s1 _ _ hs1_sim, hsf_sim]
      simp only [map_pure, Execution.charge]
      rw [← hcy_eq, ← hrt_eq]

def checkM1CapsSteps (t : Nat) : Nat := 120 + 41 * t
def checkM1CapsCycles (t : Nat) : Nat := 120 + (40 + COMPRESSION_CYCLES) * t

theorem execute_check_m1_caps {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (positions : Positions) (st0 : Digest) (proofBase : Nat)
    (hpfA : proofBase % 8 = 0) (hpfLo : scratchState + 1024 ≤ proofBase)
    (hpfHi : proofBase + 544 ≤ MEMORY_BYTES)
    (capVal : Nat → Digest)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 152))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 0)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 proofBase)
    (hmaskM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) =
      BitVec.ofNat 64 (touchedMask positions))
    (htrM : readDigest s (scratchState + offTR) = st0)
    (hcaps : ∀ k, k < (touchedCaps positions).length → readDigest s (proofBase + 32 * k) = capVal k) :
    let t := (touchedCaps positions).length
    let gammaD := (List.range t).foldl (fun acc k => combine compress acc (capVal k)) st0
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 208) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (proofBase + 32 * t) ∧
      readDigest s' (scratchState + offTR) = gammaD ∧
      readDigest s' (scratchState + offGamma) = gammaD ∧
      (∀ c (hc : c < 16), touchedPred positions ⟨c, hc⟩ = true →
        readDigest s' (scratchY0 + 32 * c) = capVal (capsBefore (touchedPred positions) c).length) ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x20 → r ≠ .x22 → r ≠ .x25 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offGamma ∨ scratchState + offGamma + 32 ≤ w.toNat) →
        (w.toNat < scratchY0 ∨ scratchY0 + 512 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .check) (checkM1CapsSteps t) s false) =
        pure ⟨.unfinished, s', checkM1CapsCycles t, t⟩ := by
  intro t gammaD
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hmaskLt : touchedMask positions < 2 ^ 16 := by
    rw [← maskPrefix_eq_touchedMask]; exact maskPrefix_lt _ _
  have ht_eq : (capsOf (touchedPred positions)).length = t := by rw [capsOf_touchedPred]
  rcases execute_cm1CapLoop impl compress hcomp (touchedPred positions) (touchedMask positions)
    hmaskLt (testBit_touchedMask_pred positions) st0 proofBase hpfA hpfLo hpfHi capVal
    15 (by omega) s hpc hx3 hx20 hx21
    (by simp only [Nat.sub_self, capsBefore_zero, List.length_nil, Nat.mul_zero, Nat.add_zero]; exact hx25)
    hmaskM
    (by simp only [Nat.sub_self, capsBefore_zero, List.length_nil, List.range_zero, List.foldl_nil]; exact htrM)
    (fun k hk => hcaps k (by rw [capsOf_touchedPred] at hk; exact hk)) with
    ⟨s1, hs1_pc, hs1_x25, hs1_tr, hs1_y, hs1_reg, hs1_mem, hs1_sim⟩
  simp only [Nat.sub_self, capsBefore_zero, List.length_nil, Nat.sub_zero, Nat.mul_zero, Nat.add_zero, ht_eq]
    at hs1_x25 hs1_tr hs1_y hs1_mem
  -- 200..207: copyDigest x3 x3 0xc0 0x20 (offTR -> offGamma)
  rcases execute_copyDigest_post (submission.image .check) 200 .x3 .x3 0xc0 0x20
    scratchState scratchState s1
    (check_slice_of_chunk hasSlice_chunkM1Caps 48 (by decide) (by decide)) hs1_pc
    (by rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), hx3])
    (by rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), hx3])
    (by decide) (by decide) (by decide) (by decide)
    (by unfold scratchState; omega) (by unfold scratchState; omega)
    (by decide) (by decide) (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
    (by right; left; unfold scratchState; omega) with
    ⟨s2, hs2_pc, hs2_rd_raw, hs2_reg, hs2_mem, hs2_ex⟩
  refine ⟨s2, hs2_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs2_reg .x25 (by decide), hs1_x25]
  · rw [readDigest_congr s2 s1 _ (fun j hj => hs2_mem _ (by
      right; have hlt : scratchState + offTR + 8 * j < 2 ^ 64 := by unfold scratchState offTR; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      unfold offTR; omega)), hs1_tr]
  · change readDigest s2 (scratchState + 0x20) = gammaD
    rw [hs2_rd_raw]; exact hs1_tr
  · intro c hc hp
    rw [readDigest_congr s2 s1 _ (fun j hj => hs2_mem _ (by
      left; have hlt : scratchY0 + 32 * c + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      unfold scratchY0 scratchState; omega))]
    exact hs1_y c hc (Nat.zero_le _) hp
  · intro r h5 h6 h10 h11 h12 h13 h20 h22 h25
    rw [hs2_reg r h6, hs1_reg r h5 h6 h10 h11 h12 h13 h20 h22 h25]
  · intro w hwC hwT hwG hwY
    rw [hs2_mem w (by unfold offGamma at hwG; exact hwG), hs1_mem w hwC hwT hwY]
  · unfold checkM1CapsSteps checkM1CapsCycles
    have hremT : (capsOf (touchedPred positions)).length - (capsBefore (touchedPred positions) (15 - 15)).length = t := by
      rw [show 15 - 15 = 0 from rfl, capsBefore_zero, List.length_nil, Nat.sub_zero, capsOf_touchedPred]
    have hcomp := sim_comp2_pure impl (submission.image .check) _ 8 (120 + 41 * t)
      _ 8 (120 + (40 + COMPRESSION_CYCLES) * t) _
      s s1 s2
      (by rw [hremT]; omega)
      (by rw [hremT]; generalize (40 + COMPRESSION_CYCLES) * t = X; omega)
      hs1_sim hs2_ex
    rw [hremT] at hcomp
    exact hcomp

/-! ## 3. Phase B: Rdx Weights `W0` & Target `claim0` (`208..262`) -/

private def cm1RdxPreInstrs : List Instr :=
  [.ADDI .x6 .x0 0x1#12,
   .SD .x3 .x6 0x1e0#12, .SD .x3 .x0 0x1e8#12, .SD .x3 .x0 0x1f0#12, .SD .x3 .x0 0x1f8#12,
   .SD .x3 .x0 0xe0#12, .SD .x3 .x0 0xe8#12, .SD .x3 .x0 0xf0#12, .SD .x3 .x0 0xf8#12,
   .ADDI .x20 .x0 0x0#12]

private def cm1RdxW0AddrInstrs : List Instr :=
  [.SLLI .x6 .x20 0x5#6, .ADDI .x22 .x6 0x400#12]

private def cm1RdxMul1ArgsInstrs : List Instr :=
  [.SLLI .x6 .x20 0x5#6, .ADDI .x10 .x6 0x200#12,
   .ADDI .x11 .x3 0x1e0#12, .ADDI .x12 .x3 0x1c0#12]

private def cm1RdxMul2ArgsInstrs : List Instr :=
  [.ADDI .x10 .x3 0x1e0#12, .ADDI .x11 .x3 0x20#12, .ADDI .x12 .x3 0x1e0#12]

private def cm1RdxPostInstrs : List Instr :=
  [.SD .x3 .x0 0x320#12, .ADDI .x6 .x0 0x8#12, .SD .x3 .x6 0x358#12]

private theorem execute_cm1RdxEnd (cap : Nat) (hcap : cap < 16) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 257))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 cap) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if cap + 1 = 16 then 260 else 218)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x20 = BitVec.ofNat 64 (cap + 1) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s'.getReg r = s.getReg r) ∧
      execute (submission.image .check) 3 s false = pure ⟨.unfinished, s', 3, 0⟩ := by
  have h1 := execute_linear_block (submission.image .check) 257 cm1LoopEndInstrs s false
    (check_slice_of_chunk (sub := cm1LoopEndInstrs) hasSlice_chunkM1Rdx 39 (by decide) (by decide)) hpc
    (by intro i hi; simp only [cm1LoopEndInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1LoopEndInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cm1LoopEndInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show cm1LoopEndInstrs.length = 2 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 259) := by
    simp only [hs1_def, cm1LoopEndInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, cm1LoopEndInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s1.getReg r = s.getReg r := fun r h6 h20 => by
    simp only [hs1_def, cm1LoopEndInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h20, not_false_eq_true]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 (cap + 1) := by
    simp only [hs1_def, cm1LoopEndInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hx20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 16 := by
    simp only [hs1_def, cm1LoopEndInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 16 (by omega), BitVec.zero_add]
  have hf259 := check_fetch_of_chunk hasSlice_chunkM1Rdx 41 (.BNE .x20 .x6 0x1f5c#13) s1
    (by decide) (by decide) hs1_pc
  have h2 := execute_step_base _ s1 false (.BNE .x20 .x6 0x1f5c#13) hf259 rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BNE .x20 .x6 0x1f5c#13) := ⟨_, rfl⟩
  rw [← hs2_def] at h2
  refine ⟨s2, ?_, ?_, ?_, ?_, exec_comp_pure 2 1 s s1 s2 .unfinished 2 1 h1 h2⟩
  · by_cases h16 : cap + 1 = 16
    · simp only [h16, ↓reduceIte]
      have hbne : (s1.getReg .x20 != s1.getReg .x6) = false := by rw [hs1_x20, h16, hs1_x6]; rfl
      rw [hs2_def, execBr_BNE_pc_f s1 .x20 .x6 0x1f5c#13 hbne, hs1_pc]; decide
    · simp only [h16, ↓reduceIte]
      have hbne : (s1.getReg .x20 != s1.getReg .x6) = true := by
        rw [hs1_x20, hs1_x6]; apply bne_iff_ne.mpr
        exact word_ne_of_nat_ne _ _ (by omega) (by omega) h16
      rw [hs2_def, execBr_BNE_pc_t s1 .x20 .x6 0x1f5c#13 hbne, hs1_pc]; decide
  · rw [hs2_def, execBr_BNE_mem, hs1_mem]
  · rw [hs2_def, execBr_BNE_reg, hs1_x20]
  · intro r h6 h20; rw [hs2_def, execBr_BNE_reg, hs1_reg r h6 h20]

private theorem execute_cm1RdxIter
    (p : Fin 16 → Bool) (mask : Nat) (hmaskLt : mask < 2 ^ 16)
    (hmaskBit : ∀ v : Fin 16, (mask / 2 ^ v.val) &&& 1 = if p v then 1 else 0)
    (cap : Nat) (hcap : cap < 16) (gamma powCur claimCur : GF256)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 218))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 cap)
    (hmaskM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 mask)
    (hgamM : readDigest s (scratchState + offGamma) = gamma.bits)
    (hpowM : readDigest s (scratchState + offTmpD) = powCur.bits)
    (hclmM : readDigest s (scratchState + offClaim) = claimCur.bits) :
    let bit := p ⟨cap, hcap⟩
    let yVal : GF256 := ⟨readDigest s (scratchY0 + 32 * cap)⟩
    let powNext := if bit then powCur * gamma else powCur
    let claimNext := if bit then claimCur + yVal * powCur else claimCur
    let steps := if bit then 42 + 2 * gfMulStepCount else 7
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if cap + 1 = 16 then 260 else 218)) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (cap + 1) ∧
      readDigest s' (scratchState + offTmpD) = powNext.bits ∧
      readDigest s' (scratchState + offClaim) = claimNext.bits ∧
      readDigest s' (scratchW0 + 32 * cap) =
        (if bit then powCur.bits else readDigest s (scratchW0 + 32 * cap)) ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
        r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x20 → r ≠ .x22 →
        r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchState + offClaim ∨ scratchState + offClaim + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpC ∨ scratchState + offTmpC + 64 ≤ w.toNat) →
        (w.toNat < scratchW0 + 32 * cap ∨ scratchW0 + 32 * cap + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .check) steps s false = pure ⟨.unfinished, s', steps, 0⟩ := by
  intro bit yVal powNext claimNext steps
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 218..220: cm1BitInstrs
  have hbit_ex := execute_linear_block (submission.image .check) 218 cm1BitInstrs s false
    (check_slice_of_chunk (sub := cm1BitInstrs) hasSlice_chunkM1Rdx 0 (by decide) (by decide)) hpc
    (by intro i hi; simp only [cm1BitInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1BitInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, cm1BitInstrs,
            memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x308
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
            (by unfold scratchState; omega)
        · rfl
        · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cm1BitInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show cm1BitInstrs.length = 3 from rfl, ← hs1_def] at hbit_ex
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 221) := by
    simp only [hs1_def, cm1BitInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, cm1BitInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → s1.getReg r = s.getReg r := fun r h6 => by
    simp only [hs1_def, cm1BitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, not_false_eq_true]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 (if bit then 1 else 0) := by
    have hdiv_lt : mask / 2 ^ cap < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    simp only [hs1_def, cm1BitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, hx20, signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq,
      show s.getMem (BitVec.ofNat 64 (scratchState + 0x308)) = BitVec.ofNat 64 mask from hmaskM,
      bv_ushr_reg mask cap (by omega) (by omega),
      signExtend12_ofNat_lt 1 (by omega),
      bv_and_one (mask / 2 ^ cap) hdiv_lt]
    rw [hmaskBit ⟨cap, hcap⟩]
  -- 221: BEQ x6 x0 0x90#13 (+36 -> 257 if bit=false, 222 if bit=true)
  have hf221 := check_fetch_of_chunk hasSlice_chunkM1Rdx 3 (.BEQ .x6 .x0 0x90#13) s1
    (by decide) (by decide) hs1_pc
  have h221 := execute_step_base _ s1 false (.BEQ .x6 .x0 0x90#13) hf221 rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BEQ .x6 .x0 0x90#13) := ⟨_, rfl⟩
  rw [← hs2_def] at h221
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def, execBr_BEQ_mem, hs1_mem]
  have hs2_reg : ∀ r : Reg, r ≠ .x6 → s2.getReg r = s.getReg r := fun r h6 => by
    rw [hs2_def, execBr_BEQ_reg, hs1_reg r h6]
  have hpre4 : execute (submission.image .check) 4 s false = pure ⟨.unfinished, s2, 4, 0⟩ :=
    exec_comp_pure 3 1 s s1 s2 .unfinished 3 1 hbit_ex h221
  cases hbit : bit
  · -- bit = false -> 257..259
    have hbeq : (s1.getReg .x6 == s1.getReg .x0) = true := by rw [hs1_x6, hbit, getReg_x0']; rfl
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 257) := by
      rw [hs2_def, execBr_BEQ_pc_t s1 .x6 .x0 0x90#13 hbeq, hs1_pc]; decide
    rcases execute_cm1RdxEnd cap hcap s2 hs2_pc (by rw [hs2_reg .x20 (by decide), hx20]) with
      ⟨s3, hs3_pc, hs3_mem, hs3_x20, hs3_reg, hs3_ex⟩
    refine ⟨s3, hs3_pc, hs3_x20, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [powNext, hbit, Bool.false_eq_true, ↓reduceIte]
      rw [readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem, hs2_mem]), hpowM]
    · simp only [claimNext, hbit, Bool.false_eq_true, ↓reduceIte]
      rw [readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem, hs2_mem]), hclmM]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      exact readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem, hs2_mem])
    · intro r _ _ h6 _ _ _ _ _ _ _ _ _ h20 _ _ _ _ _
      rw [hs3_reg r h6 h20, hs2_reg r h6]
    · intro w _ _ _; simp only [MachineState.getMem, hs3_mem, hs2_mem]
    · simp only [steps, hbit, Bool.false_eq_true, ↓reduceIte]
      exact exec_comp_pure 4 3 s s2 s3 .unfinished 4 3 hpre4 hs3_ex
  · -- bit = true -> 222..256 + 257..259
    have hbeq : (s1.getReg .x6 == s1.getReg .x0) = false := by rw [hs1_x6, hbit, getReg_x0']; rfl
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 222) := by
      rw [hs2_def, execBr_BEQ_pc_f s1 .x6 .x0 0x90#13 hbeq, hs1_pc]; decide
    -- 222..223: x22 := scratchW0 + 32 * cap
    have h222 := execute_linear_block (submission.image .check) 222 cm1RdxW0AddrInstrs s2 false
      (check_slice_of_chunk (sub := cm1RdxW0AddrInstrs) hasSlice_chunkM1Rdx 4 (by decide) (by decide)) hs2_pc
      (by intro i hi; simp only [cm1RdxW0AddrInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> rfl)
      (by intro k hk; simp only [cm1RdxW0AddrInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k <;> rfl)
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cm1RdxW0AddrInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
    rw [show cm1RdxW0AddrInstrs.length = 2 from rfl, ← hs3_def] at h222
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 224) := by
      simp only [hs3_def, cm1RdxW0AddrInstrs, List.foldl, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
    have hs3_mem : s3.mem = s.mem := by
      simp only [hs3_def, cm1RdxW0AddrInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem', hs2_mem]
    have hs3_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x22 → s3.getReg r = s.getReg r := fun r h6 h22 => by
      have h1 : s3.getReg r = s2.getReg r := by
        simp only [hs3_def, cm1RdxW0AddrInstrs, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_ne', ne_eq, h6, h22, not_false_eq_true]
      rw [h1, hs2_reg r h6]
    have hs3_x22 : s3.getReg .x22 = BitVec.ofNat 64 (scratchW0 + 32 * cap) := by
      have hx20_2 : s2.getReg .x20 = BitVec.ofNat 64 cap := by rw [hs2_reg .x20 (by decide), hx20]
      simp only [hs3_def, cm1RdxW0AddrInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hx20_2, bv_shl_k cap 5 (by omega), show 2 ^ 5 = 32 from rfl,
        signExtend12_ofNat_lt 0x400 (by omega), add_ofNat_eq]
      rw [show cap * 32 + 0x400 = scratchW0 + 32 * cap by unfold scratchW0; omega]
    -- 224..231: copyDigest x3 x22 0x1e0 0 (offTmpD -> scratchW0 + 32*cap)
    rcases execute_copyDigest_post (submission.image .check) 224 .x3 .x22 0x1e0 0
      scratchState (scratchW0 + 32 * cap) s3
      (check_slice_of_chunk hasSlice_chunkM1Rdx 6 (by decide) (by decide)) hs3_pc
      (by rw [hs3_reg .x3 (by decide) (by decide), hx3]) hs3_x22
      (by decide) (by decide) (by decide) (by decide)
      (by unfold scratchState; omega) (by unfold scratchW0; omega)
      (by decide) (by decide) (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchW0; omega)
      (by right; left; unfold scratchW0 scratchState; omega) with
      ⟨s4, hs4_pc, hs4_rd_raw, hs4_reg, hs4_mem, hs4_ex⟩
    have hs4_w0 : readDigest s4 (scratchW0 + 32 * cap) = powCur.bits := by
      rw [show scratchW0 + 32 * cap = scratchW0 + 32 * cap + 0 from rfl, hs4_rd_raw]
      rw [readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem])]; exact hpowM
    -- 232..235: args for gfMulSub (yVal * powCur -> offTmpC)
    have h232 := execute_linear_block (submission.image .check) 232 cm1RdxMul1ArgsInstrs s4 false
      (check_slice_of_chunk (sub := cm1RdxMul1ArgsInstrs) hasSlice_chunkM1Rdx 14 (by decide) (by decide)) hs4_pc
      (by intro i hi; simp only [cm1RdxMul1ArgsInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [cm1RdxMul1ArgsInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k <;> rfl)
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cm1RdxMul1ArgsInstrs.foldl execInstrBr s4 := ⟨_, rfl⟩
    rw [show cm1RdxMul1ArgsInstrs.length = 4 from rfl, ← hs5_def] at h232
    have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 236) := by
      simp only [hs5_def, cm1RdxMul1ArgsInstrs, List.foldl, execInstrBr, setPC_pc', hs4_pc, pc_add_four]
    have hs5_mem : s5.mem = s4.mem := by
      simp only [hs5_def, cm1RdxMul1ArgsInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs5_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → s5.getReg r = s4.getReg r :=
      fun r h6 h10 h11 h12 => by
        simp only [hs5_def, cm1RdxMul1ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_ne', ne_eq, h6, h10, h11, h12, not_false_eq_true]
    have hs4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState := by
      rw [hs4_reg .x3 (by decide), hs3_reg .x3 (by decide) (by decide), hx3]
    have hs4_x20 : s4.getReg .x20 = BitVec.ofNat 64 cap := by
      rw [hs4_reg .x20 (by decide), hs3_reg .x20 (by decide) (by decide), hx20]
    have hs5_x10 : s5.getReg .x10 = BitVec.ofNat 64 (scratchY0 + 32 * cap) := by
      simp only [hs5_def, cm1RdxMul1ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hs4_x20, bv_shl_k cap 5 (by omega), show 2 ^ 5 = 32 from rfl,
        signExtend12_ofNat_lt 0x200 (by omega), add_ofNat_eq]
      rw [show cap * 32 + 0x200 = scratchY0 + 32 * cap by unfold scratchY0; omega]
    have hs5_x11 : s5.getReg .x11 = BitVec.ofNat 64 (scratchState + offTmpD) := by
      simp only [hs5_def, cm1RdxMul1ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hs4_x3, signExtend12_ofNat_lt 0x1e0 (by omega), add_ofNat_eq]; rfl
    have hs5_x12 : s5.getReg .x12 = BitVec.ofNat 64 (scratchState + offTmpC) := by
      simp only [hs5_def, cm1RdxMul1ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hs4_x3, signExtend12_ofNat_lt 0x1c0 (by omega), add_ofNat_eq]; rfl
    -- 236: JAL x1 0xadc#21 -> 931 (ret 237)
    have hf236 := check_fetch_of_chunk hasSlice_chunkM1Rdx 18 (.JAL .x1 0xadc#21) s5
      (by decide) (by decide) hs5_pc
    have h236 := execute_step_base _ s5 false (.JAL .x1 0xadc#21) hf236 rfl rfl
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = execInstrBr s5 (.JAL .x1 0xadc#21) := ⟨_, rfl⟩
    rw [← hs6_def] at h236
    have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 931) := by
      rw [hs6_def]; simp only [execInstrBr, setPC_pc', hs5_pc]; decide
    have hs6_x1 : s6.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 237) := by
      rw [hs6_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
        ne_eq, reduceCtorEq, not_false_eq_true, hs5_pc]; decide
    have hs6_mem : s6.mem = s4.mem := by
      rw [hs6_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem', hs5_mem]
    have hs6_reg : ∀ r : Reg, r ≠ .x1 → s6.getReg r = s5.getReg r := fun r h1 => by
      rw [hs6_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h1]
    -- gfMulSub #1: offTmpC := yVal * powCur
    rcases execute_gfMulSub (submission.image .check) 931 (scratchY0 + 32 * cap)
      (scratchState + offTmpD) (scratchState + offTmpC) 237 s6 false
      check_hasVcrLibFull.toBasic hs6_pc hs6_x1 (by omega)
      (by rw [hs6_reg .x10 (by decide), hs5_x10])
      (by rw [hs6_reg .x11 (by decide), hs5_x11])
      (by rw [hs6_reg .x12 (by decide), hs5_x12])
      (by unfold scratchY0; omega) (by rw [hMB]; unfold scratchY0; omega)
      (by unfold scratchState offTmpD; omega) (by rw [hMB]; unfold scratchState offTmpD; omega)
      (by unfold scratchState offTmpC; omega) (by rw [hMB]; unfold scratchState offTmpC; omega) with
      ⟨s7, hs7_post, hs7_ex⟩
    have hs6_y : readDigest s6 (scratchY0 + 32 * cap) = yVal.bits := by
      apply readDigest_congr; intro j hj
      have h1 : s6.getMem (BitVec.ofNat 64 (scratchY0 + 32 * cap + 8 * j)) =
          s4.getMem (BitVec.ofNat 64 (scratchY0 + 32 * cap + 8 * j)) := by
        simp only [MachineState.getMem, hs6_mem]
      rw [h1, hs4_mem _ (by left; have hlt : scratchY0 + 32 * cap + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
                            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchY0 scratchW0; omega)]
      simp only [MachineState.getMem, hs3_mem]
    have hs6_pow : readDigest s6 (scratchState + offTmpD) = powCur.bits := by
      have hpres : readDigest s6 (scratchState + offTmpD) = readDigest s (scratchState + offTmpD) :=
        readDigest_congr _ _ _ (fun j hj => by
          have h1 : s6.getMem (BitVec.ofNat 64 (scratchState + offTmpD + 8 * j)) =
              s4.getMem (BitVec.ofNat 64 (scratchState + offTmpD + 8 * j)) := by
            simp only [MachineState.getMem, hs6_mem]
          rw [h1, hs4_mem _ (by right; have hlt : scratchState + offTmpD + 8 * j < 2 ^ 64 := by unfold scratchState offTmpD; omega
                                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchState offTmpD scratchW0; omega)]
          simp only [MachineState.getMem, hs3_mem])
      rw [hpres, hpowM]
    have hs7_tmpC : readDigest s7 (scratchState + offTmpC) = (yVal * powCur).bits := by
      have hd := hs7_post.digest_eq
      rw [hs6_y, hs6_pow] at hd; exact hd
    -- 237..252: xorDigest x3 x3 x3 0xe0 0x1c0 0xe0 (offClaim ^= offTmpC)
    have hs7_x3 : s7.getReg .x3 = BitVec.ofNat 64 scratchState := by
      rw [hs7_post.reg_pres .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs6_reg .x3 (by decide), hs5_reg .x3 (by decide) (by decide) (by decide) (by decide), hs4_x3]
    rcases execute_xorDigest_post (submission.image .check) 237 .x3 .x3 .x3
      0xe0 0x1c0 0xe0 scratchState scratchState scratchState s7
      (check_slice_of_chunk hasSlice_chunkM1Rdx 19 (by decide) (by decide)) hs7_post.pc_eq
      hs7_x3 hs7_x3 hs7_x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      (by decide) (by decide) (by decide)
      (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
      (by rw [hMB]; unfold scratchState; omega)
      (by right; right; rfl) (by right; left; omega) with
      ⟨s8, hs8_pc, hs8_rd_raw, hs8_reg, hs8_mem, hs8_ex⟩
    have hs7_claim : readDigest s7 (scratchState + offClaim) = claimCur.bits := by
      have hpres : readDigest s7 (scratchState + offClaim) = readDigest s (scratchState + offClaim) :=
        readDigest_congr _ _ _ (fun j hj => by
          rw [hs7_post.mem_pres _ (by left; have hlt : scratchState + offClaim + 8 * j < 2 ^ 64 := by unfold scratchState offClaim; omega
                                      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold offClaim offTmpC; omega)]
          have h1 : s6.getMem (BitVec.ofNat 64 (scratchState + offClaim + 8 * j)) =
              s4.getMem (BitVec.ofNat 64 (scratchState + offClaim + 8 * j)) := by
            simp only [MachineState.getMem, hs6_mem]
          rw [h1, hs4_mem _ (by right; have hlt : scratchState + offClaim + 8 * j < 2 ^ 64 := by unfold scratchState offClaim; omega
                                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchState offClaim scratchW0; omega)]
          simp only [MachineState.getMem, hs3_mem])
      rw [hpres, hclmM]
    have hs8_claim : readDigest s8 (scratchState + offClaim) = (claimCur + yVal * powCur).bits := by
      change readDigest s8 (scratchState + 0xe0) = _
      rw [hs8_rd_raw, show scratchState + 0xe0 = scratchState + offClaim from rfl,
          show scratchState + 0x1c0 = scratchState + offTmpC from rfl,
          hs7_claim, hs7_tmpC, GF256.add_bits]
    -- 253..255: args for gfMulSub #2 (offTmpD * offGamma -> offTmpD)
    have h253 := execute_linear_block (submission.image .check) 253 cm1RdxMul2ArgsInstrs s8 false
      (check_slice_of_chunk (sub := cm1RdxMul2ArgsInstrs) hasSlice_chunkM1Rdx 35 (by decide) (by decide)) hs8_pc
      (by intro i hi; simp only [cm1RdxMul2ArgsInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [cm1RdxMul2ArgsInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k <;> rfl)
    obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cm1RdxMul2ArgsInstrs.foldl execInstrBr s8 := ⟨_, rfl⟩
    rw [show cm1RdxMul2ArgsInstrs.length = 3 from rfl, ← hs9_def] at h253
    have hs9_pc : s9.pc = BitVec.ofNat 64 (0x1000 + 4 * 256) := by
      simp only [hs9_def, cm1RdxMul2ArgsInstrs, List.foldl, execInstrBr, setPC_pc', hs8_pc, pc_add_four]
    have hs9_mem : s9.mem = s8.mem := by
      simp only [hs9_def, cm1RdxMul2ArgsInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs9_reg : ∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → s9.getReg r = s8.getReg r :=
      fun r h10 h11 h12 => by
        simp only [hs9_def, cm1RdxMul2ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_ne', ne_eq, h10, h11, h12, not_false_eq_true]
    have hs8_x3 : s8.getReg .x3 = BitVec.ofNat 64 scratchState := by
      rw [hs8_reg .x3 (by decide) (by decide), hs7_x3]
    have hs9_x10 : s9.getReg .x10 = BitVec.ofNat 64 (scratchState + offTmpD) := by
      simp only [hs9_def, cm1RdxMul2ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hs8_x3, signExtend12_ofNat_lt 0x1e0 (by omega), add_ofNat_eq]; rfl
    have hs9_x11 : s9.getReg .x11 = BitVec.ofNat 64 (scratchState + offGamma) := by
      simp only [hs9_def, cm1RdxMul2ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hs8_x3, signExtend12_ofNat_lt 0x20 (by omega), add_ofNat_eq]; rfl
    have hs9_x12 : s9.getReg .x12 = BitVec.ofNat 64 (scratchState + offTmpD) := by
      simp only [hs9_def, cm1RdxMul2ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hs8_x3, signExtend12_ofNat_lt 0x1e0 (by omega), add_ofNat_eq]; rfl
    -- 256: JAL x1 0xa8c#21 -> 931 (ret 257)
    have hf256 := check_fetch_of_chunk hasSlice_chunkM1Rdx 38 (.JAL .x1 0xa8c#21) s9
      (by decide) (by decide) hs9_pc
    have h256 := execute_step_base _ s9 false (.JAL .x1 0xa8c#21) hf256 rfl rfl
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = execInstrBr s9 (.JAL .x1 0xa8c#21) := ⟨_, rfl⟩
    rw [← hs10_def] at h256
    have hs10_pc : s10.pc = BitVec.ofNat 64 (0x1000 + 4 * 931) := by
      rw [hs10_def]; simp only [execInstrBr, setPC_pc', hs9_pc]; decide
    have hs10_x1 : s10.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 257) := by
      rw [hs10_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
        ne_eq, reduceCtorEq, not_false_eq_true, hs9_pc]; decide
    have hs10_mem : s10.mem = s8.mem := by
      rw [hs10_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem', hs9_mem]
    have hs10_reg : ∀ r : Reg, r ≠ .x1 → s10.getReg r = s9.getReg r := fun r h1 => by
      rw [hs10_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h1]
    -- gfMulSub #2: offTmpD := powCur * gamma
    rcases execute_gfMulSub (submission.image .check) 931 (scratchState + offTmpD)
      (scratchState + offGamma) (scratchState + offTmpD) 257 s10 false
      check_hasVcrLibFull.toBasic hs10_pc hs10_x1 (by omega)
      (by rw [hs10_reg .x10 (by decide), hs9_x10])
      (by rw [hs10_reg .x11 (by decide), hs9_x11])
      (by rw [hs10_reg .x12 (by decide), hs9_x12])
      (by unfold scratchState offTmpD; omega) (by rw [hMB]; unfold scratchState offTmpD; omega)
      (by unfold scratchState offGamma; omega) (by rw [hMB]; unfold scratchState offGamma; omega)
      (by unfold scratchState offTmpD; omega) (by rw [hMB]; unfold scratchState offTmpD; omega) with
      ⟨s11, hs11_post, hs11_ex⟩
    have hs10_pow : readDigest s10 (scratchState + offTmpD) = powCur.bits := by
      have hpres : readDigest s10 (scratchState + offTmpD) = readDigest s6 (scratchState + offTmpD) :=
        readDigest_congr _ _ _ (fun j hj => by
          have h1 : s10.getMem (BitVec.ofNat 64 (scratchState + offTmpD + 8 * j)) =
              s8.getMem (BitVec.ofNat 64 (scratchState + offTmpD + 8 * j)) := by
            simp only [MachineState.getMem, hs10_mem]
          rw [h1,
              hs8_mem _ (by right; have hlt : scratchState + offTmpD + 8 * j < 2 ^ 64 := by unfold scratchState offTmpD; omega
                            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold offTmpD; omega),
              hs7_post.mem_pres _ (by right; have hlt : scratchState + offTmpD + 8 * j < 2 ^ 64 := by unfold scratchState offTmpD; omega
                                      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold offTmpD offTmpC; omega)])
      rw [hpres, hs6_pow]
    have hs10_gam : readDigest s10 (scratchState + offGamma) = gamma.bits := by
      have hpres : readDigest s10 (scratchState + offGamma) = readDigest s (scratchState + offGamma) :=
        readDigest_congr _ _ _ (fun j hj => by
          have h1 : s10.getMem (BitVec.ofNat 64 (scratchState + offGamma + 8 * j)) =
              s8.getMem (BitVec.ofNat 64 (scratchState + offGamma + 8 * j)) := by
            simp only [MachineState.getMem, hs10_mem]
          rw [h1,
              hs8_mem _ (by left; have hlt : scratchState + offGamma + 8 * j < 2 ^ 64 := by unfold scratchState offGamma; omega
                            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold offGamma; omega),
              hs7_post.mem_pres _ (by left; have hlt : scratchState + offGamma + 8 * j < 2 ^ 64 := by unfold scratchState offGamma; omega
                                      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold offGamma offTmpC; omega)]
          have h2 : s6.getMem (BitVec.ofNat 64 (scratchState + offGamma + 8 * j)) =
              s4.getMem (BitVec.ofNat 64 (scratchState + offGamma + 8 * j)) := by
            simp only [MachineState.getMem, hs6_mem]
          rw [h2, hs4_mem _ (by right; have hlt : scratchState + offGamma + 8 * j < 2 ^ 64 := by unfold scratchState offGamma; omega
                                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchState offGamma scratchW0; omega)]
          simp only [MachineState.getMem, hs3_mem])
      rw [hpres, hgamM]
    have hs11_pow : readDigest s11 (scratchState + offTmpD) = (powCur * gamma).bits := by
      have hd := hs11_post.digest_eq
      rw [hs10_pow, hs10_gam] at hd; exact hd
    -- 257..259: loop end
    rcases execute_cm1RdxEnd cap hcap s11 hs11_post.pc_eq
      (by rw [hs11_post.reg_pres .x20 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs10_reg .x20 (by decide), hs9_reg .x20 (by decide) (by decide) (by decide),
              hs8_reg .x20 (by decide) (by decide),
              hs7_post.reg_pres .x20 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs6_reg .x20 (by decide), hs5_reg .x20 (by decide) (by decide) (by decide) (by decide),
              hs4_x20]) with
      ⟨s12, hs12_pc, hs12_mem, hs12_x20, hs12_reg, hs12_ex⟩
    -- Memory preservation helper
    have hs12_from_s4 : ∀ w : Word,
        (w.toNat < scratchState + offClaim ∨ scratchState + offClaim + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpC ∨ scratchState + offTmpC + 64 ≤ w.toNat) →
        s12.getMem w = s4.getMem w := by
      intro w hwCl hwCD
      have h1 : s12.getMem w = s11.getMem w := by simp only [MachineState.getMem, hs12_mem]
      have h2 : s11.getMem w = s10.getMem w := hs11_post.mem_pres w (by unfold offTmpC at hwCD; unfold offTmpD; omega)
      have h3 : s10.getMem w = s8.getMem w := by simp only [MachineState.getMem, hs10_mem]
      have h4 : s8.getMem w = s7.getMem w := hs8_mem w (by unfold offClaim at hwCl; exact hwCl)
      have h5 : s7.getMem w = s6.getMem w := hs7_post.mem_pres w (by omega)
      have h6 : s6.getMem w = s4.getMem w := by simp only [MachineState.getMem, hs6_mem]
      rw [h1, h2, h3, h4, h5, h6]
    -- Compose execution: 4 + 2 + 8 + 4 + 1 + G + 16 + 3 + 1 + G + 3 = 42 + 2 * G
    have hex : execute (submission.image .check) (42 + 2 * gfMulStepCount) s false =
        pure ⟨.unfinished, s12, 42 + 2 * gfMulStepCount, 0⟩ := by
      have ha : execute (submission.image .check) 19 s false = pure ⟨.unfinished, s6, 19, 0⟩ := by
        have h1 := exec_comp_pure 4 2 s s2 s3 .unfinished 4 2 hpre4 h222
        have h2 := exec_comp_pure 6 8 s s3 s4 .unfinished 6 8 h1 hs4_ex
        have h3 := exec_comp_pure 14 4 s s4 s5 .unfinished 14 4 h2 h232
        exact exec_comp_pure 18 1 s s5 s6 .unfinished 18 1 h3 h236
      have hb : execute (submission.image .check) 20 s7 false = pure ⟨.unfinished, s10, 20, 0⟩ := by
        have h1 := exec_comp_pure 16 3 s7 s8 s9 .unfinished 16 3 hs8_ex h253
        exact exec_comp_pure 19 1 s7 s9 s10 .unfinished 19 1 h1 h256
      have h1 := exec_comp_pure 19 gfMulStepCount s s6 s7 .unfinished 19 gfMulStepCount ha hs7_ex
      have h2 := exec_comp_pure (19 + gfMulStepCount) 20 s s7 s10 .unfinished (19 + gfMulStepCount) 20 h1 hb
      have h3 := exec_comp_pure (19 + gfMulStepCount + 20) gfMulStepCount s s10 s11 .unfinished
        (19 + gfMulStepCount + 20) gfMulStepCount h2 hs11_ex
      have h4 := exec_comp_pure (19 + gfMulStepCount + 20 + gfMulStepCount) 3 s s11 s12 .unfinished
        (19 + gfMulStepCount + 20 + gfMulStepCount) 3 h3 hs12_ex
      rw [show 19 + gfMulStepCount + 20 + gfMulStepCount + 3 = 42 + 2 * gfMulStepCount by omega] at h4
      exact h4
    refine ⟨s12, hs12_pc, hs12_x20, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [powNext, hbit, ↓reduceIte]
      rw [readDigest_congr s12 s11 _ (fun _ _ => by simp only [MachineState.getMem, hs12_mem]), hs11_pow]
    · simp only [claimNext, hbit, ↓reduceIte]
      rw [readDigest_congr s12 s8 _ (fun j hj => by
        have h1 : s12.getMem (BitVec.ofNat 64 (scratchState + offClaim + 8 * j)) =
            s11.getMem (BitVec.ofNat 64 (scratchState + offClaim + 8 * j)) := by
          simp only [MachineState.getMem, hs12_mem]
        rw [h1, hs11_post.mem_pres _ (by left; have hlt : scratchState + offClaim + 8 * j < 2 ^ 64 := by unfold scratchState offClaim; omega
                                         simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold offClaim offTmpD; omega)]
        simp only [MachineState.getMem, hs10_mem]), hs8_claim]
    · simp only [hbit, ↓reduceIte]
      rw [readDigest_congr s12 s4 _ (fun j hj => hs12_from_s4 _
        (by left; have hlt : scratchW0 + 32 * cap + 8 * j < 2 ^ 64 := by unfold scratchW0; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchW0 scratchState offClaim; omega)
        (by left; have hlt : scratchW0 + 32 * cap + 8 * j < 2 ^ 64 := by unfold scratchW0; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchW0 scratchState offTmpC; omega)), hs4_w0]
    · intro r h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31
      rw [hs12_reg r h6 h20,
          hs11_post.reg_pres r h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
          hs10_reg r h1, hs9_reg r h10 h11 h12, hs8_reg r h6 h7,
          hs7_post.reg_pres r h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
          hs6_reg r h1, hs5_reg r h6 h10 h11 h12, hs4_reg r h6, hs3_reg r h6 h22]
    · intro w hwCl hwCD hwW0
      rw [hs12_from_s4 w hwCl hwCD, hs4_mem w (by simp only [Nat.add_zero]; exact hwW0)]
      simp only [MachineState.getMem, hs3_mem]
    · simp only [steps, hbit, ↓reduceIte]; exact hex

private theorem execute_cm1RdxLoop
    (p : Fin 16 → Bool) (mask : Nat) (hmaskLt : mask < 2 ^ 16)
    (hmaskBit : ∀ v : Fin 16, (mask / 2 ^ v.val) &&& 1 = if p v then 1 else 0)
    (y : Fin 16 → GF256) (gamma : GF256) :
    ∀ rem, rem < 16 →
    ∀ s : MachineState,
      let start := 15 - rem
      let k0 := (capsBefore p start).length
      let claims0 := (capsBefore p start).map (fun c => (c, y c))
      let claimsAll := (capsOf p).map (fun c => (c, y c))
      let remT := (capsOf p).length - k0
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 218) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x20 = BitVec.ofNat 64 start →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 mask →
      readDigest s (scratchState + offGamma) = gamma.bits →
      readDigest s (scratchState + offTmpD) = (gamma ^ k0).bits →
      readDigest s (scratchState + offClaim) = (rdxTarget claims0 gamma).bits →
      (∀ c (hc : c < 16), p ⟨c, hc⟩ = true → readDigest s (scratchY0 + 32 * c) = (y ⟨c, hc⟩).bits) →
      (∀ c (hc : c < 16), start ≤ c → readDigest s (scratchW0 + 32 * c) = (0 : GF256).bits) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 260) ∧
        readDigest s' (scratchState + offClaim) = (rdxTarget claimsAll gamma).bits ∧
        (∀ c (hc : c < 16), start ≤ c →
          readDigest s' (scratchW0 + 32 * c) =
            (if p ⟨c, hc⟩ then (gamma ^ (capsBefore p c).length).bits else (0 : GF256).bits)) ∧
        (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
          r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x20 → r ≠ .x22 →
          r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
        (∀ w : Word,
          (w.toNat < scratchState + offClaim ∨ scratchState + offClaim + 32 ≤ w.toNat) →
          (w.toNat < scratchState + offTmpC ∨ scratchState + offTmpC + 64 ≤ w.toNat) →
          (w.toNat < scratchW0 + 32 * start ∨ scratchW0 + 512 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        execute (submission.image .check) (7 * (rem + 1) + (35 + 2 * gfMulStepCount) * remT) s false =
          pure ⟨.unfinished, s', 7 * (rem + 1) + (35 + 2 * gfMulStepCount) * remT, 0⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ s start k0 claims0 claimsAll remT hpc hx3 hx20 hmaskM hgamM hpowM hclmM hyM hw0M
    have hstart : start = 15 := rfl
    have hk0_eq : k0 = (capsBefore p 15).length := rfl
    have hlen16 := capsBefore_length_succ p 15 (by omega)
    rw [show (15 : Nat) + 1 = 16 from rfl, capsBefore_16] at hlen16
    have hcb16 := capsBefore_succ p 15 (by omega)
    rw [show (15 : Nat) + 1 = 16 from rfl, capsBefore_16] at hcb16
    rcases execute_cm1RdxIter p mask hmaskLt hmaskBit 15 (by omega) gamma (gamma ^ k0)
      (rdxTarget claims0 gamma) s hpc hx3 (by rw [hx20, hstart]) hmaskM hgamM hpowM hclmM with
      ⟨s1, hs1_pc, _, _, hs1_clm, hs1_w0, hs1_reg, hs1_mem, hs1_ex⟩
    simp only [show (15 : Nat) + 1 = 16 from rfl, ↓reduceIte] at hs1_pc
    refine ⟨s1, hs1_pc, ?_, ?_, hs1_reg, ?_, ?_⟩
    · cases hp : p ⟨15, by omega⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hs1_clm hcb16
        rw [hs1_clm]; dsimp only [claims0, claimsAll]; rw [hstart, hcb16]
      · simp only [hp, ↓reduceIte] at hs1_clm hcb16
        rw [hs1_clm, hyM 15 (by omega) hp]
        dsimp only [claims0, claimsAll]
        rw [hstart, hcb16, List.map_append, List.map_singleton, rdxTarget_append_singleton, List.length_map, hk0_eq]
    · intro c hc hge
      have hc15 : c = 15 := by dsimp only [start] at hge; omega
      rcases hc15 with rfl
      rw [hs1_w0, hw0M 15 (by omega) (by dsimp only [start]; omega), hk0_eq]
    · intro w hwCl hwCD hwW0
      exact hs1_mem w hwCl hwCD (by
        rcases hwW0 with h | h
        · left; exact h
        · right; omega)
    · cases hp : p ⟨15, by omega⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs1_ex hlen16
        have hrt : remT = 0 := by dsimp only [remT]; rw [hk0_eq]; omega
        rw [hrt]; simpa using hs1_ex
      · simp only [hp, ↓reduceIte] at hs1_ex hlen16
        have hrt : remT = 1 := by dsimp only [remT]; rw [hk0_eq]; omega
        rw [hrt]
        rw [show 7 * (0 + 1) + (35 + 2 * gfMulStepCount) * 1 = 42 + 2 * gfMulStepCount by omega]
        exact hs1_ex
  | succ rem' ih =>
    intro hrem s start k0 claims0 claimsAll remT hpc hx3 hx20 hmaskM hgamM hpowM hclmM hyM hw0M
    have hstart_lt : start < 16 := by dsimp only [start]; omega
    have hstart_succ : start + 1 = 15 - rem' := by dsimp only [start]; omega
    have hlen_s := capsBefore_length_succ p start hstart_lt
    have hcb_s := capsBefore_succ p start hstart_lt
    rcases execute_cm1RdxIter p mask hmaskLt hmaskBit start hstart_lt gamma (gamma ^ k0)
      (rdxTarget claims0 gamma) s hpc hx3 hx20 hmaskM hgamM hpowM hclmM with
      ⟨s1, hs1_pc, hs1_x20, hs1_pow, hs1_clm, hs1_w0, hs1_reg, hs1_mem, hs1_ex⟩
    have hne16 : start + 1 ≠ 16 := by omega
    simp only [hne16, ↓reduceIte] at hs1_pc
    have hs1_mask : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 mask := by
      have htn : (BitVec.ofNat 64 (scratchState + offSavedMask) : Word).toNat = scratchState + offSavedMask := by
        have hlt : scratchState + offSavedMask < 2 ^ 64 := by unfold scratchState offSavedMask; omega
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rw [hs1_mem _
        (by right; rw [htn]; unfold offSavedMask offClaim; omega)
        (by right; rw [htn]; unfold offSavedMask offTmpC; omega)
        (by right; rw [htn]; unfold scratchState offSavedMask scratchW0; omega), hmaskM]
    have hs1_gam : readDigest s1 (scratchState + offGamma) = gamma.bits := by
      have hpres : readDigest s1 (scratchState + offGamma) = readDigest s (scratchState + offGamma) :=
        readDigest_congr _ _ _ (fun j hj => hs1_mem _
          (by left; have hlt : scratchState + offGamma + 8 * j < 2 ^ 64 := by unfold scratchState offGamma; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold offGamma offClaim; omega)
          (by left; have hlt : scratchState + offGamma + 8 * j < 2 ^ 64 := by unfold scratchState offGamma; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold offGamma offTmpC; omega)
          (by right; have hlt : scratchState + offGamma + 8 * j < 2 ^ 64 := by unfold scratchState offGamma; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchState offGamma scratchW0; omega))
      rw [hpres, hgamM]
    have hs1_pow' : readDigest s1 (scratchState + offTmpD) =
        (gamma ^ (capsBefore p (15 - rem')).length).bits := by
      rw [← hstart_succ, hlen_s]
      cases hp : p ⟨start, hstart_lt⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs1_pow ⊢; exact hs1_pow
      · simp only [hp, ↓reduceIte] at hs1_pow ⊢; rw [hs1_pow, pow_succ]
    have hs1_clm' : readDigest s1 (scratchState + offClaim) =
        (rdxTarget ((capsBefore p (15 - rem')).map (fun c => (c, y c))) gamma).bits := by
      rw [← hstart_succ, hcb_s]
      cases hp : p ⟨start, hstart_lt⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hs1_clm ⊢; exact hs1_clm
      · simp only [hp, ↓reduceIte] at hs1_clm ⊢
        rw [hs1_clm, hyM start hstart_lt hp]
        dsimp only [claims0]
        rw [List.map_append, List.map_singleton, rdxTarget_append_singleton, List.length_map]
    have hs1_y : ∀ c (hc : c < 16), p ⟨c, hc⟩ = true →
        readDigest s1 (scratchY0 + 32 * c) = (y ⟨c, hc⟩).bits := by
      intro c hc hp
      have hpres : readDigest s1 (scratchY0 + 32 * c) = readDigest s (scratchY0 + 32 * c) :=
        readDigest_congr _ _ _ (fun j hj => hs1_mem _
          (by left; have hlt : scratchY0 + 32 * c + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchY0 scratchState offClaim; omega)
          (by left; have hlt : scratchY0 + 32 * c + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchY0 scratchState offTmpC; omega)
          (by left; have hlt : scratchY0 + 32 * c + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchY0 scratchW0; omega))
      rw [hpres, hyM c hc hp]
    have hs1_w0_hi : ∀ c (hc : c < 16), 15 - rem' ≤ c →
        readDigest s1 (scratchW0 + 32 * c) = (0 : GF256).bits := by
      intro c hc hge
      have hpres : readDigest s1 (scratchW0 + 32 * c) = readDigest s (scratchW0 + 32 * c) :=
        readDigest_congr _ _ _ (fun j hj => hs1_mem _
          (by left; have hlt : scratchW0 + 32 * c + 8 * j < 2 ^ 64 := by unfold scratchW0; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchW0 scratchState offClaim; omega)
          (by left; have hlt : scratchW0 + 32 * c + 8 * j < 2 ^ 64 := by unfold scratchW0; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchW0 scratchState offTmpC; omega)
          (by right; have hlt : scratchW0 + 32 * c + 8 * j < 2 ^ 64 := by unfold scratchW0; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega))
      rw [hpres, hw0M c hc (by omega)]
    rcases ih (by omega) s1 hs1_pc
      (by rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
      (by rw [hs1_x20, hstart_succ]) hs1_mask hs1_gam hs1_pow' hs1_clm' hs1_y hs1_w0_hi with
      ⟨sf, hsf_pc, hsf_clm, hsf_w0, hsf_reg, hsf_mem, hsf_ex⟩
    refine ⟨sf, hsf_pc, hsf_clm, ?_, ?_, ?_, ?_⟩
    · intro c hc hge
      by_cases heq : c = start
      · have hfin : (⟨c, hc⟩ : Fin 16) = ⟨start, hstart_lt⟩ := Fin.ext heq
        rw [hfin, heq]
        have hpres : readDigest sf (scratchW0 + 32 * start) = readDigest s1 (scratchW0 + 32 * start) :=
          readDigest_congr _ _ _ (fun j hj => hsf_mem _
            (by left; have hlt : scratchW0 + 32 * start + 8 * j < 2 ^ 64 := by unfold scratchW0; omega
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchW0 scratchState offClaim; omega)
            (by left; have hlt : scratchW0 + 32 * start + 8 * j < 2 ^ 64 := by unfold scratchW0; omega
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchW0 scratchState offTmpC; omega)
            (by left; have hlt : scratchW0 + 32 * start + 8 * j < 2 ^ 64 := by unfold scratchW0; omega
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega))
        rw [hpres, hs1_w0, hw0M start hstart_lt (Nat.le_refl _)]
      · exact hsf_w0 c hc (by omega)
    · intro r h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31
      rw [hsf_reg r h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31,
          hs1_reg r h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31]
    · intro w hwCl hwCD hwW0
      have hwW1 : w.toNat < scratchW0 + 32 * (15 - rem') ∨ scratchW0 + 512 ≤ w.toNat := by
        rcases hwW0 with h | h
        · left; omega
        · right; exact h
      have hwW2 : w.toNat < scratchW0 + 32 * start ∨ scratchW0 + 32 * start + 32 ≤ w.toNat := by
        rcases hwW0 with h | h
        · left; exact h
        · right; omega
      rw [hsf_mem w hwCl hwCD hwW1, hs1_mem w hwCl hwCD hwW2]
    · set remT1 := (capsOf p).length - (capsBefore p (15 - rem')).length
      have hk1_le : (capsBefore p (start + 1)).length ≤ (capsOf p).length :=
        capsBefore_length_le p (start + 1)
      have hrt_eq : remT = (if p ⟨start, hstart_lt⟩ then 1 else 0) + remT1 := by
        dsimp only [remT, remT1, k0]; rw [← hstart_succ, hlen_s]
        rw [hlen_s] at hk1_le
        cases hp : p ⟨start, hstart_lt⟩
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
        · simp only [hp, ↓reduceIte] at hk1_le ⊢; omega
      have hst_eq : 7 * (rem' + 1 + 1) + (35 + 2 * gfMulStepCount) * remT =
          (if p ⟨start, hstart_lt⟩ then 42 + 2 * gfMulStepCount else 7) +
            (7 * (rem' + 1) + (35 + 2 * gfMulStepCount) * remT1) := by
        rw [hrt_eq]; cases p ⟨start, hstart_lt⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
        · omega
        · rw [Nat.mul_add (35 + 2 * gfMulStepCount) 1 remT1, Nat.mul_one]; omega
      rw [hst_eq]
      exact exec_comp_pure _ _ s s1 sf .unfinished _ _ hs1_ex hsf_ex

def checkM1RdxSteps (t : Nat) : Nat := 125 + (35 + 2 * gfMulStepCount) * t

private theorem execute_cm1RdxPre (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 208))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState) :
    ∃ s1,
      s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 218) ∧
      s1.getReg .x20 = BitVec.ofNat 64 0 ∧
      readDigest s1 (scratchState + offTmpD) = (1 : GF256).bits ∧
      readDigest s1 (scratchState + offClaim) = (0 : GF256).bits ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s1.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchState + offClaim ∨ scratchState + offClaim + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpD ∨ scratchState + offTmpD + 32 ≤ w.toNat) →
        s1.getMem w = s.getMem w) ∧
      execute (submission.image .check) 10 s false = pure ⟨.unfinished, s1, 10, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hpre := execute_linear_block (submission.image .check) 208 cm1RdxPreInstrs s false
    (check_slice_of_chunk (sub := cm1RdxPreInstrs) hasSlice_chunkM1Caps 56 (by decide) (by decide)) hpc
    (by intro i hi; simp only [cm1RdxPreInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1RdxPreInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1RdxPreInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
            signExtend12_ofNat_lt 0x1e0 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x1e0
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1RdxPreInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
            signExtend12_ofNat_lt 0x1e8 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x1e8
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1RdxPreInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
            signExtend12_ofNat_lt 0x1f0 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x1f0
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1RdxPreInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
            signExtend12_ofNat_lt 0x1f8 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x1f8
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1RdxPreInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
            signExtend12_ofNat_lt 0xe0 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0xe0
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1RdxPreInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
            signExtend12_ofNat_lt 0xe8 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0xe8
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1RdxPreInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
            signExtend12_ofNat_lt 0xf0 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0xf0
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1RdxPreInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
            signExtend12_ofNat_lt 0xf8 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0xf8
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cm1RdxPreInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show cm1RdxPreInstrs.length = 10 from rfl, ← hs1_def] at hpre
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 218) := by
    simp only [hs1_def, cm1RdxPreInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s1.getReg r = s.getReg r := fun r h6 h20 => by
    simp only [hs1_def, cm1RdxPreInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', getReg_setMem', ne_eq, h6, h20, not_false_eq_true]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 0 := by
    simp only [hs1_def, cm1RdxPreInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]
  have hs1_mem_eq : ∀ w : Word,
      s1.getMem w =
        if w = BitVec.ofNat 64 (scratchState + 0xf8) then 0#64
        else if w = BitVec.ofNat 64 (scratchState + 0xf0) then 0#64
        else if w = BitVec.ofNat 64 (scratchState + 0xe8) then 0#64
        else if w = BitVec.ofNat 64 (scratchState + 0xe0) then 0#64
        else if w = BitVec.ofNat 64 (scratchState + 0x1f8) then 0#64
        else if w = BitVec.ofNat 64 (scratchState + 0x1f0) then 0#64
        else if w = BitVec.ofNat 64 (scratchState + 0x1e8) then 0#64
        else if w = BitVec.ofNat 64 (scratchState + 0x1e0) then BitVec.ofNat 64 1
        else s.getMem w := fun w => by
    simp only [hs1_def, cm1RdxPreInstrs, List.foldl, execInstrBr, MachineState.getMem,
      setPC_mem', setReg_mem', getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      getReg_setMem', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
      signExtend12_ofNat_lt 1 (by omega), BitVec.zero_add,
      signExtend12_ofNat_lt 0x1e0 (by omega), signExtend12_ofNat_lt 0x1e8 (by omega),
      signExtend12_ofNat_lt 0x1f0 (by omega), signExtend12_ofNat_lt 0x1f8 (by omega),
      signExtend12_ofNat_lt 0xe0 (by omega), signExtend12_ofNat_lt 0xe8 (by omega),
      signExtend12_ofNat_lt 0xf0 (by omega), signExtend12_ofNat_lt 0xf8 (by omega),
      add_ofNat_eq, setMem_mem_eq]
  have hs1_mem_out : ∀ w : Word,
      (w.toNat < scratchState + offClaim ∨ scratchState + offClaim + 32 ≤ w.toNat) →
      (w.toNat < scratchState + offTmpD ∨ scratchState + offTmpD + 32 ≤ w.toNat) →
      s1.getMem w = s.getMem w := by
    intro w hwCl hwD
    have hne : ∀ off : Nat, (off < offClaim + 32 ∧ offClaim ≤ off ∨ off < offTmpD + 32 ∧ offTmpD ≤ off) →
        w ≠ BitVec.ofNat 64 (scratchState + off) := by
      intro off hoff heq
      have ht := congrArg BitVec.toNat heq
      have hlt : scratchState + off < 2 ^ 64 := by unfold scratchState offClaim offTmpD at *; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
      rcases hoff with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rw [hs1_mem_eq]
    simp only [hne 0xf8 (Or.inl (by unfold offClaim; omega)),
      hne 0xf0 (Or.inl (by unfold offClaim; omega)),
      hne 0xe8 (Or.inl (by unfold offClaim; omega)),
      hne 0xe0 (Or.inl (by unfold offClaim; omega)),
      hne 0x1f8 (Or.inr (by unfold offTmpD; omega)),
      hne 0x1f0 (Or.inr (by unfold offTmpD; omega)),
      hne 0x1e8 (Or.inr (by unfold offTmpD; omega)),
      hne 0x1e0 (Or.inr (by unfold offTmpD; omega)), ↓reduceIte]
  have hne_s : ∀ a b : Nat, a < 512 → b < 512 → a ≠ b →
      (BitVec.ofNat 64 (scratchState + a) : Word) ≠ BitVec.ofNat 64 (scratchState + b) :=
    fun a b ha hb hne => word_ne_of_nat_ne _ _
      (by unfold scratchState; omega) (by unfold scratchState; omega) (by omega)
  have hs1_pow : readDigest s1 (scratchState + offTmpD) = (1 : GF256).bits := by
    rw [show offTmpD = 0x1e0 from rfl]
    unfold readDigest
    simp only [show scratchState + 0x1e0 + 8 = scratchState + 0x1e8 by omega,
      show scratchState + 0x1e0 + 16 = scratchState + 0x1f0 by omega,
      show scratchState + 0x1e0 + 24 = scratchState + 0x1f8 by omega, hs1_mem_eq]
    simp only [hne_s 0x1e0 0xf8 (by omega) (by omega) (by omega),
      hne_s 0x1e0 0xf0 (by omega) (by omega) (by omega),
      hne_s 0x1e0 0xe8 (by omega) (by omega) (by omega),
      hne_s 0x1e0 0xe0 (by omega) (by omega) (by omega),
      hne_s 0x1e0 0x1f8 (by omega) (by omega) (by omega),
      hne_s 0x1e0 0x1f0 (by omega) (by omega) (by omega),
      hne_s 0x1e0 0x1e8 (by omega) (by omega) (by omega),
      hne_s 0x1e8 0xf8 (by omega) (by omega) (by omega),
      hne_s 0x1e8 0xf0 (by omega) (by omega) (by omega),
      hne_s 0x1e8 0xe8 (by omega) (by omega) (by omega),
      hne_s 0x1e8 0xe0 (by omega) (by omega) (by omega),
      hne_s 0x1e8 0x1f8 (by omega) (by omega) (by omega),
      hne_s 0x1e8 0x1f0 (by omega) (by omega) (by omega),
      hne_s 0x1f0 0xf8 (by omega) (by omega) (by omega),
      hne_s 0x1f0 0xf0 (by omega) (by omega) (by omega),
      hne_s 0x1f0 0xe8 (by omega) (by omega) (by omega),
      hne_s 0x1f0 0xe0 (by omega) (by omega) (by omega),
      hne_s 0x1f0 0x1f8 (by omega) (by omega) (by omega),
      hne_s 0x1f8 0xf8 (by omega) (by omega) (by omega),
      hne_s 0x1f8 0xf0 (by omega) (by omega) (by omega),
      hne_s 0x1f8 0xe8 (by omega) (by omega) (by omega),
      hne_s 0x1f8 0xe0 (by omega) (by omega) (by omega), ↓reduceIte]
    exact wordsToDigest_one
  have hs1_clm : readDigest s1 (scratchState + offClaim) = (0 : GF256).bits := by
    rw [show offClaim = 0xe0 from rfl]
    unfold readDigest
    simp only [show scratchState + 0xe0 + 8 = scratchState + 0xe8 by omega,
      show scratchState + 0xe0 + 16 = scratchState + 0xf0 by omega,
      show scratchState + 0xe0 + 24 = scratchState + 0xf8 by omega, hs1_mem_eq]
    simp only [hne_s 0xe0 0xf8 (by omega) (by omega) (by omega),
      hne_s 0xe0 0xf0 (by omega) (by omega) (by omega),
      hne_s 0xe0 0xe8 (by omega) (by omega) (by omega),
      hne_s 0xe8 0xf8 (by omega) (by omega) (by omega),
      hne_s 0xe8 0xf0 (by omega) (by omega) (by omega),
      hne_s 0xf0 0xf8 (by omega) (by omega) (by omega), ↓reduceIte]
    exact wordsToDigest_zero
  exact ⟨s1, hs1_pc, hs1_x20, hs1_pow, hs1_clm, hs1_reg, hs1_mem_out, hpre⟩

private theorem execute_cm1RdxPost (s2 : MachineState)
    (hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 260))
    (hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState) :
    ∃ s3,
      s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 263) ∧
      (∀ r : Reg, r ≠ .x6 → s3.getReg r = s2.getReg r) ∧
      (∀ w : Word,
        s3.getMem w =
          if w = BitVec.ofNat 64 (scratchState + offSavedHalfMsg) then BitVec.ofNat 64 8
          else if w = BitVec.ofNat 64 (scratchState + offSavedRound) then BitVec.ofNat 64 0
          else s2.getMem w) ∧
      execute (submission.image .check) 3 s2 false =
        pure ⟨.unfinished, s3, 3, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hpost := execute_linear_block (submission.image .check) 260 cm1RdxPostInstrs s2 false
    (check_slice_of_chunk (sub := cm1RdxPostInstrs) hasSlice_chunkM1Rdx 42 (by decide) (by decide)) hs2_pc
    (by intro i hi; simp only [cm1RdxPostInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1RdxPostInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, cm1RdxPostInstrs,
            memoryArgumentsValid, memAccess, hs2_x3, signExtend12_ofNat_lt 0x320 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x320
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1RdxPostInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3,
            signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x358
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega))
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cm1RdxPostInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
  rw [show cm1RdxPostInstrs.length = 3 from rfl, ← hs3_def] at hpost
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 263) := by
    simp only [hs3_def, cm1RdxPostInstrs, List.foldl, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  have hs3_reg : ∀ r : Reg, r ≠ .x6 → s3.getReg r = s2.getReg r := fun r h6 => by
    simp only [hs3_def, cm1RdxPostInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', getReg_setMem', ne_eq, h6, not_false_eq_true]
  have hs3_mem_eq : ∀ w : Word,
      s3.getMem w =
        if w = BitVec.ofNat 64 (scratchState + offSavedHalfMsg) then BitVec.ofNat 64 8
        else if w = BitVec.ofNat 64 (scratchState + offSavedRound) then BitVec.ofNat 64 0
        else s2.getMem w := fun w => by
    rw [show offSavedHalfMsg = 0x358 from rfl, show offSavedRound = 0x320 from rfl]
    simp only [hs3_def, cm1RdxPostInstrs, List.foldl, execInstrBr, MachineState.getMem,
      setPC_mem', setReg_mem', getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      getReg_setMem', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3,
      signExtend12_ofNat_lt 8 (by omega), BitVec.zero_add,
      signExtend12_ofNat_lt 0x320 (by omega), signExtend12_ofNat_lt 0x358 (by omega),
      add_ofNat_eq, setMem_mem_eq]
  exact ⟨s3, hs3_pc, hs3_reg, hs3_mem_eq, hpost⟩

private theorem add3_rdx (X : Nat) : 10 + (7 * (15 + 1) + X) + 3 = 125 + X := by omega

theorem execute_check_m1_rdx
    (positions : Positions) (y : Fin 16 → GF256) (gamma : GF256)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 208))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hmaskM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) =
      BitVec.ofNat 64 (touchedMask positions))
    (hgamM : readDigest s (scratchState + offGamma) = gamma.bits)
    (hyM : ∀ c (hc : c < 16), touchedPred positions ⟨c, hc⟩ = true →
      readDigest s (scratchY0 + 32 * c) = (y ⟨c, hc⟩).bits)
    (hw0M : ∀ c (hc : c < 16), readDigest s (scratchW0 + 32 * c) = (0 : GF256).bits) :
    let t := (touchedCaps positions).length
    let claims := (touchedCaps positions).map (fun c => (c, y c))
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 263) ∧
      readDigest s' (scratchState + offClaim) = (rdxTarget claims gamma).bits ∧
      (∀ b : Fin 16, readDigest s' (scratchW0 + 32 * b.val) = (rdxWeight claims gamma b).bits) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 0 ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 8 ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
        r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x20 → r ≠ .x22 →
        r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchState + offClaim ∨ scratchState + offClaim + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpC ∨ scratchState + offTmpC + 64 ≤ w.toNat) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedRound) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedHalfMsg) →
        (w.toNat < scratchW0 ∨ scratchW0 + 512 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .check) (checkM1RdxSteps t) s false =
        pure ⟨.unfinished, s', checkM1RdxSteps t, 0⟩ := by
  intro t claims
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hmaskLt : touchedMask positions < 2 ^ 16 := by
    rw [← maskPrefix_eq_touchedMask]; exact maskPrefix_lt _ _
  -- 208..217: execute_cm1RdxPre
  rcases execute_cm1RdxPre s hpc hx3 with
    ⟨s1, hs1_pc, hs1_x20, hs1_pow, hs1_clm, hs1_reg, hs1_mem_out, hpre⟩
  -- 218..259: execute_cm1RdxLoop
  rcases execute_cm1RdxLoop (touchedPred positions) (touchedMask positions) hmaskLt
    (testBit_touchedMask_pred positions) y gamma 15 (by omega) s1 hs1_pc
    (by rw [hs1_reg .x3 (by decide) (by decide), hx3]) (by rw [hs1_x20])
    (by have htn : (BitVec.ofNat 64 (scratchState + offSavedMask) : Word).toNat = scratchState + offSavedMask := by
          have hlt : scratchState + offSavedMask < 2 ^ 64 := by unfold scratchState offSavedMask; omega
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rw [hs1_mem_out _ (by right; rw [htn]; unfold offSavedMask offClaim; omega)
                          (by right; rw [htn]; unfold offSavedMask offTmpD; omega), hmaskM])
    (by rw [readDigest_congr s1 s _ (fun j hj => hs1_mem_out _
          (by left; have hlt : scratchState + offGamma + 8 * j < 2 ^ 64 := by unfold scratchState offGamma; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold offGamma offClaim; omega)
          (by left; have hlt : scratchState + offGamma + 8 * j < 2 ^ 64 := by unfold scratchState offGamma; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold offGamma offTmpD; omega)), hgamM])
    (by simp only [Nat.sub_self, capsBefore_zero, List.length_nil, pow_zero]; exact hs1_pow)
    (by simp only [Nat.sub_self, capsBefore_zero, List.map_nil, rdxTarget]; exact hs1_clm)
    (fun c hc hp => by
      rw [readDigest_congr s1 s _ (fun j hj => hs1_mem_out _
        (by left; have hlt : scratchY0 + 32 * c + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchY0 scratchState offClaim; omega)
        (by left; have hlt : scratchY0 + 32 * c + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchY0 scratchState offTmpD; omega)),
        hyM c hc hp])
    (fun c hc _ => by
      rw [readDigest_congr s1 s _ (fun j hj => hs1_mem_out _
        (by left; have hlt : scratchW0 + 32 * c + 8 * j < 2 ^ 64 := by unfold scratchW0; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchW0 scratchState offClaim; omega)
        (by left; have hlt : scratchW0 + 32 * c + 8 * j < 2 ^ 64 := by unfold scratchW0; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchW0 scratchState offTmpD; omega)),
        hw0M c hc]) with
    ⟨s2, hs2_pc, hs2_clm, hs2_w0, hs2_reg, hs2_mem, hs2_ex⟩
  have ht_eq : (capsOf (touchedPred positions)).length = t := by rw [capsOf_touchedPred]
  simp only [Nat.sub_self, capsBefore_zero, List.length_nil, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
    at hs2_clm hs2_w0 hs2_mem
  rw [capsOf_touchedPred] at hs2_clm
  -- 260..262: execute_cm1RdxPost (offSavedRound := 0, offSavedHalfMsg := 8)
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x3 (by decide) (by decide), hx3]
  rcases execute_cm1RdxPost s2 hs2_pc hs2_x3 with ⟨s3, hs3_pc, hs3_reg, hs3_mem_eq, hpost⟩
  have hne_rh : (BitVec.ofNat 64 (scratchState + offSavedRound) : Word) ≠
      BitVec.ofNat 64 (scratchState + offSavedHalfMsg) :=
    word_ne_of_nat_ne _ _ (by unfold scratchState offSavedRound; omega)
      (by unfold scratchState offSavedHalfMsg; omega) (by unfold offSavedRound offSavedHalfMsg; omega)
  have hzip : ∀ l : List (Fin 16), l.zip (l.map y) = l.map (fun c => (c, y c)) := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih => simp [ih]
  refine ⟨s3, hs3_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readDigest_congr s3 s2 _ (fun j hj => by
      rw [hs3_mem_eq]
      simp only [word_ne_of_nat_ne (scratchState + offClaim + 8 * j) (scratchState + offSavedHalfMsg)
          (by unfold scratchState offClaim; omega) (by unfold scratchState offSavedHalfMsg; omega)
          (by unfold offClaim offSavedHalfMsg; omega),
        word_ne_of_nat_ne (scratchState + offClaim + 8 * j) (scratchState + offSavedRound)
          (by unfold scratchState offClaim; omega) (by unfold scratchState offSavedRound; omega)
          (by unfold offClaim offSavedRound; omega), ↓reduceIte]), hs2_clm]
  · intro b
    rw [readDigest_congr s3 s2 _ (fun j hj => by
      rw [hs3_mem_eq]
      simp only [word_ne_of_nat_ne (scratchW0 + 32 * b.val + 8 * j) (scratchState + offSavedHalfMsg)
          (by unfold scratchW0; omega) (by unfold scratchState offSavedHalfMsg; omega)
          (by unfold scratchW0 scratchState offSavedHalfMsg; omega),
        word_ne_of_nat_ne (scratchW0 + 32 * b.val + 8 * j) (scratchState + offSavedRound)
          (by unfold scratchW0; omega) (by unfold scratchState offSavedRound; omega)
          (by unfold scratchW0 scratchState offSavedRound; omega), ↓reduceIte]),
      hs2_w0 b.val b.isLt (Nat.zero_le _)]
    have hwt := rdxWeight_eq_capsBefore (touchedPred positions) ((capsOf (touchedPred positions)).map y)
      (by rw [List.length_map]) gamma b
    rw [hzip, capsOf_touchedPred] at hwt
    rw [hwt]; cases touchedPred positions b <;> rfl
  · rw [hs3_mem_eq]; simp only [hne_rh, ↓reduceIte]
  · rw [hs3_mem_eq]; simp only [↓reduceIte]
  · intro r h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31
    rw [hs3_reg r h6,
        hs2_reg r h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31,
        hs1_reg r h6 h20]
  · intro w hwCl hwCD hwR hwH hwW0
    rw [hs3_mem_eq]; simp only [hwH, hwR, ↓reduceIte]
    rw [hs2_mem w hwCl hwCD hwW0,
        hs1_mem_out w hwCl (by unfold offTmpC at hwCD; unfold offTmpD; omega)]
  · have hremT : (capsOf (touchedPred positions)).length - (capsBefore (touchedPred positions) (15 - 15)).length = t := by
      rw [show 15 - 15 = 0 from rfl, capsBefore_zero, List.length_nil, Nat.sub_zero, capsOf_touchedPred]
    exact exec_comp3_pure (submission.image .check)
      10 _ 3 (checkM1RdxSteps t) s s1 s2 s3
      (by unfold checkM1RdxSteps; rw [hremT]; exact add3_rdx _) hpre hs2_ex hpost

end CommitGolfCandidate.CheckSetupCapsRdx

