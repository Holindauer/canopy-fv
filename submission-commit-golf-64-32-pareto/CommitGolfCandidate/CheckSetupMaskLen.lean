import CommitGolfCandidate.CheckChunks
import CommitGolfCandidate.Rv64Helpers

/-!
# RV64IM Verification of `checkCode` Mode 1 Mask, Popcount, Length Check & FS Init (`68..151`)

Executes `[68..151]` of `submission.image .check`:
1. `68..79`: Computes `touchedMask positions` into `x22` and `[scratchState + offSavedMask]`.
2. `80..88`: Popcounts `touchedMask positions` into `x15 = t = (touchedCaps positions).length`
   and `[scratchState + offSavedT]`.
3. `89..101`: Checks `proofLen == 672 * |Q| + 213184 + 32 * t`.
   - Mismatch → branches to `907` (`check-reject`, `.failure`, `0` oracle calls).
4. `102..151`: Copies `root` (`[x26]`) to `[scratchState + offRT]`, computes
   `st0 = combine compress (fsInitTag (touchedMask positions)) root` into `[scratchState + offTR]`
   (`1` oracle call), sets `x20 = 0`, reaches `pc = 152`.
-/

namespace CommitGolfCandidate.CheckSetupMaskLen

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.CheckSlices CommitGolfCandidate.CheckChunks

/-! ## 1. Helpers & Instruction Blocks -/

private theorem exec_comp_pure (n1 n2 : Nat) (s0 s1 s2 : MachineState) (ex : Exit) (c1 c2 : Nat)
    (h1 : execute (submission.image .check) n1 s0 false = pure ⟨.unfinished, s1, c1, 0⟩)
    (h2 : execute (submission.image .check) n2 s1 false = pure ⟨ex, s2, c2, 0⟩) :
    execute (submission.image .check) (n1 + n2) s0 false = pure ⟨ex, s2, c1 + c2, 0⟩ := by
  rw [execute_add, h1, pure_bind]
  change (execute (submission.image .check) n2 s1 false >>= fun e => pure (e.charge c1 0)) = _
  rw [h2, pure_bind]; rfl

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

private def cm1MaskInitInstrs : List Instr :=
  [.ADDI .x20 .x0 0x0#12, .ADDI .x22 .x0 0x0#12]

private def cm1MaskBodyInstrs : List Instr :=
  [.SLLI .x6 .x20 0x3#6, .ADD .x6 .x24 .x6, .LD .x6 .x6 0x0#12,
   .SRLI .x6 .x6 0x14#6, .ADDI .x7 .x0 0x1#12, .SLL .x7 .x7 .x6,
   .OR .x22 .x22 .x7, .ADDI .x20 .x20 0x1#12]

private def cm1PopInitInstrs : List Instr :=
  [.ADDI .x20 .x0 0x0#12, .ADDI .x15 .x0 0x0#12]

private def cm1PopBodyInstrs : List Instr :=
  [.SRL .x6 .x22 .x20, .ANDI .x6 .x6 0x1#12, .ADD .x15 .x15 .x6,
   .ADDI .x20 .x20 0x1#12, .ADDI .x6 .x0 0x10#12]

private def cm1LenPreInstrs : List Instr :=
  [.ADDI .x6 .x0 0x0#12, .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x2a0#12]

private def cm1LenPostInstrs : List Instr :=
  [.ADDI .x6 .x0 0x0#12, .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x68#12,
   .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0xc0#12, .ADD .x7 .x7 .x6,
   .SLLI .x6 .x15 0x5#6, .ADD .x7 .x7 .x6]

private def cm1FsLoadConstInstrs : List Instr :=
  [.ADDI .x6 .x0 0x0#12, .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x86#12,
   .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x414#12, .SLLI .x6 .x6 0xb#6,
   .ADDI .x6 .x6 0x727#12, .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x541#12,
   .SLLI .x6 .x6 0xb#6, .ADDI .x6 .x6 0x320#12, .SLLI .x6 .x6 0xb#6,
   .ADDI .x6 .x6 0x0#12]

private def cm1FsStoreTagInstrs : List Instr :=
  [.LD .x7 .x3 0x308#12, .ADD .x6 .x6 .x7, .SD .x21 .x6 0x0#12,
   .SD .x21 .x0 0x8#12, .SD .x21 .x0 0x10#12, .SD .x21 .x0 0x18#12]

private theorem fsTagConst_eval :
    (((((((((((0#64 <<< 11) + BitVec.ofNat 64 0x86) <<< 11) + BitVec.ofNat 64 0x414) <<< 11) +
      BitVec.ofNat 64 0x727) <<< 11) + BitVec.ofNat 64 0x541) <<< 11) +
      BitVec.ofNat 64 0x320) <<< 11) + BitVec.ofNat 64 0 =
    BitVec.ofNat 64 0x43414E4F50590000 := by decide

private theorem cm1MaskBody_lin : ∀ i ∈ cm1MaskBodyInstrs, IsLinearOneCycle i = true := by
  intro i hi
  simp only [cm1MaskBodyInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## 2. Mask Loop (`68..79`) -/

private theorem execute_cm1MaskLoop (positions : Positions) (hpos : 0 < positions.card) :
    ∀ rem, rem < positions.card →
    ∀ s : MachineState,
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 70) →
      s.getReg .x24 = BitVec.ofNat 64 checkIndicesAddr →
      s.getReg .x27 = BitVec.ofNat 64 positions.card →
      s.getReg .x20 = BitVec.ofNat 64 (positions.card - 1 - rem) →
      s.getReg .x22 = BitVec.ofNat 64 (maskPrefix (positions.sort (· ≤ ·)) (positions.card - 1 - rem)) →
      (∀ k (hk : k < positions.card),
        s.getMem (BitVec.ofNat 64 (checkIndicesAddr + 8 * k)) =
          BitVec.ofNat 64 ((positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 79) ∧
        s'.getReg .x22 = BitVec.ofNat 64 (touchedMask positions) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x22 → s'.getReg r = s.getReg r) ∧
        s'.mem = s.mem ∧
        execute (submission.image .check) (9 * (rem + 1)) s false =
          pure ⟨.unfinished, s', 9 * (rem + 1), 0⟩ := by
  have hcard_lt : positions.card ≤ 2 ^ 24 := by
    have h := Finset.card_le_univ positions
    simpa [Fintype.card_fin, LENGTH, LOG_LENGTH] using h
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  intro rem
  induction rem with
  | zero =>
    intro hrem s hpc hx24 hx27 hx20 hx22 hidx
    rw [Nat.sub_zero] at hx20 hx22
    set i := positions.card - 1
    have hi_lt : i < positions.card := by omega
    have hi_sort : i < (positions.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hi_lt
    set posVal := ((positions.sort (· ≤ ·))[i]'hi_sort).val
    have hpos_lt : posVal < 2 ^ 24 := ((positions.sort (· ≤ ·))[i]'hi_sort).isLt
    have hcap_lt : posVal / 2 ^ 20 < 16 := by omega
    have hmem_i : s.getMem (BitVec.ofNat 64 (checkIndicesAddr + 8 * i)) = BitVec.ofNat 64 posVal :=
      hidx i hi_lt
    have h1 := execute_linear_block (submission.image .check) 70 cm1MaskBodyInstrs s false
      (check_slice_of_chunk hasSlice_chunkM1MaskLen 2 (by decide) (by decide)) hpc cm1MaskBody_lin
      (by intro k hk; simp only [cm1MaskBodyInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k <;> try rfl
          simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1MaskBodyInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
            hx24, hx20, show (3#6 : BitVec 6) = BitVec.ofNat 6 3 from rfl,
            bv_shl_k i 3 (by omega), show 2 ^ 3 = 8 from rfl,
            show i * 8 = 8 * i from Nat.mul_comm _ _, add_ofNat_eq,
            signExtend12_ofNat_lt 0 (by omega), Nat.add_zero]
          exact memValid_ld_sd checkIndicesAddr (8 * i)
            (by unfold checkIndicesAddr openIndicesAddr; omega)
            (by rw [hMB]; unfold checkIndicesAddr openIndicesAddr; omega)
            (by unfold checkIndicesAddr openIndicesAddr; omega))
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cm1MaskBodyInstrs.foldl execInstrBr s := ⟨_, rfl⟩
    rw [show cm1MaskBodyInstrs.length = 8 from rfl, ← hs1_def] at h1
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 78) := by
      simp only [hs1_def, cm1MaskBodyInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
    have hs1_mem : s1.mem = s.mem := by
      simp only [hs1_def, cm1MaskBodyInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x22 → s1.getReg r = s.getReg r := by
      intro r h6 h7 h20 h22
      simp only [hs1_def, cm1MaskBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h6, h7, h20, h22, not_false_eq_true]
    have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 positions.card := by
      simp only [hs1_def, cm1MaskBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hx20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
      rw [show i + 1 = positions.card by omega]
    have hs1_x22 : s1.getReg .x22 = BitVec.ofNat 64 (touchedMask positions) := by
      have hpow_lt : 2 ^ (posVal / 2 ^ 20) < 2 ^ 64 :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      have hmp_lt : maskPrefix (positions.sort (· ≤ ·)) i < 2 ^ 64 :=
        lt_trans (maskPrefix_lt _ i) (by omega)
      simp only [hs1_def, cm1MaskBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', MachineState.getMem, setPC_mem', setReg_mem',
        ne_eq, reduceCtorEq, not_false_eq_true,
        hx24, hx20, hx22,
        show (3#6 : BitVec 6) = BitVec.ofNat 6 3 from rfl,
        show (0x14#6 : BitVec 6) = BitVec.ofNat 6 20 from rfl,
        bv_shl_k i 3 (by omega), show 2 ^ 3 = 8 from rfl,
        show i * 8 = 8 * i from Nat.mul_comm _ _, add_ofNat_eq,
        signExtend12_ofNat_lt 0 (by omega), Nat.add_zero,
        show s.mem (BitVec.ofNat 64 (checkIndicesAddr + 8 * i)) = BitVec.ofNat 64 posVal from hmem_i,
        bv_ushr_k posVal 20 (by omega) (by omega),
        getReg_x0', signExtend12_ofNat_lt 1 (by omega), BitVec.zero_add,
        bv_shl_one (posVal / 2 ^ 20) (by omega),
        bv_or_ofNat _ _ hmp_lt hpow_lt]
      have htake : (positions.sort (· ≤ ·)).take (i + 1) =
          (positions.sort (· ≤ ·)).take i ++ [(positions.sort (· ≤ ·))[i]'hi_sort] :=
        List.take_succ_eq_append_getElem hi_sort
      have hmp : maskPrefix (positions.sort (· ≤ ·)) (i + 1) =
          maskPrefix (positions.sort (· ≤ ·)) i ||| 2 ^ (posVal / 2 ^ 20) := by
        simp only [maskPrefix, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [← hmp, show i + 1 = positions.card by omega, maskPrefix_eq_touchedMask]
    have hf78 := check_fetch_of_chunk hasSlice_chunkM1MaskLen 10 (.BNE .x20 .x27 0x1fe0#13) s1
      (by decide) (by decide) hs1_pc
    have h2 := execute_step_base _ s1 false (.BNE .x20 .x27 0x1fe0#13) hf78 rfl rfl
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BNE .x20 .x27 0x1fe0#13) := ⟨_, rfl⟩
    rw [← hs2_def] at h2
    have hbne : (s1.getReg .x20 != s1.getReg .x27) = false := by
      rw [hs1_x20, hs1_reg .x27 (by decide) (by decide) (by decide) (by decide), hx27]
      exact bne_self_eq_false _
    refine ⟨s2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs2_def, execBr_BNE_pc_f s1 .x20 .x27 0x1fe0#13 hbne, hs1_pc]; decide
    · rw [hs2_def, execBr_BNE_reg, hs1_x22]
    · intro r h6 h7 h20 h22; rw [hs2_def, execBr_BNE_reg, hs1_reg r h6 h7 h20 h22]
    · rw [hs2_def, execBr_BNE_mem, hs1_mem]
    · exact exec_comp_pure 8 1 s s1 s2 .unfinished 8 1 h1 h2
  | succ rem' ih =>
    intro hrem s hpc hx24 hx27 hx20 hx22 hidx
    set i := positions.card - 1 - (rem' + 1)
    have hi_lt : i < positions.card := by omega
    have hi_sort : i < (positions.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hi_lt
    set posVal := ((positions.sort (· ≤ ·))[i]'hi_sort).val
    have hpos_lt : posVal < 2 ^ 24 := ((positions.sort (· ≤ ·))[i]'hi_sort).isLt
    have hcap_lt : posVal / 2 ^ 20 < 16 := by omega
    have hmem_i : s.getMem (BitVec.ofNat 64 (checkIndicesAddr + 8 * i)) = BitVec.ofNat 64 posVal :=
      hidx i hi_lt
    have h1 := execute_linear_block (submission.image .check) 70 cm1MaskBodyInstrs s false
      (check_slice_of_chunk hasSlice_chunkM1MaskLen 2 (by decide) (by decide)) hpc cm1MaskBody_lin
      (by intro k hk; simp only [cm1MaskBodyInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k <;> try rfl
          simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1MaskBodyInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
            hx24, hx20, show (3#6 : BitVec 6) = BitVec.ofNat 6 3 from rfl,
            bv_shl_k i 3 (by omega), show 2 ^ 3 = 8 from rfl,
            show i * 8 = 8 * i from Nat.mul_comm _ _, add_ofNat_eq,
            signExtend12_ofNat_lt 0 (by omega), Nat.add_zero]
          exact memValid_ld_sd checkIndicesAddr (8 * i)
            (by unfold checkIndicesAddr openIndicesAddr; omega)
            (by rw [hMB]; unfold checkIndicesAddr openIndicesAddr; omega)
            (by unfold checkIndicesAddr openIndicesAddr; omega))
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cm1MaskBodyInstrs.foldl execInstrBr s := ⟨_, rfl⟩
    rw [show cm1MaskBodyInstrs.length = 8 from rfl, ← hs1_def] at h1
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 78) := by
      simp only [hs1_def, cm1MaskBodyInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
    have hs1_mem : s1.mem = s.mem := by
      simp only [hs1_def, cm1MaskBodyInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x22 → s1.getReg r = s.getReg r := by
      intro r h6 h7 h20 h22
      simp only [hs1_def, cm1MaskBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h6, h7, h20, h22, not_false_eq_true]
    have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 (positions.card - 1 - rem') := by
      simp only [hs1_def, cm1MaskBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hx20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
      rw [show i + 1 = positions.card - 1 - rem' by omega]
    have hs1_x22 : s1.getReg .x22 =
        BitVec.ofNat 64 (maskPrefix (positions.sort (· ≤ ·)) (positions.card - 1 - rem')) := by
      have hpow_lt : 2 ^ (posVal / 2 ^ 20) < 2 ^ 64 :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      have hmp_lt : maskPrefix (positions.sort (· ≤ ·)) i < 2 ^ 64 :=
        lt_trans (maskPrefix_lt _ i) (by omega)
      simp only [hs1_def, cm1MaskBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', MachineState.getMem, setPC_mem', setReg_mem',
        ne_eq, reduceCtorEq, not_false_eq_true,
        hx24, hx20, hx22,
        show (3#6 : BitVec 6) = BitVec.ofNat 6 3 from rfl,
        show (0x14#6 : BitVec 6) = BitVec.ofNat 6 20 from rfl,
        bv_shl_k i 3 (by omega), show 2 ^ 3 = 8 from rfl,
        show i * 8 = 8 * i from Nat.mul_comm _ _, add_ofNat_eq,
        signExtend12_ofNat_lt 0 (by omega), Nat.add_zero,
        show s.mem (BitVec.ofNat 64 (checkIndicesAddr + 8 * i)) = BitVec.ofNat 64 posVal from hmem_i,
        bv_ushr_k posVal 20 (by omega) (by omega),
        getReg_x0', signExtend12_ofNat_lt 1 (by omega), BitVec.zero_add,
        bv_shl_one (posVal / 2 ^ 20) (by omega),
        bv_or_ofNat _ _ hmp_lt hpow_lt]
      have htake : (positions.sort (· ≤ ·)).take (i + 1) =
          (positions.sort (· ≤ ·)).take i ++ [(positions.sort (· ≤ ·))[i]'hi_sort] :=
        List.take_succ_eq_append_getElem hi_sort
      have hmp : maskPrefix (positions.sort (· ≤ ·)) (i + 1) =
          maskPrefix (positions.sort (· ≤ ·)) i ||| 2 ^ (posVal / 2 ^ 20) := by
        simp only [maskPrefix, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [← hmp, show i + 1 = positions.card - 1 - rem' by omega]
    have hf78 := check_fetch_of_chunk hasSlice_chunkM1MaskLen 10 (.BNE .x20 .x27 0x1fe0#13) s1
      (by decide) (by decide) hs1_pc
    have h2 := execute_step_base _ s1 false (.BNE .x20 .x27 0x1fe0#13) hf78 rfl rfl
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BNE .x20 .x27 0x1fe0#13) := ⟨_, rfl⟩
    rw [← hs2_def] at h2
    have hbne : (s1.getReg .x20 != s1.getReg .x27) = true := by
      rw [hs1_x20, hs1_reg .x27 (by decide) (by decide) (by decide) (by decide), hx27]
      apply bne_iff_ne.mpr
      exact word_ne_of_nat_ne _ _ (by omega) (by omega) (by omega)
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 70) := by
      rw [hs2_def, execBr_BNE_pc_t s1 .x20 .x27 0x1fe0#13 hbne, hs1_pc]; decide
    have hs2_mem : s2.mem = s.mem := by rw [hs2_def, execBr_BNE_mem, hs1_mem]
    have h9 : execute (submission.image .check) 9 s false = pure ⟨.unfinished, s2, 9, 0⟩ :=
      exec_comp_pure 8 1 s s1 s2 .unfinished 8 1 h1 h2
    rcases ih (by omega) s2 hs2_pc
      (by rw [hs2_def, execBr_BNE_reg, hs1_reg .x24 (by decide) (by decide) (by decide) (by decide), hx24])
      (by rw [hs2_def, execBr_BNE_reg, hs1_reg .x27 (by decide) (by decide) (by decide) (by decide), hx27])
      (by rw [hs2_def, execBr_BNE_reg, hs1_x20])
      (by rw [hs2_def, execBr_BNE_reg, hs1_x22])
      (fun k hk => by simp only [MachineState.getMem, hs2_mem]; exact hidx k hk) with
      ⟨sf, hsf_pc, hsf_x22, hsf_reg, hsf_mem, hsf_ex⟩
    refine ⟨sf, hsf_pc, hsf_x22, ?_, hsf_mem.trans hs2_mem, ?_⟩
    · intro r h6 h7 h20 h22
      rw [hsf_reg r h6 h7 h20 h22, hs2_def, execBr_BNE_reg, hs1_reg r h6 h7 h20 h22]
    · rw [show 9 * (rem' + 1 + 1) = 9 + 9 * (rem' + 1) by omega]
      exact exec_comp_pure 9 (9 * (rem' + 1)) s s2 sf .unfinished 9 (9 * (rem' + 1)) h9 hsf_ex

/-! ## 3. Popcount Loop (`80..88`) -/

private theorem execute_cm1PopLoop (p : Fin 16 → Bool) (mask : Nat) (hmaskLt : mask < 2 ^ 16)
    (hmaskBit : ∀ v : Fin 16, (mask / 2 ^ v.val) &&& 1 = if p v then 1 else 0) :
    ∀ rem, rem < 16 →
    ∀ s : MachineState,
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 82) →
      s.getReg .x22 = BitVec.ofNat 64 mask →
      s.getReg .x20 = BitVec.ofNat 64 (15 - rem) →
      s.getReg .x15 = BitVec.ofNat 64 (capsBefore p (15 - rem)).length →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 88) ∧
        s'.getReg .x15 = BitVec.ofNat 64 (capsOf p).length ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x15 → r ≠ .x20 → s'.getReg r = s.getReg r) ∧
        s'.mem = s.mem ∧
        execute (submission.image .check) (6 * (rem + 1)) s false =
          pure ⟨.unfinished, s', 6 * (rem + 1), 0⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc hx22 hx20 hx15
    rw [Nat.sub_zero] at hx20 hx15
    have h1 := execute_linear_block (submission.image .check) 82 cm1PopBodyInstrs s false
      (check_slice_of_chunk hasSlice_chunkM1MaskLen 14 (by decide) (by decide)) hpc
      (by intro i hi; simp only [cm1PopBodyInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [cm1PopBodyInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k <;> rfl)
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cm1PopBodyInstrs.foldl execInstrBr s := ⟨_, rfl⟩
    rw [show cm1PopBodyInstrs.length = 5 from rfl, ← hs1_def] at h1
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 87) := by
      simp only [hs1_def, cm1PopBodyInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
    have hs1_mem : s1.mem = s.mem := by
      simp only [hs1_def, cm1PopBodyInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x15 → r ≠ .x20 → s1.getReg r = s.getReg r := by
      intro r h6 h15 h20
      simp only [hs1_def, cm1PopBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h6, h15, h20, not_false_eq_true]
    have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 16 := by
      simp only [hs1_def, cm1PopBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hx20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
    have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 16 := by
      simp only [hs1_def, cm1PopBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
        signExtend12_ofNat_lt 16 (by omega), BitVec.zero_add]
    have hs1_x15 : s1.getReg .x15 = BitVec.ofNat 64 (capsOf p).length := by
      have hbit : (mask / 2 ^ 15) &&& 1 = if p ⟨15, by omega⟩ then 1 else 0 :=
        hmaskBit ⟨15, by omega⟩
      have hlen := capsBefore_length_succ p 15 (by omega)
      rw [show (15 : Nat) + 1 = 16 from rfl, capsBefore_16] at hlen
      simp only [hs1_def, cm1PopBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hx22, hx20, hx15,
        bv_ushr_reg mask 15 (by omega) (by omega),
        signExtend12_ofNat_lt 1 (by omega),
        bv_and_one (mask / 2 ^ 15) (by omega), hbit, add_ofNat_eq]
      rw [← hlen]
    have hf87 := check_fetch_of_chunk hasSlice_chunkM1MaskLen 19 (.BNE .x20 .x6 0x1fec#13) s1
      (by decide) (by decide) hs1_pc
    have h2 := execute_step_base _ s1 false (.BNE .x20 .x6 0x1fec#13) hf87 rfl rfl
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BNE .x20 .x6 0x1fec#13) := ⟨_, rfl⟩
    rw [← hs2_def] at h2
    have hbne : (s1.getReg .x20 != s1.getReg .x6) = false := by rw [hs1_x20, hs1_x6]; rfl
    refine ⟨s2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs2_def, execBr_BNE_pc_f s1 .x20 .x6 0x1fec#13 hbne, hs1_pc]; decide
    · rw [hs2_def, execBr_BNE_reg, hs1_x15]
    · intro r h6 h15 h20; rw [hs2_def, execBr_BNE_reg, hs1_reg r h6 h15 h20]
    · rw [hs2_def, execBr_BNE_mem, hs1_mem]
    · exact exec_comp_pure 5 1 s s1 s2 .unfinished 5 1 h1 h2
  | succ rem' ih =>
    intro hrem s hpc hx22 hx20 hx15
    set c := 15 - (rem' + 1)
    have hc_lt : c < 16 := by omega
    have hdiv_lt : mask / 2 ^ c < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have h1 := execute_linear_block (submission.image .check) 82 cm1PopBodyInstrs s false
      (check_slice_of_chunk hasSlice_chunkM1MaskLen 14 (by decide) (by decide)) hpc
      (by intro i hi; simp only [cm1PopBodyInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [cm1PopBodyInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k <;> rfl)
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cm1PopBodyInstrs.foldl execInstrBr s := ⟨_, rfl⟩
    rw [show cm1PopBodyInstrs.length = 5 from rfl, ← hs1_def] at h1
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 87) := by
      simp only [hs1_def, cm1PopBodyInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
    have hs1_mem : s1.mem = s.mem := by
      simp only [hs1_def, cm1PopBodyInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x15 → r ≠ .x20 → s1.getReg r = s.getReg r := by
      intro r h6 h15 h20
      simp only [hs1_def, cm1PopBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h6, h15, h20, not_false_eq_true]
    have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 (15 - rem') := by
      simp only [hs1_def, cm1PopBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hx20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
      rw [show c + 1 = 15 - rem' by omega]
    have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 16 := by
      simp only [hs1_def, cm1PopBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
        signExtend12_ofNat_lt 16 (by omega), BitVec.zero_add]
    have hs1_x15 : s1.getReg .x15 = BitVec.ofNat 64 (capsBefore p (15 - rem')).length := by
      have hbit : (mask / 2 ^ c) &&& 1 = if p ⟨c, hc_lt⟩ then 1 else 0 :=
        hmaskBit ⟨c, hc_lt⟩
      have hlen := capsBefore_length_succ p c hc_lt
      simp only [hs1_def, cm1PopBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hx22, hx20, hx15,
        bv_ushr_reg mask c (by omega) (by omega),
        signExtend12_ofNat_lt 1 (by omega),
        bv_and_one (mask / 2 ^ c) hdiv_lt, hbit, add_ofNat_eq]
      rw [← hlen, show c + 1 = 15 - rem' by omega]
    have hf87 := check_fetch_of_chunk hasSlice_chunkM1MaskLen 19 (.BNE .x20 .x6 0x1fec#13) s1
      (by decide) (by decide) hs1_pc
    have h2 := execute_step_base _ s1 false (.BNE .x20 .x6 0x1fec#13) hf87 rfl rfl
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BNE .x20 .x6 0x1fec#13) := ⟨_, rfl⟩
    rw [← hs2_def] at h2
    have hbne : (s1.getReg .x20 != s1.getReg .x6) = true := by
      rw [hs1_x20, hs1_x6]
      apply bne_iff_ne.mpr
      exact word_ne_of_nat_ne _ _ (by omega) (by omega) (by omega)
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 82) := by
      rw [hs2_def, execBr_BNE_pc_t s1 .x20 .x6 0x1fec#13 hbne, hs1_pc]; decide
    have hs2_mem : s2.mem = s.mem := by rw [hs2_def, execBr_BNE_mem, hs1_mem]
    have h6 : execute (submission.image .check) 6 s false = pure ⟨.unfinished, s2, 6, 0⟩ :=
      exec_comp_pure 5 1 s s1 s2 .unfinished 5 1 h1 h2
    rcases ih (by omega) s2 hs2_pc
      (by rw [hs2_def, execBr_BNE_reg, hs1_reg .x22 (by decide) (by decide) (by decide), hx22])
      (by rw [hs2_def, execBr_BNE_reg, hs1_x20])
      (by rw [hs2_def, execBr_BNE_reg, hs1_x15]) with
      ⟨sf, hsf_pc, hsf_x15, hsf_reg, hsf_mem, hsf_ex⟩
    refine ⟨sf, hsf_pc, hsf_x15, ?_, hsf_mem.trans hs2_mem, ?_⟩
    · intro r h6 h15 h20
      rw [hsf_reg r h6 h15 h20, hs2_def, execBr_BNE_reg, hs1_reg r h6 h15 h20]
    · rw [show 6 * (rem' + 1 + 1) = 6 + 6 * (rem' + 1) by omega]
      exact exec_comp_pure 6 (6 * (rem' + 1)) s s2 sf .unfinished 6 (6 * (rem' + 1)) h6 hsf_ex

/-! ## 4. Full Phase: Mask + Popcount + Length Check + FS Init (`68..151`) -/

def checkM1MaskLenSteps (qLen : Nat) : Nat := 9 * qLen + 165
def checkM1MaskLenCycles (qLen : Nat) : Nat := 9 * qLen + 167 + COMPRESSION_CYCLES

theorem execute_check_m1_mask_len {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (positions : Positions) (hpos : 0 < positions.card)
    (rt : Digest) (proofLen fuel : Nat) (hpfLt : proofLen < 2 ^ 64)
    (s : MachineState)
    (hpc  : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 68))
    (hx3  : s.getReg .x3  = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 checkIndicesAddr)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 checkCommitAddr)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 positions.card)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hrt  : readDigest s checkCommitAddr = rt)
    (hidx : ∀ k (hk : k < positions.card),
      s.getMem (BitVec.ofNat 64 (checkIndicesAddr + 8 * k)) =
        BitVec.ofNat 64 ((positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val) :
    let expLen := 32 * (touchedCaps positions).length + 213184 + 672 * positions.card
    (proofLen ≠ expLen →
      ∃ s',
        simulateQ impl (execute (submission.image .check) (9 * positions.card + 118 + fuel) s false) =
          pure ⟨.failure, s', 9 * positions.card + 121, 0⟩) ∧
    (proofLen = expLen →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 152) ∧
        s'.getReg .x20 = BitVec.ofNat 64 0 ∧
        s'.getReg .x15 = BitVec.ofNat 64 (touchedCaps positions).length ∧
        s'.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) =
          BitVec.ofNat 64 (touchedMask positions) ∧
        s'.getMem (BitVec.ofNat 64 (scratchState + offSavedT)) =
          BitVec.ofNat 64 (touchedCaps positions).length ∧
        readDigest s' (scratchState + offRT) = rt ∧
        readDigest s' (scratchState + offTR) =
          combine compress (fsInitTag (touchedMask positions)) rt ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
          r ≠ .x15 → r ≠ .x20 → r ≠ .x22 → s'.getReg r = s.getReg r) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState ∨ scratchState + 0x400 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .check) (checkM1MaskLenSteps positions.card) s false) =
          pure ⟨.unfinished, s', checkM1MaskLenCycles positions.card, 1⟩) := by
  intro expLen
  have hcard_lt : positions.card ≤ 2 ^ 24 := by
    have h := Finset.card_le_univ positions
    simpa [Fintype.card_fin, LENGTH, LOG_LENGTH] using h
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 68..69: init x20=0, x22=0
  have hinit := execute_linear_block _ 68 cm1MaskInitInstrs s false
    (check_slice_of_chunk hasSlice_chunkM1MaskLen 0 (by decide) (by decide)) hpc
    (by intro i hi; simp only [cm1MaskInitInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1MaskInitInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cm1MaskInitInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show cm1MaskInitInstrs.length = 2 from rfl, ← hs1_def] at hinit
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 70) := by
    simp only [hs1_def, cm1MaskInitInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, cm1MaskInitInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x20 → r ≠ .x22 → s1.getReg r = s.getReg r := fun r h20 h22 => by
    simp only [hs1_def, cm1MaskInitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h20, h22, not_false_eq_true]
  -- 70..78: cm1MaskLoop
  rcases execute_cm1MaskLoop positions hpos (positions.card - 1) (by omega) s1 hs1_pc
    (by rw [hs1_reg .x24 (by decide) (by decide), hx24])
    (by rw [hs1_reg .x27 (by decide) (by decide), hx27])
    (by rw [show positions.card - 1 - (positions.card - 1) = 0 by omega]
        simp only [hs1_def, cm1MaskInitInstrs, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_ne', getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
          signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add])
    (by rw [show positions.card - 1 - (positions.card - 1) = 0 by omega]
        simp only [hs1_def, cm1MaskInitInstrs, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
          signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add, maskPrefix, List.take_zero, List.foldl_nil])
    (fun k hk => by simp only [MachineState.getMem, hs1_mem]; exact hidx k hk) with
    ⟨s2, hs2_pc, hs2_x22, hs2_reg, hs2_mem, hs2_ex⟩
  -- 79: SD x3 x22 0x308
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide), hs1_reg .x3 (by decide) (by decide), hx3]
  have hf79 := check_fetch_of_chunk hasSlice_chunkM1MaskLen 11 (.SD .x3 .x22 0x308#12) s2
    (by decide) (by decide) hs2_pc
  have hv79 : memoryArgumentsValid s2 (.SD .x3 .x22 0x308#12) = true := by
    simp only [memoryArgumentsValid, memAccess, hs2_x3, signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq]
    exact memValid_ld_sd scratchState 0x308
      (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
      (by unfold scratchState; omega)
  have h79 := execute_step_base _ s2 false (.SD .x3 .x22 0x308#12) hf79 rfl hv79
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = execInstrBr s2 (.SD .x3 .x22 0x308#12) := ⟨_, rfl⟩
  rw [← hs3_def] at h79
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 80) := by
    rw [hs3_def]; simp only [execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  have hs3_reg : ∀ r : Reg, s3.getReg r = s2.getReg r := fun r => by
    rw [hs3_def]; simp only [execInstrBr, getReg_setPC', getReg_setMem']
  have hs3_mask : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) =
      BitVec.ofNat 64 (touchedMask positions) := by
    rw [hs3_def]; simp only [execInstrBr, MachineState.getMem, setPC_mem', hs2_x3,
      signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq]
    change (s2.setMem (BitVec.ofNat 64 (scratchState + offSavedMask)) (s2.getReg .x22)).getMem
      (BitVec.ofNat 64 (scratchState + offSavedMask)) = _
    rw [getMem_setMem_eq', hs2_x22]
  have hs3_mem_ne : ∀ w : Word, w ≠ BitVec.ofNat 64 (scratchState + offSavedMask) →
      s3.getMem w = s.getMem w := fun w hw => by
    rw [hs3_def]; simp only [execInstrBr, MachineState.getMem, setPC_mem', hs2_x3,
      signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq]
    change (s2.setMem (BitVec.ofNat 64 (scratchState + offSavedMask)) (s2.getReg .x22)).getMem w = _
    rw [getMem_setMem_ne' _ _ hw]; simp only [MachineState.getMem, hs2_mem, hs1_mem]
  have hmask_ex : execute (submission.image .check) (9 * positions.card + 3) s false =
      pure ⟨.unfinished, s3, 9 * positions.card + 3, 0⟩ := by
    have h12 := exec_comp_pure 2 (9 * (positions.card - 1 + 1)) s s1 s2 .unfinished 2
      (9 * (positions.card - 1 + 1)) hinit hs2_ex
    have h123 := exec_comp_pure (2 + 9 * (positions.card - 1 + 1)) 1 s s2 s3 .unfinished
      (2 + 9 * (positions.card - 1 + 1)) 1 h12 h79
    rw [show 2 + 9 * (positions.card - 1 + 1) + 1 = 9 * positions.card + 3 by omega] at h123
    exact h123
  -- 80..81: popcount init x20=0, x15=0
  have hpinit := execute_linear_block _ 80 cm1PopInitInstrs s3 false
    (check_slice_of_chunk hasSlice_chunkM1MaskLen 12 (by decide) (by decide)) hs3_pc
    (by intro i hi; simp only [cm1PopInitInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1PopInitInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cm1PopInitInstrs.foldl execInstrBr s3 := ⟨_, rfl⟩
  rw [show cm1PopInitInstrs.length = 2 from rfl, ← hs4_def] at hpinit
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 82) := by
    simp only [hs4_def, cm1PopInitInstrs, List.foldl, execInstrBr, setPC_pc', hs3_pc, pc_add_four]
  have hs4_mem : s4.mem = s3.mem := by
    simp only [hs4_def, cm1PopInitInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs4_reg : ∀ r : Reg, r ≠ .x15 → r ≠ .x20 → s4.getReg r = s3.getReg r := fun r h15 h20 => by
    simp only [hs4_def, cm1PopInitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h15, h20, not_false_eq_true]
  -- 82..87: popcount loop (96 steps)
  have hmaskLt : touchedMask positions < 2 ^ 16 := by
    rw [← maskPrefix_eq_touchedMask]; exact maskPrefix_lt _ _
  have hmaskBit : ∀ v : Fin 16, (touchedMask positions / 2 ^ v.val) &&& 1 = if touchedPred positions v then 1 else 0 :=
    testBit_touchedMask_pred positions
  rcases execute_cm1PopLoop (touchedPred positions) (touchedMask positions) hmaskLt
    hmaskBit 15 (by omega) s4 hs4_pc
    (by rw [hs4_reg .x22 (by decide) (by decide), hs3_reg, hs2_x22])
    (by simp only [hs4_def, cm1PopInitInstrs, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_ne', getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
          signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add, Nat.sub_self])
    (by simp only [hs4_def, cm1PopInitInstrs, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
          signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add, Nat.sub_self, capsBefore_zero,
          List.length_nil]) with
    ⟨s5, hs5_pc, hs5_x15_raw, hs5_reg, hs5_mem, hs5_ex⟩
  have hs5_x15 : s5.getReg .x15 = BitVec.ofNat 64 (touchedCaps positions).length := by
    rw [hs5_x15_raw, capsOf_touchedPred]
  have ht_le : (touchedCaps positions).length ≤ 16 := by
    rw [← capsOf_touchedPred]; exact capsOf_length_le _
  -- 88: SD x3 x15 0x310
  have hs5_x3 : s5.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs5_reg .x3 (by decide) (by decide) (by decide), hs4_reg .x3 (by decide) (by decide),
        hs3_reg, hs2_x3]
  have hf88 := check_fetch_of_chunk hasSlice_chunkM1MaskLen 20 (.SD .x3 .x15 0x310#12) s5
    (by decide) (by decide) hs5_pc
  have hv88 : memoryArgumentsValid s5 (.SD .x3 .x15 0x310#12) = true := by
    simp only [memoryArgumentsValid, memAccess, hs5_x3, signExtend12_ofNat_lt 0x310 (by omega), add_ofNat_eq]
    exact memValid_ld_sd scratchState 0x310
      (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
      (by unfold scratchState; omega)
  have h88 := execute_step_base _ s5 false (.SD .x3 .x15 0x310#12) hf88 rfl hv88
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = execInstrBr s5 (.SD .x3 .x15 0x310#12) := ⟨_, rfl⟩
  rw [← hs6_def] at h88
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 89) := by
    rw [hs6_def]; simp only [execInstrBr, setPC_pc', hs5_pc, pc_add_four]
  have hs6_reg : ∀ r : Reg, s6.getReg r = s5.getReg r := fun r => by
    rw [hs6_def]; simp only [execInstrBr, getReg_setPC', getReg_setMem']
  have hs6_ncaps : s6.getMem (BitVec.ofNat 64 (scratchState + offSavedT)) =
      BitVec.ofNat 64 (touchedCaps positions).length := by
    rw [hs6_def]; simp only [execInstrBr, MachineState.getMem, setPC_mem', hs5_x3,
      signExtend12_ofNat_lt 0x310 (by omega), add_ofNat_eq]
    change (s5.setMem (BitVec.ofNat 64 (scratchState + offSavedT)) (s5.getReg .x15)).getMem
      (BitVec.ofNat 64 (scratchState + offSavedT)) = _
    rw [getMem_setMem_eq', hs5_x15]
  have hs6_mem_ne : ∀ w : Word, w ≠ BitVec.ofNat 64 (scratchState + offSavedT) →
      s6.getMem w = s3.getMem w := fun w hw => by
    rw [hs6_def]; simp only [execInstrBr, MachineState.getMem, setPC_mem', hs5_x3,
      signExtend12_ofNat_lt 0x310 (by omega), add_ofNat_eq]
    change (s5.setMem (BitVec.ofNat 64 (scratchState + offSavedT)) (s5.getReg .x15)).getMem w = _
    rw [getMem_setMem_ne' _ _ hw]; simp only [MachineState.getMem, hs5_mem, hs4_mem]
  have hs6_mask : s6.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) =
      BitVec.ofNat 64 (touchedMask positions) := by
    rw [hs6_mem_ne _ (word_ne_of_nat_ne _ _
      (by unfold scratchState offSavedMask; omega) (by unfold scratchState offSavedT; omega)
      (by unfold scratchState offSavedMask offSavedT; omega)), hs3_mask]
  have hpop_ex : execute (submission.image .check) 99 s3 false = pure ⟨.unfinished, s6, 99, 0⟩ := by
    have h45 := exec_comp_pure 2 96 s3 s4 s5 .unfinished 2 96 hpinit hs5_ex
    exact exec_comp_pure 98 1 s3 s5 s6 .unfinished 98 1 h45 h88
  -- 89..100: compute expected proof length x7 = 672*|Q| + 213184 + 32*t (12 steps, 15 cycles)
  have hlp := execute_linear_block _ 89 cm1LenPreInstrs s6 false
    (check_slice_of_chunk hasSlice_chunkM1MaskLen 21 (by decide) (by decide)) hs6_pc
    (by intro i hi; simp only [cm1LenPreInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1LenPreInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s6a, hs6a_def⟩ : ∃ s6a, s6a = cm1LenPreInstrs.foldl execInstrBr s6 := ⟨_, rfl⟩
  rw [show cm1LenPreInstrs.length = 3 from rfl, ← hs6a_def] at hlp
  have hs6a_pc : s6a.pc = BitVec.ofNat 64 (0x1000 + 4 * 92) := by
    simp only [hs6a_def, cm1LenPreInstrs, List.foldl, execInstrBr, setPC_pc', hs6_pc, pc_add_four]
  have hs6a_mem : s6a.mem = s6.mem := by
    simp only [hs6a_def, cm1LenPreInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs6a_reg : ∀ r : Reg, r ≠ .x6 → s6a.getReg r = s6.getReg r := fun r h6 => by
    simp only [hs6a_def, cm1LenPreInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, not_false_eq_true]
  have hs6a_x6 : s6a.getReg .x6 = BitVec.ofNat 64 672 := by
    simp only [hs6a_def, cm1LenPreInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  -- 92: MUL x7 x27 x6 (1 step, 4 cycles)
  have hf92 := check_fetch_of_chunk hasSlice_chunkM1MaskLen 24 (.MUL .x7 .x27 .x6) s6a
    (by decide) (by decide) hs6a_pc
  have h92 := execute_step_base _ s6a false (.MUL .x7 .x27 .x6) hf92 rfl rfl
  obtain ⟨s6b, hs6b_def⟩ : ∃ s6b, s6b = execInstrBr s6a (.MUL .x7 .x27 .x6) := ⟨_, rfl⟩
  rw [← hs6b_def, show instructionCycles (.base (.MUL .x7 .x27 .x6)) = 4 from rfl] at h92
  have hs6b_pc : s6b.pc = BitVec.ofNat 64 (0x1000 + 4 * 93) := by
    rw [hs6b_def]; simp only [execInstrBr, setPC_pc', hs6a_pc, pc_add_four]
  have hs6b_mem : s6b.mem = s6.mem := by
    rw [hs6b_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem', hs6a_mem]
  have hs6b_reg : ∀ r : Reg, r ≠ .x7 → s6b.getReg r = s6a.getReg r := fun r h7 => by
    rw [hs6b_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h7]
  have hs6a_x27 : s6a.getReg .x27 = BitVec.ofNat 64 positions.card := by
    rw [hs6a_reg .x27 (by decide), hs6_reg, hs5_reg .x27 (by decide) (by decide) (by decide),
        hs4_reg .x27 (by decide) (by decide), hs3_reg,
        hs2_reg .x27 (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x27 (by decide) (by decide), hx27]
  have hs6b_x7 : s6b.getReg .x7 = BitVec.ofNat 64 (672 * positions.card) := by
    rw [hs6b_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hs6a_x27, hs6a_x6]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  -- 93..100: cm1LenPostInstrs (8 steps)
  have hlpo := execute_linear_block _ 93 cm1LenPostInstrs s6b false
    (check_slice_of_chunk hasSlice_chunkM1MaskLen 25 (by decide) (by decide)) hs6b_pc
    (by intro i hi; simp only [cm1LenPostInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1LenPostInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cm1LenPostInstrs.foldl execInstrBr s6b := ⟨_, rfl⟩
  rw [show cm1LenPostInstrs.length = 8 from rfl, ← hs7_def] at hlpo
  have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * 101) := by
    simp only [hs7_def, cm1LenPostInstrs, List.foldl, execInstrBr, setPC_pc', hs6b_pc, pc_add_four]
  have hs7_mem : s7.mem = s6.mem := by
    simp only [hs7_def, cm1LenPostInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem', hs6b_mem]
  have hs7_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s7.getReg r = s6.getReg r := fun r h6 h7 => by
    have h1 : s7.getReg r = s6b.getReg r := by
      simp only [hs7_def, cm1LenPostInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h6, h7, not_false_eq_true]
    rw [h1, hs6b_reg r h7, hs6a_reg r h6]
  have hs6b_x15 : s6b.getReg .x15 = BitVec.ofNat 64 (touchedCaps positions).length := by
    rw [hs6b_reg .x15 (by decide), hs6a_reg .x15 (by decide), hs6_reg, hs5_x15]
  have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 expLen := by
    have h213184 : (((((0#64 <<< 11) + signExtend12 0x68#12) <<< 11) + signExtend12 0xc0#12) : Word) =
        BitVec.ofNat 64 213184 := by decide
    simp only [hs7_def, cm1LenPostInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      hs6b_x7, hs6b_x15, signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add,
      show (0xb#6 : BitVec 6).toNat = 11 from rfl, h213184,
      bv_shl_k (touchedCaps positions).length 5 (by omega), show 2 ^ 5 = 32 from rfl,
      add_ofNat_eq]
    rw [show 672 * positions.card + 213184 + (touchedCaps positions).length * 32 = expLen by
      dsimp only [expLen]; omega]
  have hlen12 : execute (submission.image .check) 12 s6 false = pure ⟨.unfinished, s7, 15, 0⟩ := by
    have h4 := exec_comp_pure 3 1 s6 s6a s6b .unfinished 3 4 hlp h92
    exact exec_comp_pure 4 8 s6 s6b s7 .unfinished 7 8 h4 hlpo
  -- 101: BNE x7 x17 0xc98#13 (-> 907 on mismatch, 102 on match)
  have hs7_x17 : s7.getReg .x17 = BitVec.ofNat 64 proofLen := by
    rw [hs7_reg .x17 (by decide) (by decide), hs6_reg,
        hs5_reg .x17 (by decide) (by decide) (by decide),
        hs4_reg .x17 (by decide) (by decide), hs3_reg,
        hs2_reg .x17 (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x17 (by decide) (by decide), hx17]
  have hf101 := check_fetch_of_chunk hasSlice_chunkM1MaskLen 33 (.BNE .x7 .x17 0xc98#13) s7
    (by decide) (by decide) hs7_pc
  have h101 := execute_step_base _ s7 false (.BNE .x7 .x17 0xc98#13) hf101 rfl rfl
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = execInstrBr s7 (.BNE .x7 .x17 0xc98#13) := ⟨_, rfl⟩
  rw [← hs8_def] at h101
  have hs8_mem : s8.mem = s6.mem := by rw [hs8_def, execBr_BNE_mem, hs7_mem]
  have hs8_reg : ∀ r : Reg, s8.getReg r = s7.getReg r := fun r => by rw [hs8_def, execBr_BNE_reg]
  have hpre : execute (submission.image .check) (9 * positions.card + 115) s false =
      pure ⟨.unfinished, s8, 9 * positions.card + 118, 0⟩ := by
    have h1 := exec_comp_pure (9 * positions.card + 3) 99 s s3 s6 .unfinished
      (9 * positions.card + 3) 99 hmask_ex hpop_ex
    have h2 := exec_comp_pure (9 * positions.card + 3 + 99) 12 s s6 s7 .unfinished
      (9 * positions.card + 3 + 99) 15 h1 hlen12
    have h3 := exec_comp_pure (9 * positions.card + 3 + 99 + 12) 1 s s7 s8 .unfinished
      (9 * positions.card + 3 + 99 + 15) 1 h2 h101
    rw [show 9 * positions.card + 3 + 99 + 12 + 1 = 9 * positions.card + 115 by omega,
        show 9 * positions.card + 3 + 99 + 15 + 1 = 9 * positions.card + 118 by omega] at h3
    exact h3
  have hexpLt : expLen < 2 ^ 64 := by dsimp only [expLen]; omega
  constructor
  · -- Branch 1: proofLen ≠ expLen → 907 (.failure)
    intro hne
    have hbne : (s7.getReg .x7 != s7.getReg .x17) = true := by
      rw [hs7_x7, hs7_x17]
      apply bne_iff_ne.mpr
      exact word_ne_of_nat_ne _ _ hexpLt hpfLt (Ne.symm hne)
    have hs8_pc : s8.pc = BitVec.ofNat 64 (0x1000 + 4 * 907) := by
      rw [hs8_def, execBr_BNE_pc_t s7 .x7 .x17 0xc98#13 hbne, hs7_pc]; decide
    rcases execute_check_reject s8 fuel hs8_pc with ⟨s9, _, hrej⟩
    have htot := exec_comp_pure (9 * positions.card + 115) (3 + fuel) s s8 s9 .failure
      (9 * positions.card + 118) 3 hpre hrej
    rw [show 9 * positions.card + 115 + (3 + fuel) = 9 * positions.card + 118 + fuel by omega,
        show 9 * positions.card + 118 + 3 = 9 * positions.card + 121 by omega] at htot
    exact ⟨s9, by rw [htot]; simp only [simulateQ_pure]⟩
  · -- Branch 2: proofLen = expLen → 102..151 (copy root + FS init → 152)
    intro heq
    have hbne : (s7.getReg .x7 != s7.getReg .x17) = false := by
      rw [hs7_x7, hs7_x17, heq]; exact bne_self_eq_false _
    have hs8_pc : s8.pc = BitVec.ofNat 64 (0x1000 + 4 * 102) := by
      rw [hs8_def, execBr_BNE_pc_f s7 .x7 .x17 0xc98#13 hbne, hs7_pc]; decide
    have hs8_other : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x15 → r ≠ .x20 → r ≠ .x22 →
        s8.getReg r = s.getReg r := fun r h6 h7 h15 h20 h22 => by
      rw [hs8_reg, hs7_reg r h6 h7, hs6_reg, hs5_reg r h6 h15 h20,
          hs4_reg r h15 h20, hs3_reg, hs2_reg r h6 h7 h20 h22, hs1_reg r h20 h22]
    have hs8_x3 : s8.getReg .x3 = BitVec.ofNat 64 scratchState := by
      rw [hs8_other .x3 (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
    have hs8_x21 : s8.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
      rw [hs8_other .x21 (by decide) (by decide) (by decide) (by decide) (by decide), hx21]
    have hs8_x26 : s8.getReg .x26 = BitVec.ofNat 64 checkCommitAddr := by
      rw [hs8_other .x26 (by decide) (by decide) (by decide) (by decide) (by decide), hx26]
    -- 102..109: copyDigest x26 x3 0 0 (root -> scratchState + offRT)
    rcases execute_copyDigest_post (submission.image .check) 102 .x26 .x3 0 0
      checkCommitAddr scratchState s8
      (check_slice_of_chunk hasSlice_chunkM1MaskLen 34 (by decide) (by decide)) hs8_pc
      hs8_x26 hs8_x3 (by decide) (by decide) (by decide) (by decide)
      (by unfold checkCommitAddr; omega) (by unfold scratchState; omega)
      (by decide) (by decide) (by unfold checkCommitAddr; omega) (by unfold scratchState; omega)
      (by right; left; unfold checkCommitAddr scratchState; omega) with
      ⟨s9, hs9_pc, hs9_rd_raw, hs9_reg, hs9_mem, hs9_ex⟩
    have hs9_rt : readDigest s9 (scratchState + offRT) = rt := by
      rw [show scratchState + offRT = scratchState + 0 from rfl, hs9_rd_raw, Nat.add_zero]
      have hpres : readDigest s8 checkCommitAddr = readDigest s checkCommitAddr := by
        apply readDigest_congr; intro j hj
        let w : Word := BitVec.ofNat 64 (checkCommitAddr + 8 * j)
        have hlt : checkCommitAddr + 8 * j < 2 ^ 64 := by unfold checkCommitAddr; omega
        have hwn : w.toNat = checkCommitAddr + 8 * j := by
          simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        have h1 : s8.getMem w = s6.getMem w := by simp only [MachineState.getMem, hs8_mem]
        have hne1 : w ≠ BitVec.ofNat 64 (scratchState + offSavedT) := by
          intro h; have ht := congrArg BitVec.toNat h; rw [hwn] at ht
          simp only [BitVec.toNat_ofNat, scratchState, offSavedT, checkCommitAddr] at ht; omega
        have hne2 : w ≠ BitVec.ofNat 64 (scratchState + offSavedMask) := by
          intro h; have ht := congrArg BitVec.toNat h; rw [hwn] at ht
          simp only [BitVec.toNat_ofNat, scratchState, offSavedMask, checkCommitAddr] at ht; omega
        rw [h1, hs6_mem_ne w hne1, hs3_mem_ne w hne2]
      exact hpres.trans hrt
    -- 110..122: load fsTagConst into x6 (13 steps)
    have h110 := execute_linear_block _ 110 cm1FsLoadConstInstrs s9 false
      (check_slice_of_chunk hasSlice_chunkM1MaskLen 42 (by decide) (by decide)) hs9_pc
      (by intro i hi; simp only [cm1FsLoadConstInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [cm1FsLoadConstInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k <;> rfl)
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = cm1FsLoadConstInstrs.foldl execInstrBr s9 := ⟨_, rfl⟩
    rw [show cm1FsLoadConstInstrs.length = 13 from rfl, ← hs10_def] at h110
    have hs10_pc : s10.pc = BitVec.ofNat 64 (0x1000 + 4 * 123) := by
      simp only [hs10_def, cm1FsLoadConstInstrs, List.foldl, execInstrBr, setPC_pc', hs9_pc, pc_add_four]
    have hs10_mem : s10.mem = s9.mem := by
      simp only [hs10_def, cm1FsLoadConstInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs10_reg : ∀ r : Reg, r ≠ .x6 → s10.getReg r = s9.getReg r := fun r h6 => by
      simp only [hs10_def, cm1FsLoadConstInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h6, not_false_eq_true]
    have hs10_x6 : s10.getReg .x6 = BitVec.ofNat 64 0x43414E4F50590000 := by
      simp only [hs10_def, cm1FsLoadConstInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
        signExtend12_ofNat_lt 0 (by omega), signExtend12_ofNat_lt 0x86 (by omega),
        signExtend12_ofNat_lt 0x414 (by omega), signExtend12_ofNat_lt 0x727 (by omega),
        signExtend12_ofNat_lt 0x541 (by omega), signExtend12_ofNat_lt 0x320 (by omega),
        BitVec.zero_add, show (0xb#6 : BitVec 6).toNat = 11 from rfl]
      exact fsTagConst_eval
    have hs10_x3 : s10.getReg .x3 = BitVec.ofNat 64 scratchState := by
      rw [hs10_reg .x3 (by decide), hs9_reg .x3 (by decide), hs8_x3]
    have hs10_x21 : s10.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
      rw [hs10_reg .x21 (by decide), hs9_reg .x21 (by decide), hs8_x21]
    -- 123..128: store fsInitTag mask into scratchCompress (6 steps)
    have h123 := execute_linear_block _ 123 cm1FsStoreTagInstrs s10 false
      (check_slice_of_chunk hasSlice_chunkM1MaskLen 55 (by decide) (by decide)) hs10_pc
      (by intro i hi; simp only [cm1FsStoreTagInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [cm1FsStoreTagInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k
          · simp only [List.take, List.foldl, List.getElem_cons_zero, cm1FsStoreTagInstrs,
              memoryArgumentsValid, memAccess, hs10_x3, signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq]
            exact memValid_ld_sd scratchState 0x308
              (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
              (by unfold scratchState; omega)
          · rfl
          · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
              cm1FsStoreTagInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
              getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs10_x21,
              signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq]
            exact memValid_ld_sd scratchCompress 0
              (by unfold scratchCompress; omega) (by rw [hMB]; unfold scratchCompress; omega)
              (by unfold scratchCompress; omega)
          · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
              cm1FsStoreTagInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
              getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs10_x21,
              signExtend12_ofNat_lt 8 (by omega), add_ofNat_eq]
            exact memValid_ld_sd scratchCompress 8
              (by unfold scratchCompress; omega) (by rw [hMB]; unfold scratchCompress; omega)
              (by unfold scratchCompress; omega)
          · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
              cm1FsStoreTagInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
              getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs10_x21,
              signExtend12_ofNat_lt 16 (by omega), add_ofNat_eq]
            exact memValid_ld_sd scratchCompress 16
              (by unfold scratchCompress; omega) (by rw [hMB]; unfold scratchCompress; omega)
              (by unfold scratchCompress; omega)
          · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
              cm1FsStoreTagInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
              getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs10_x21,
              signExtend12_ofNat_lt 24 (by omega), add_ofNat_eq]
            exact memValid_ld_sd scratchCompress 24
              (by unfold scratchCompress; omega) (by rw [hMB]; unfold scratchCompress; omega)
              (by unfold scratchCompress; omega))
    obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = cm1FsStoreTagInstrs.foldl execInstrBr s10 := ⟨_, rfl⟩
    rw [show cm1FsStoreTagInstrs.length = 6 from rfl, ← hs11_def] at h123
    have hs11_pc : s11.pc = BitVec.ofNat 64 (0x1000 + 4 * 129) := by
      simp only [hs11_def, cm1FsStoreTagInstrs, List.foldl, execInstrBr, setPC_pc', hs10_pc, pc_add_four]
    have hs11_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s11.getReg r = s10.getReg r := fun r h6 h7 => by
      simp only [hs11_def, cm1FsStoreTagInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', getReg_setMem', ne_eq, h6, h7, not_false_eq_true]
    have hs10_mask : s10.getMem (BitVec.ofNat 64 (scratchState + 0x308)) =
        BitVec.ofNat 64 (touchedMask positions) := by
      have h1 : s10.getMem (BitVec.ofNat 64 (scratchState + 0x308)) =
          s9.getMem (BitVec.ofNat 64 (scratchState + 0x308)) := by
        simp only [MachineState.getMem, hs10_mem]
      have h2 : s9.getMem (BitVec.ofNat 64 (scratchState + 0x308)) =
          s8.getMem (BitVec.ofNat 64 (scratchState + 0x308)) :=
        hs9_mem _ (by right
                      have hlt : scratchState + 0x308 < 2 ^ 64 := by unfold scratchState; omega
                      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
      have h3 : s8.getMem (BitVec.ofNat 64 (scratchState + 0x308)) =
          s6.getMem (BitVec.ofNat 64 (scratchState + 0x308)) := by
        simp only [MachineState.getMem, hs8_mem]
      rw [h1, h2, h3]; exact hs6_mask
    have hs11_tag : readDigest s11 scratchCompress = fsInitTag (touchedMask positions) := by
      have hsc_ne : ∀ a b : Nat, a < 32 → b < 32 → a ≠ b →
          (BitVec.ofNat 64 (scratchCompress + a) : Word) ≠ BitVec.ofNat 64 (scratchCompress + b) :=
        fun a b ha hb hne => word_ne_of_nat_ne _ _
          (by unfold scratchCompress; omega) (by unfold scratchCompress; omega) (by omega)
      have hsetMem : ∀ (st : MachineState) (a v w : Word),
          (st.setMem a v).mem w = if w = a then v else st.mem w := fun st a v w => by
        by_cases h : w = a
        · subst h; simp only [↓reduceIte]; exact getMem_setMem_eq' st w v
        · simp only [h, ↓reduceIte]; exact getMem_setMem_ne' st v h
      have hmem_fn : ∀ k : Nat, k < 4 →
          s11.getMem (BitVec.ofNat 64 (scratchCompress + 8 * k)) =
            if k = 0 then BitVec.ofNat 64 (0x43414E4F50590000 + touchedMask positions) else 0#64 := by
        intro k hk
        simp only [hs11_def, cm1FsStoreTagInstrs, List.foldl, execInstrBr, MachineState.getMem,
          setPC_mem', setReg_mem', getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
          getReg_setMem', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true, hs10_x3, hs10_x21,
          hs10_x6, signExtend12_ofNat_lt 0x308 (by omega), signExtend12_ofNat_lt 0 (by omega),
          signExtend12_ofNat_lt 8 (by omega), signExtend12_ofNat_lt 16 (by omega),
          signExtend12_ofNat_lt 24 (by omega), add_ofNat_eq,
          show s10.mem (BitVec.ofNat 64 (scratchState + 0x308)) =
            BitVec.ofNat 64 (touchedMask positions) from hs10_mask,
          hsetMem]
        interval_cases k
        · rw [show 8 * 0 = 0 from rfl]
          simp only [hsc_ne 0 24 (by omega) (by omega) (by omega),
            hsc_ne 0 16 (by omega) (by omega) (by omega),
            hsc_ne 0 8 (by omega) (by omega) (by omega), ↓reduceIte]
        · rw [show 8 * 1 = 8 from rfl]
          simp only [hsc_ne 8 24 (by omega) (by omega) (by omega),
            hsc_ne 8 16 (by omega) (by omega) (by omega), ↓reduceIte,
            show (1 : Nat) ≠ 0 by omega]
        · rw [show 8 * 2 = 16 from rfl]
          simp only [hsc_ne 16 24 (by omega) (by omega) (by omega), ↓reduceIte,
            show (2 : Nat) ≠ 0 by omega]
        · rw [show 8 * 3 = 24 from rfl]
          simp only [↓reduceIte, show (3 : Nat) ≠ 0 by omega]
      unfold readDigest fsInitTag
      rw [show (BitVec.ofNat 64 scratchCompress : Word) = BitVec.ofNat 64 (scratchCompress + 8 * 0) from rfl,
          hmem_fn 0 (by omega),
          show (BitVec.ofNat 64 (scratchCompress + 8) : Word) = BitVec.ofNat 64 (scratchCompress + 8 * 1) from rfl,
          hmem_fn 1 (by omega),
          show (BitVec.ofNat 64 (scratchCompress + 16) : Word) = BitVec.ofNat 64 (scratchCompress + 8 * 2) from rfl,
          hmem_fn 2 (by omega),
          show (BitVec.ofNat 64 (scratchCompress + 24) : Word) = BitVec.ofNat 64 (scratchCompress + 8 * 3) from rfl,
          hmem_fn 3 (by omega)]
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
        show (3 : Nat) ≠ 0 by decide]
      exact wordsToDigest_low64 _ (by omega)
    have hs11_mem_out : ∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 32 ≤ w.toNat) →
        s11.getMem w = s9.getMem w := by
      intro w hw
      have hne : ∀ k : Nat, k < 32 → w ≠ BitVec.ofNat 64 (scratchCompress + k) := by
        intro k hk heq
        have ht := congrArg BitVec.toNat heq
        have hlt : scratchCompress + k < 2 ^ 64 := by unfold scratchCompress; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
        omega
      simp only [hs11_def, cm1FsStoreTagInstrs, List.foldl, execInstrBr, MachineState.getMem,
        setPC_mem', getReg_setPC', getReg_setReg_ne', getReg_setMem',
        ne_eq, reduceCtorEq, not_false_eq_true, hs10_x21,
        signExtend12_ofNat_lt 0 (by omega), signExtend12_ofNat_lt 8 (by omega),
        signExtend12_ofNat_lt 16 (by omega), signExtend12_ofNat_lt 24 (by omega), add_ofNat_eq]
      change ((((s10.setMem (BitVec.ofNat 64 (scratchCompress + 0)) _).setMem
                (BitVec.ofNat 64 (scratchCompress + 8)) _).setMem
              (BitVec.ofNat 64 (scratchCompress + 16)) _).setMem
            (BitVec.ofNat 64 (scratchCompress + 24)) _).getMem w = _
      rw [getMem_setMem_ne' _ _ (hne 24 (by omega)), getMem_setMem_ne' _ _ (hne 16 (by omega)),
          getMem_setMem_ne' _ _ (hne 8 (by omega)), getMem_setMem_ne' _ _ (hne 0 (by omega))]
      simp only [MachineState.getMem, hs10_mem]
    -- 129..136: copyDigest x3 x21 0 32 (root -> scratchCompress + 32)
    rcases execute_copyDigest_post (submission.image .check) 129 .x3 .x21 0 32
      scratchState scratchCompress s11
      (check_slice_of_chunk hasSlice_chunkM1MaskLen 61 (by decide) (by decide)) hs11_pc
      (by rw [hs11_reg .x3 (by decide) (by decide), hs10_x3])
      (by rw [hs11_reg .x21 (by decide) (by decide), hs10_x21])
      (by decide) (by decide) (by decide) (by decide)
      (by unfold scratchState; omega) (by unfold scratchCompress; omega)
      (by decide) (by decide) (by unfold scratchState; omega) (by unfold scratchCompress; omega)
      (by right; left; unfold scratchState scratchCompress; omega) with
      ⟨s12, hs12_pc, hs12_rd_raw, hs12_reg, hs12_mem, hs12_ex⟩
    have hs12_lo : readDigest s12 scratchCompress = fsInitTag (touchedMask positions) := by
      have hpres : readDigest s12 scratchCompress = readDigest s11 scratchCompress :=
        readDigest_congr _ _ _ (fun j hj => hs12_mem _ (by
          left; have hlt : scratchCompress + 8 * j < 2 ^ 64 := by unfold scratchCompress; omega
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega))
      rw [hpres, hs11_tag]
    have hs12_hi : readDigest s12 (scratchCompress + 32) = rt := by
      rw [hs12_rd_raw, Nat.add_zero]
      have hpres : readDigest s11 scratchState = readDigest s9 (scratchState + offRT) :=
        readDigest_congr _ _ _ (fun j hj => hs11_mem_out _ (by
          right; have hlt : scratchState + 8 * j < 2 ^ 64 := by unfold scratchState; omega
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchState scratchCompress; omega))
      rw [hpres, hs9_rt]
    -- 137..142: compressScratch (6 steps, 5 + COMPRESSION_CYCLES, 1 call)
    rcases sim_execute_compressScratch impl compress hcomp (submission.image .check) 137 s12
      (check_slice_of_chunk hasSlice_chunkM1MaskLen 69 (by decide) (by decide)) hs12_pc
      (by rw [hs12_reg .x21 (by decide), hs11_reg .x21 (by decide) (by decide), hs10_x21]) with
      ⟨s13, hs13_pc, hs13_rd_raw, hs13_reg, hs13_mem, hs13_ex⟩
    have hs13_rd : readDigest s13 scratchCompress =
        combine compress (fsInitTag (touchedMask positions)) rt := by
      rw [hs13_rd_raw, hs12_lo, hs12_hi]
    -- 143..150: copyDigest x21 x3 0 0xc0 (st0 -> scratchState + offTR)
    rcases execute_copyDigest_post (submission.image .check) 143 .x21 .x3 0 0xc0
      scratchCompress scratchState s13
      (check_slice_of_chunk hasSlice_chunkM1MaskLen 75 (by decide) (by decide)) hs13_pc
      (by rw [hs13_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs12_reg .x21 (by decide), hs11_reg .x21 (by decide) (by decide), hs10_x21])
      (by rw [hs13_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs12_reg .x3 (by decide), hs11_reg .x3 (by decide) (by decide), hs10_x3])
      (by decide) (by decide) (by decide) (by decide)
      (by unfold scratchCompress; omega) (by unfold scratchState; omega)
      (by decide) (by decide) (by unfold scratchCompress; omega) (by unfold scratchState; omega)
      (by left; unfold scratchCompress scratchState; omega) with
      ⟨s14, hs14_pc, hs14_rd_raw, hs14_reg, hs14_mem, hs14_ex⟩
    -- 151: ADDI x20 x0 0
    have hf151 := check_fetch_of_chunk hasSlice_chunkM1MaskLen 83 (.ADDI .x20 .x0 0x0#12) s14
      (by decide) (by decide) hs14_pc
    have h151 := execute_step_base _ s14 false (.ADDI .x20 .x0 0x0#12) hf151 rfl rfl
    obtain ⟨s15, hs15_def⟩ : ∃ s15, s15 = execInstrBr s14 (.ADDI .x20 .x0 0x0#12) := ⟨_, rfl⟩
    rw [← hs15_def] at h151
    have hs15_pc : s15.pc = BitVec.ofNat 64 (0x1000 + 4 * 152) := by
      rw [hs15_def]; simp only [execInstrBr, setPC_pc', hs14_pc, pc_add_four]
    have hs15_mem : s15.mem = s14.mem := by
      rw [hs15_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem']
    have hs15_reg : ∀ r : Reg, r ≠ .x20 → s15.getReg r = s14.getReg r := fun r h20 => by
      rw [hs15_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h20]
    have hs15_x20 : s15.getReg .x20 = BitVec.ofNat 64 0 := by
      rw [hs15_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
        ne_eq, reduceCtorEq, not_false_eq_true, signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]
    -- Memory preservation helper from s9..s15
    have hs15_from_s9 : ∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        s15.getMem w = s9.getMem w := by
      intro w hwC hwT
      have h1 : s15.getMem w = s14.getMem w := by simp only [MachineState.getMem, hs15_mem]
      have h2 : s14.getMem w = s13.getMem w := hs14_mem w (by unfold offTR at hwT; exact hwT)
      have h3 : s13.getMem w = s12.getMem w := hs13_mem w (by omega)
      have h4 : s12.getMem w = s11.getMem w := hs12_mem w (by omega)
      have h5 : s11.getMem w = s9.getMem w := hs11_mem_out w (by omega)
      rw [h1, h2, h3, h4, h5]
    -- Compose execution
    have hsim_all : simulateQ impl (execute (submission.image .check)
        (checkM1MaskLenSteps positions.card) s false) =
        pure ⟨.unfinished, s15, checkM1MaskLenCycles positions.card, 1⟩ := by
      have ha : execute (submission.image .check) (9 * positions.card + 150) s false =
          pure ⟨.unfinished, s12, 9 * positions.card + 153, 0⟩ := by
        have h1 := exec_comp_pure (9 * positions.card + 115) 8 s s8 s9 .unfinished
          (9 * positions.card + 118) 8 hpre hs9_ex
        have h2 := exec_comp_pure (9 * positions.card + 115 + 8) 13 s s9 s10 .unfinished
          (9 * positions.card + 118 + 8) 13 h1 h110
        have h3 := exec_comp_pure (9 * positions.card + 115 + 8 + 13) 6 s s10 s11 .unfinished
          (9 * positions.card + 118 + 8 + 13) 6 h2 h123
        have h4 := exec_comp_pure (9 * positions.card + 115 + 8 + 13 + 6) 8 s s11 s12 .unfinished
          (9 * positions.card + 118 + 8 + 13 + 6) 8 h3 hs12_ex
        rw [show 9 * positions.card + 115 + 8 + 13 + 6 + 8 = 9 * positions.card + 150 by omega,
            show 9 * positions.card + 118 + 8 + 13 + 6 + 8 = 9 * positions.card + 153 by omega] at h4
        exact h4
      have hb : execute (submission.image .check) 9 s13 false = pure ⟨.unfinished, s15, 9, 0⟩ :=
        exec_comp_pure 8 1 s13 s14 s15 .unfinished 8 1 hs14_ex h151
      have hasim : simulateQ impl (execute (submission.image .check) (9 * positions.card + 150) s false) =
          pure ⟨.unfinished, s12, 9 * positions.card + 153, 0⟩ := by
        rw [ha]; simp only [simulateQ_pure]
      have hab : simulateQ impl (execute (submission.image .check) (9 * positions.card + 156) s false) =
          pure ⟨.unfinished, s13, 9 * positions.card + 158 + COMPRESSION_CYCLES, 1⟩ := by
        rw [show 9 * positions.card + 156 = (9 * positions.card + 150) + 6 by omega,
            sim_execute_compose impl _ _ 6 s s12 _ 0 hasim, hs13_ex]
        simp only [map_pure, Execution.charge, Nat.zero_add]
        rw [show 9 * positions.card + 153 + (5 + COMPRESSION_CYCLES) =
              9 * positions.card + 158 + COMPRESSION_CYCLES by omega]
      unfold checkM1MaskLenSteps checkM1MaskLenCycles
      rw [show 9 * positions.card + 165 = (9 * positions.card + 156) + 9 by omega,
          sim_execute_compose impl _ _ 9 s s13 _ 1 hab, hb]
      simp only [simulateQ_pure, map_pure, Execution.charge, Nat.add_zero]
      rw [show 9 * positions.card + 158 + COMPRESSION_CYCLES + 9 =
            9 * positions.card + 167 + COMPRESSION_CYCLES by omega]
    have hmask_toNat : (BitVec.ofNat 64 (scratchState + offSavedMask) : Word).toNat =
        scratchState + offSavedMask := by
      have hlt : scratchState + offSavedMask < 2 ^ 64 := by unfold scratchState offSavedMask; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hT_toNat : (BitVec.ofNat 64 (scratchState + offSavedT) : Word).toNat =
        scratchState + offSavedT := by
      have hlt : scratchState + offSavedT < 2 ^ 64 := by unfold scratchState offSavedT; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    refine ⟨s15, hs15_pc, hs15_x20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsim_all⟩
    · rw [hs15_reg .x15 (by decide), hs14_reg .x15 (by decide),
          hs13_reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide),
          hs12_reg .x15 (by decide), hs11_reg .x15 (by decide) (by decide),
          hs10_reg .x15 (by decide), hs9_reg .x15 (by decide), hs8_reg,
          hs7_reg .x15 (by decide) (by decide), hs6_reg, hs5_x15]
    · rw [hs15_from_s9 _ (by right; rw [hmask_toNat]; unfold scratchState offSavedMask scratchCompress; omega)
                         (by right; rw [hmask_toNat]; unfold offSavedMask offTR; omega),
          hs9_mem _ (by right; rw [hmask_toNat]; unfold offSavedMask; omega)]
      simp only [MachineState.getMem, hs8_mem]; exact hs6_mask
    · rw [hs15_from_s9 _ (by right; rw [hT_toNat]; unfold scratchState offSavedT scratchCompress; omega)
                         (by right; rw [hT_toNat]; unfold offSavedT offTR; omega),
          hs9_mem _ (by right; rw [hT_toNat]; unfold offSavedT; omega)]
      simp only [MachineState.getMem, hs8_mem]; exact hs6_ncaps
    · rw [readDigest_congr s15 s9 _ (fun j hj => hs15_from_s9 _
        (by right; have hlt : scratchState + offRT + 8 * j < 2 ^ 64 := by unfold scratchState offRT; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchState offRT scratchCompress; omega)
        (by left; have hlt : scratchState + offRT + 8 * j < 2 ^ 64 := by unfold scratchState offRT; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; unfold scratchState offRT offTR; omega))]
      exact hs9_rt
    · rw [readDigest_congr s15 s14 _ (fun _ _ => by simp only [MachineState.getMem, hs15_mem])]
      change readDigest s14 (scratchState + 0xc0) = _
      rw [hs14_rd_raw, Nat.add_zero, hs13_rd]
    · intro r h5 h6 h7 h10 h11 h12 h13 h15 h20 h22
      rw [hs15_reg r h20, hs14_reg r h6, hs13_reg r h5 h10 h11 h12 h13,
          hs12_reg r h6, hs11_reg r h6 h7, hs10_reg r h6, hs9_reg r h6,
          hs8_other r h6 h7 h15 h20 h22]
    · intro w hwC hwS
      have h1 : s15.getMem w = s9.getMem w := hs15_from_s9 w hwC (by
        rcases hwS with h | h
        · left; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
        · right
          rw [Nat.add_assoc]
          exact Nat.le_trans (Nat.add_le_add_left (by decide : offTR + 32 ≤ 0x400) _) h)
      have h2 : s9.getMem w = s8.getMem w := hs9_mem w (by
        simp only [Nat.add_zero]
        rcases hwS with h | h
        · left; exact h
        · right; exact Nat.le_trans (Nat.add_le_add_left (by decide : 32 ≤ 0x400) _) h)
      have h3 : s8.getMem w = s6.getMem w := by simp only [MachineState.getMem, hs8_mem]
      have hne1 : w ≠ BitVec.ofNat 64 (scratchState + offSavedT) := by
        intro h; have ht := congrArg BitVec.toNat h; rw [hT_toNat] at ht; unfold offSavedT at ht; omega
      have hne2 : w ≠ BitVec.ofNat 64 (scratchState + offSavedMask) := by
        intro h; have ht := congrArg BitVec.toNat h; rw [hmask_toNat] at ht; unfold offSavedMask at ht; omega
      rw [h1, h2, h3, hs6_mem_ne w hne1, hs3_mem_ne w hne2]

end CommitGolfCandidate.CheckSetupMaskLen
