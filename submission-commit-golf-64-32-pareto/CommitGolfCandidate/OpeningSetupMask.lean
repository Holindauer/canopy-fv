import CommitGolfCandidate.Rv64Helpers
import CommitGolfCandidate.OpeningChunks

/-!
# Mode 1 Opening Setup — Phase 1: `om1-mask` (`idx 47 → 59`)

Computes the 16-bit touched-cap mask `touchedMask positions` from the sorted opening
indices at `openIndicesAddr` and stores it into `scratchState + offSavedMask`.
-/

namespace CommitGolfCandidate.OpeningSetupMask

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.OpeningChunks CommitGolfCandidate.CanopyVCRSpec

private def om1MaskInitInstrs : List Instr :=
  [.ADDI .x20 .x0 0#12, .ADDI .x22 .x0 0#12]

private def om1MaskBodyInstrs : List Instr :=
  [.SLLI .x6 .x20 3#6, .ADD .x6 .x24 .x6, .LD .x6 .x6 0#12,
   .SRLI .x6 .x6 20#6, .ADDI .x7 .x0 1#12, .SLL .x7 .x7 .x6,
   .OR .x22 .x22 .x7, .ADDI .x20 .x20 1#12]

private theorem om1MaskInit_hasSlice :
    HasSlice (submission.image .opening) 47 om1MaskInitInstrs :=
  slice_of_chunk hasSlice_chunkMask 0 (by decide) (by decide)

private theorem om1MaskBody_hasSlice :
    HasSlice (submission.image .opening) 49 om1MaskBodyInstrs :=
  slice_of_chunk hasSlice_chunkMask 2 (by decide) (by decide)

private theorem om1MaskBne_fetch (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 57)) :
    fetch (submission.image .opening) s = some (.base (.BNE .x20 .x27 0x1fe0#13)) :=
  fetch_of_chunk hasSlice_chunkMask 10 _ s (by decide) (by decide) hpc

private theorem om1MaskSd_fetch (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 58)) :
    fetch (submission.image .opening) s = some (.base (.SD .x3 .x22 0x308#12)) :=
  fetch_of_chunk hasSlice_chunkMask 11 _ s (by decide) (by decide) hpc

private theorem se13_om1MaskBack : signExtend13 0x1fe0#13 = -BitVec.ofNat 64 (4 * 8) := by decide

private theorem execute_om1MaskLoop (positions : Positions) (hpos : 0 < positions.card) :
    ∀ (rem : Nat) (_hrem : rem < positions.card) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 49) →
      s.getReg .x24 = BitVec.ofNat 64 openIndicesAddr →
      s.getReg .x27 = BitVec.ofNat 64 positions.card →
      s.getReg .x20 = BitVec.ofNat 64 (positions.card - 1 - rem) →
      s.getReg .x22 = BitVec.ofNat 64 (maskPrefix (positions.sort (· ≤ ·)) (positions.card - 1 - rem)) →
      (∀ k (hk : k < positions.card),
        s.getMem (BitVec.ofNat 64 (openIndicesAddr + 8 * k)) =
          BitVec.ofNat 64 ((positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 58) ∧
        s'.mem = s.mem ∧
        s'.getReg .x22 = BitVec.ofNat 64 (touchedMask positions) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x22 → s'.getReg r = s.getReg r) ∧
        execute (submission.image .opening) (9 * (rem + 1)) s false =
          pure ⟨.unfinished, s', 9 * (rem + 1), 0⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _hrem s hpc hx24 hx27 hx20 hx22 hidx
    have hcard : positions.card ≤ LENGTH := Finset.card_le_univ positions |> fun h => by
      simpa [Fintype.card_fin] using h
    have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
    have hL : LENGTH = 2 ^ 24 := rfl
    have hi : positions.card - 1 - 0 < positions.card := by omega
    have hslBody : HasSlice (submission.image .opening) 49 om1MaskBodyInstrs := om1MaskBody_hasSlice
    have hlin : ∀ ins ∈ om1MaskBodyInstrs, IsLinearOneCycle ins = true := by
      intro ins hi; simp only [om1MaskBodyInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hmem : ∀ k (hk : k < om1MaskBodyInstrs.length),
        memoryArgumentsValid ((om1MaskBodyInstrs.take k).foldl execInstrBr s) om1MaskBodyInstrs[k] = true := by
      intro k hk; simp only [om1MaskBodyInstrs, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · rfl
      · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
          om1MaskBodyInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
          getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
          hx20, hx24, signExtend12_ofNat_lt 0 (by omega)]
        rw [show (0x03#6 : BitVec 6) = BitVec.ofNat 6 3 from rfl, bv_shl_k _ 3 (by omega),
            add_ofNat_eq, add_ofNat_eq, Nat.add_zero,
            show (positions.card - 1 - 0) * 2 ^ 3 = 8 * (positions.card - 1 - 0) by omega]
        exact memValid_ld_sd openIndicesAddr (8 * (positions.card - 1 - 0))
          (by unfold openIndicesAddr; omega) (by unfold openIndicesAddr; omega)
          (by unfold openIndicesAddr; omega)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    have h1 := execute_linear_block (submission.image .opening) 49 om1MaskBodyInstrs s false
      hslBody hpc hlin hmem
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = om1MaskBodyInstrs.foldl execInstrBr s := ⟨_, rfl⟩
    rw [show om1MaskBodyInstrs.length = 8 from rfl, ← hs1_def] at h1
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 57) := by
      simp only [hs1_def, om1MaskBodyInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
    have hs1_mem : s1.mem = s.mem := by
      simp only [hs1_def, om1MaskBodyInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x22 → s1.getReg r = s.getReg r := by
      intro r h6 h7 h20 h22
      simp only [hs1_def, om1MaskBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h6, h7, h20, h22, not_false_eq_true]
    have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 positions.card := by
      simp only [hs1_def, om1MaskBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hx20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs1_x22 : s1.getReg .x22 = BitVec.ofNat 64 (touchedMask positions) := by
      have hp_val := hidx (positions.card - 1 - 0) hi
      have hplt : ((positions.sort (· ≤ ·))[positions.card - 1 - 0]'(by rw [Finset.length_sort]; exact hi)).val < 2 ^ 24 := by
        have := ((positions.sort (· ≤ ·))[positions.card - 1 - 0]'(by rw [Finset.length_sort]; exact hi)).isLt; omega
      have hcaplt : ((positions.sort (· ≤ ·))[positions.card - 1 - 0]'(by rw [Finset.length_sort]; exact hi)).val / 2 ^ 20 < 16 := by omega
      simp only [hs1_def, om1MaskBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', getReg_x0',
        ne_eq, reduceCtorEq, not_false_eq_true, hx20, hx24, hx22,
        signExtend12_ofNat_lt 0 (by omega), signExtend12_ofNat_lt 1 (by omega),
        BitVec.add_zero, BitVec.zero_add]
      rw [show (0x03#6 : BitVec 6) = BitVec.ofNat 6 3 from rfl, bv_shl_k _ 3 (by omega),
          add_ofNat_eq,
          show (positions.card - 1 - 0) * 2 ^ 3 = 8 * (positions.card - 1 - 0) by omega,
          hp_val, show (20#6 : BitVec 6) = BitVec.ofNat 6 20 from rfl,
          bv_ushr_k _ 20 (by omega) (by omega),
          bv_shl_one _ (by omega), bv_or_ofNat _ _ (lt_trans (maskPrefix_lt _ _) (by omega))
            (lt_trans (Nat.pow_lt_pow_right (by omega) hcaplt) (by omega))]
      have hstep_mp : maskPrefix (positions.sort (· ≤ ·)) (positions.card - 1 - 0) |||
          2 ^ (((positions.sort (· ≤ ·))[positions.card - 1 - 0]'(by rw [Finset.length_sort]; exact hi)).val / 2 ^ 20) =
          maskPrefix (positions.sort (· ≤ ·)) positions.card := by
        unfold maskPrefix
        have htk := List.take_succ_eq_append_getElem (l := positions.sort (· ≤ ·))
          (i := positions.card - 1 - 0) (by rw [Finset.length_sort]; omega)
        rw [show (positions.card - 1 - 0) + 1 = positions.card by omega] at htk
        rw [htk, List.foldl_append]; rfl
      rw [hstep_mp, maskPrefix_eq_touchedMask]
    have hbne : fetch (submission.image .opening) s1 = some (.base (.BNE .x20 .x27 0x1fe0#13)) :=
      om1MaskBne_fetch s1 hs1_pc
    have h2 := execute_step_base (submission.image .opening) s1 false (.BNE .x20 .x27 0x1fe0#13) hbne rfl rfl
    refine ⟨execInstrBr s1 (.BNE .x20 .x27 0x1fe0#13), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [execInstrBr, hs1_x20, hs1_reg .x27 (by decide) (by decide) (by decide) (by decide),
        hx27, hs1_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc', pc_add_four]
    · rw [execInstrBr_br_mem _ _ (Or.inl ⟨_, _, _, rfl⟩), hs1_mem]
    · rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩), hs1_x22]
    · intro r h6 h7 h20 h22
      rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩), hs1_reg r h6 h7 h20 h22]
    · rw [show 9 * (0 + 1) = 8 + 1 from rfl, execute_compose_pure h1, h2]
      simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]
  | succ rem' ih =>
    intro hrem s hpc hx24 hx27 hx20 hx22 hidx
    have hcard : positions.card ≤ LENGTH := Finset.card_le_univ positions |> fun h => by
      simpa [Fintype.card_fin] using h
    have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
    have hL : LENGTH = 2 ^ 24 := rfl
    have hi : positions.card - 1 - (rem' + 1) < positions.card := by omega
    have hslBody : HasSlice (submission.image .opening) 49 om1MaskBodyInstrs := om1MaskBody_hasSlice
    have hlin : ∀ ins ∈ om1MaskBodyInstrs, IsLinearOneCycle ins = true := by
      intro ins hi; simp only [om1MaskBodyInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hmem : ∀ k (hk : k < om1MaskBodyInstrs.length),
        memoryArgumentsValid ((om1MaskBodyInstrs.take k).foldl execInstrBr s) om1MaskBodyInstrs[k] = true := by
      intro k hk; simp only [om1MaskBodyInstrs, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · rfl
      · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
          om1MaskBodyInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
          getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
          hx20, hx24, signExtend12_ofNat_lt 0 (by omega)]
        rw [show (0x03#6 : BitVec 6) = BitVec.ofNat 6 3 from rfl, bv_shl_k _ 3 (by omega),
            add_ofNat_eq, add_ofNat_eq, Nat.add_zero,
            show (positions.card - 1 - (rem' + 1)) * 2 ^ 3 = 8 * (positions.card - 1 - (rem' + 1)) by omega]
        exact memValid_ld_sd openIndicesAddr (8 * (positions.card - 1 - (rem' + 1)))
          (by unfold openIndicesAddr; omega) (by unfold openIndicesAddr; omega)
          (by unfold openIndicesAddr; omega)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    have h1 := execute_linear_block (submission.image .opening) 49 om1MaskBodyInstrs s false
      hslBody hpc hlin hmem
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = om1MaskBodyInstrs.foldl execInstrBr s := ⟨_, rfl⟩
    rw [show om1MaskBodyInstrs.length = 8 from rfl, ← hs1_def] at h1
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 57) := by
      simp only [hs1_def, om1MaskBodyInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
    have hs1_mem : s1.mem = s.mem := by
      simp only [hs1_def, om1MaskBodyInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x22 → s1.getReg r = s.getReg r := by
      intro r h6 h7 h20 h22
      simp only [hs1_def, om1MaskBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h6, h7, h20, h22, not_false_eq_true]
    have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 (positions.card - 1 - rem') := by
      simp only [hs1_def, om1MaskBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hx20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs1_x22 : s1.getReg .x22 = BitVec.ofNat 64 (maskPrefix (positions.sort (· ≤ ·)) (positions.card - 1 - rem')) := by
      have hp_val := hidx (positions.card - 1 - (rem' + 1)) hi
      have hplt : ((positions.sort (· ≤ ·))[positions.card - 1 - (rem' + 1)]'(by rw [Finset.length_sort]; exact hi)).val < 2 ^ 24 := by
        have := ((positions.sort (· ≤ ·))[positions.card - 1 - (rem' + 1)]'(by rw [Finset.length_sort]; exact hi)).isLt; omega
      have hcaplt : ((positions.sort (· ≤ ·))[positions.card - 1 - (rem' + 1)]'(by rw [Finset.length_sort]; exact hi)).val / 2 ^ 20 < 16 := by omega
      simp only [hs1_def, om1MaskBodyInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', getMem_setPC', getMem_setReg', getReg_x0',
        ne_eq, reduceCtorEq, not_false_eq_true, hx20, hx24, hx22,
        signExtend12_ofNat_lt 0 (by omega), signExtend12_ofNat_lt 1 (by omega),
        BitVec.add_zero, BitVec.zero_add]
      rw [show (0x03#6 : BitVec 6) = BitVec.ofNat 6 3 from rfl, bv_shl_k _ 3 (by omega),
          add_ofNat_eq,
          show openIndicesAddr + (positions.card - 1 - (rem' + 1)) * 2 ^ 3 =
            openIndicesAddr + 8 * (positions.card - 1 - (rem' + 1)) by omega,
          hp_val, show (20#6 : BitVec 6) = BitVec.ofNat 6 20 from rfl,
          bv_ushr_k _ 20 (by omega) (by omega),
          bv_shl_one _ (by omega), bv_or_ofNat _ _ (lt_trans (maskPrefix_lt _ _) (by omega))
            (lt_trans (Nat.pow_lt_pow_right (by omega) hcaplt) (by omega))]
      apply congrArg (BitVec.ofNat 64)
      unfold maskPrefix
      have htk := List.take_succ_eq_append_getElem (l := positions.sort (· ≤ ·))
        (i := positions.card - 1 - (rem' + 1)) (by rw [Finset.length_sort]; omega)
      rw [show (positions.card - 1 - (rem' + 1)) + 1 = positions.card - 1 - rem' by omega] at htk
      rw [htk, List.foldl_append]; rfl
    have hbne : fetch (submission.image .opening) s1 = some (.base (.BNE .x20 .x27 0x1fe0#13)) :=
      om1MaskBne_fetch s1 hs1_pc
    have h2 := execute_step_base (submission.image .opening) s1 false (.BNE .x20 .x27 0x1fe0#13) hbne rfl rfl
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BNE .x20 .x27 0x1fe0#13) := ⟨_, rfl⟩
    rw [← hs2_def] at h2
    have hne : ¬(BitVec.ofNat 64 (positions.card - 1 - rem') = BitVec.ofNat 64 positions.card) := by
      intro heq; have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show positions.card - 1 - rem' < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show positions.card < 2 ^ 64 by omega)] at this
      omega
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 49) := by
      rw [hs2_def]; simp only [execInstrBr, hs1_x20,
        hs1_reg .x27 (by decide) (by decide) (by decide) (by decide), hx27, hs1_pc,
        bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte, setPC_pc', se13_om1MaskBack]
      exact pc_sub_delta 57 8 (by omega)
    have hs2_mem : s2.mem = s.mem := by
      rw [hs2_def, execInstrBr_br_mem _ _ (Or.inl ⟨_, _, _, rfl⟩), hs1_mem]
    rcases ih (by omega) s2 hs2_pc
      (by rw [hs2_def, execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩),
              hs1_reg .x24 (by decide) (by decide) (by decide) (by decide), hx24])
      (by rw [hs2_def, execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩),
              hs1_reg .x27 (by decide) (by decide) (by decide) (by decide), hx27])
      (by rw [hs2_def, execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩), hs1_x20])
      (by rw [hs2_def, execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩), hs1_x22])
      (fun k hk => by simp only [MachineState.getMem, hs2_mem]; exact hidx k hk) with
      ⟨sf, hsf_pc, hsf_mem, hsf_x22, hsf_reg, hsf_ex⟩
    refine ⟨sf, hsf_pc, hsf_mem.trans hs2_mem, hsf_x22, ?_, ?_⟩
    · intro r h6 h7 h20 h22
      rw [hsf_reg r h6 h7 h20 h22, hs2_def, execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩),
          hs1_reg r h6 h7 h20 h22]
    · rw [show 9 * (rem' + 1 + 1) = 8 + (1 + 9 * (rem' + 1)) from by omega,
          execute_compose_pure h1, execute_compose_pure h2, hsf_ex]
      simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

theorem execute_om1_phase1 (positions : Positions) (hpos : 0 < positions.card) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 47))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 openIndicesAddr)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 positions.card)
    (hidx : ∀ k (hk : k < positions.card),
      s.getMem (BitVec.ofNat 64 (openIndicesAddr + 8 * k)) =
        BitVec.ofNat 64 ((positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 59) ∧
      s'.getReg .x22 = BitVec.ofNat 64 (touchedMask positions) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 (touchedMask positions) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x22 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, w ≠ BitVec.ofNat 64 (scratchState + offSavedMask) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) (om1MaskSteps positions.card) s false =
        pure ⟨.unfinished, s', om1MaskSteps positions.card, 0⟩ := by
  have hslInit : HasSlice (submission.image .opening) 47 om1MaskInitInstrs := om1MaskInit_hasSlice
  have h1 := execute_linear_block (submission.image .opening) 47 om1MaskInitInstrs s false
    hslInit hpc (by intro i hi; simp only [om1MaskInitInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1MaskInitInstrs, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = om1MaskInitInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show om1MaskInitInstrs.length = 2 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 49) := by
    simp only [hs1_def, om1MaskInitInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, om1MaskInitInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x20 → r ≠ .x22 → s1.getReg r = s.getReg r := by
    intro r h20 h22
    simp only [hs1_def, om1MaskInitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h20, h22, not_false_eq_true]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 (positions.card - 1 - (positions.card - 1)) := by
    rw [show positions.card - 1 - (positions.card - 1) = 0 by omega]
    simp only [hs1_def, om1MaskInitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]
  have hs1_x22 : s1.getReg .x22 = BitVec.ofNat 64 (maskPrefix (positions.sort (· ≤ ·)) (positions.card - 1 - (positions.card - 1))) := by
    rw [show positions.card - 1 - (positions.card - 1) = 0 by omega]
    simp only [hs1_def, om1MaskInitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add, maskPrefix, List.take_zero, List.foldl_nil]
  rcases execute_om1MaskLoop positions hpos (positions.card - 1) (by omega) s1 hs1_pc
    (by rw [hs1_reg .x24 (by decide) (by decide), hx24])
    (by rw [hs1_reg .x27 (by decide) (by decide), hx27])
    hs1_x20 hs1_x22 (fun k hk => by simp only [MachineState.getMem, hs1_mem]; exact hidx k hk) with
    ⟨s2, hs2_pc, hs2_mem, hs2_x22, hs2_reg, hs2_ex⟩
  have hsd_f : fetch (submission.image .opening) s2 = some (.base (.SD .x3 .x22 0x308#12)) :=
    om1MaskSd_fetch s2 hs2_pc
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x3 (by decide) (by decide), hx3]
  have hsd_mv : memoryArgumentsValid s2 (.SD .x3 .x22 0x308#12) = true := by
    simp only [memoryArgumentsValid, memAccess, hs2_x3, signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq]
    exact memValid_ld_sd scratchState 0x308 (by unfold scratchState; omega)
      (by unfold scratchState MEMORY_BYTES; omega) (by unfold scratchState; omega)
  have h3 := execute_step_base (submission.image .opening) s2 false (.SD .x3 .x22 0x308#12) hsd_f rfl hsd_mv
  refine ⟨execInstrBr s2 (.SD .x3 .x22 0x308#12), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  · simp only [execInstrBr, getReg_setPC', getReg_setMem', hs2_x22]
  · simp only [execInstrBr, getMem_setPC', hs2_x3, hs2_x22,
      signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq, show offSavedMask = 0x308 from rfl,
      getMem_setMem_eq']
  · intro r h6 h7 h20 h22
    simp only [execInstrBr, getReg_setPC', getReg_setMem', hs2_reg r h6 h7 h20 h22, hs1_reg r h20 h22]
  · intro w hw
    simp only [execInstrBr, getMem_setPC', hs2_x3, signExtend12_ofNat_lt 0x308 (by omega),
      add_ofNat_eq, show offSavedMask = 0x308 from rfl] at hw ⊢
    rw [getMem_setMem_ne' _ _ hw]; simp only [MachineState.getMem, hs2_mem, hs1_mem]
  · rw [show om1MaskSteps positions.card = 2 + (9 * (positions.card - 1 + 1) + 1) by
          unfold om1MaskSteps; omega,
        execute_compose_pure h1, execute_compose_pure hs2_ex, h3]
    simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

end CommitGolfCandidate.OpeningSetupMask
