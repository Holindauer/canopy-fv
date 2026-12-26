import CommitGolfCandidate.Rv64Helpers
import CommitGolfCandidate.OpeningChunks

/-!
# Mode 1 Opening Setup — Phase 2: `om1-caps` (`idx 59 → 90`)

Copies all 16 cap roots `heap[16..31]` into `scratchY0`, writes the `t` touched cap roots
in order into `openProofAddr[0..32*t)`, and saves `t` at `scratchState + offSavedT`.
-/

namespace CommitGolfCandidate.OpeningSetupCaps

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.OpeningChunks CommitGolfCandidate.CanopyVCRSpec

private def om1CapsInitInstrs : List Instr :=
  [.ADDI .x20 .x0 0#12, .ADDI .x23 .x9 0x200#12, .ADDI .x14 .x0 0x200#12, .ADDI .x15 .x0 0#12]

private def om1CapsBitInstrs : List Instr :=
  [.SRL .x6 .x22 .x20, .ANDI .x6 .x6 1#12]

private def om1CapsHitTailInstrs : List Instr :=
  [.ADDI .x25 .x25 32#12, .ADDI .x15 .x15 1#12]

private def om1CapsStepInstrs : List Instr :=
  [.ADDI .x23 .x23 32#12, .ADDI .x14 .x14 32#12, .ADDI .x20 .x20 1#12, .ADDI .x6 .x0 16#12]

private theorem se13_om1CapsSkip : signExtend13 0x002c#13 = BitVec.ofNat 64 (4 * 11) := by decide
private theorem se13_om1CapsBack : signExtend13 0x1f9c#13 = -BitVec.ofNat 64 (4 * 25) := by decide

private theorem execute_om1CapsTail (cap mask tNext : Nat) (hcap : cap < 16) (sa : MachineState)
    (hsa_pc : sa.pc = BitVec.ofNat 64 (0x1000 + 4 * 84))
    (hsa_x20 : sa.getReg .x20 = BitVec.ofNat 64 cap)
    (hsa_x22 : sa.getReg .x22 = BitVec.ofNat 64 mask)
    (hsa_x23 : sa.getReg .x23 = BitVec.ofNat 64 (openTrapdoorAddr + 512 + 32 * cap))
    (hsa_x14 : sa.getReg .x14 = BitVec.ofNat 64 (scratchY0 + 32 * cap))
    (hsa_x15 : sa.getReg .x15 = BitVec.ofNat 64 tNext)
    (hsa_x25 : sa.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * tNext)) :
    ∃ sb,
      sb.pc = BitVec.ofNat 64 (0x1000 + 4 * (if cap + 1 = 16 then 89 else 63)) ∧
      sb.mem = sa.mem ∧
      sb.getReg .x20 = BitVec.ofNat 64 (cap + 1) ∧
      sb.getReg .x22 = BitVec.ofNat 64 mask ∧
      sb.getReg .x23 = BitVec.ofNat 64 (openTrapdoorAddr + 512 + 32 * (cap + 1)) ∧
      sb.getReg .x14 = BitVec.ofNat 64 (scratchY0 + 32 * (cap + 1)) ∧
      sb.getReg .x15 = BitVec.ofNat 64 tNext ∧
      sb.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * tNext) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x14 → r ≠ .x20 → r ≠ .x23 → sb.getReg r = sa.getReg r) ∧
      execute (submission.image .opening) 5 sa false = pure ⟨.unfinished, sb, 5, 0⟩ := by
  have hslStep : HasSlice (submission.image .opening) 84 om1CapsStepInstrs :=
    slice_of_chunk hasSlice_chunkCaps 25 (by decide) (by decide)
  have ht1 := execute_linear_block (submission.image .opening) 84 om1CapsStepInstrs sa false
    hslStep hsa_pc (by intro i hi; simp only [om1CapsStepInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1CapsStepInstrs, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨sa1, hsa1_def⟩ : ∃ sa1, sa1 = om1CapsStepInstrs.foldl execInstrBr sa := ⟨_, rfl⟩
  rw [show om1CapsStepInstrs.length = 4 from rfl, ← hsa1_def] at ht1
  have hsa1_pc : sa1.pc = BitVec.ofNat 64 (0x1000 + 4 * 88) := by
    simp only [hsa1_def, om1CapsStepInstrs, List.foldl, execInstrBr, setPC_pc', hsa_pc, pc_add_four]
  have hsa1_mem : sa1.mem = sa.mem := by
    simp only [hsa1_def, om1CapsStepInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hsa1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x14 → r ≠ .x20 → r ≠ .x23 → sa1.getReg r = sa.getReg r := by
    intro r h6 h14 h20 h23
    simp only [hsa1_def, om1CapsStepInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h14, h20, h23, not_false_eq_true]
  have hsa1_x20 : sa1.getReg .x20 = BitVec.ofNat 64 (cap + 1) := by
    simp only [hsa1_def, om1CapsStepInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hsa_x20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
  have hsa1_x6 : sa1.getReg .x6 = BitVec.ofNat 64 16 := by
    simp only [hsa1_def, om1CapsStepInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 16 (by omega), BitVec.zero_add]
  have hsa1_x23 : sa1.getReg .x23 = BitVec.ofNat 64 (openTrapdoorAddr + 512 + 32 * (cap + 1)) := by
    simp only [hsa1_def, om1CapsStepInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hsa_x23, signExtend12_ofNat_lt 32 (by omega), add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hsa1_x14 : sa1.getReg .x14 = BitVec.ofNat 64 (scratchY0 + 32 * (cap + 1)) := by
    simp only [hsa1_def, om1CapsStepInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hsa_x14, signExtend12_ofNat_lt 32 (by omega), add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hbne_f : fetch (submission.image .opening) sa1 = some (.base (.BNE .x20 .x6 0x1f9c#13)) :=
    fetch_of_chunk hasSlice_chunkCaps 29 _ sa1 (by decide) (by decide) hsa1_pc
  have ht2 := execute_step_base (submission.image .opening) sa1 false (.BNE .x20 .x6 0x1f9c#13) hbne_f rfl rfl
  refine ⟨execInstrBr sa1 (.BNE .x20 .x6 0x1f9c#13), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hlast : cap + 1 = 16
    · simp only [hlast, ↓reduceIte, execInstrBr, hsa1_x20, hsa1_x6, hsa1_pc,
        bne_self_eq_false, Bool.false_eq_true, setPC_pc', pc_add_four]
    · have hne : ¬(BitVec.ofNat 64 (cap + 1) = BitVec.ofNat 64 16) := by
        intro heq; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cap + 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 16 < 2 ^ 64 by omega)] at this; omega
      simp only [hlast, ↓reduceIte, execInstrBr, hsa1_x20, hsa1_x6, hsa1_pc,
        bne_iff_ne, ne_eq, hne, not_false_eq_true, setPC_pc', se13_om1CapsBack]
      exact pc_sub_delta 88 25 (by omega)
  · rw [execInstrBr_br_mem _ _ (Or.inl ⟨_, _, _, rfl⟩), hsa1_mem]
  · rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩), hsa1_x20]
  · rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩),
        hsa1_reg .x22 (by decide) (by decide) (by decide) (by decide), hsa_x22]
  · rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩), hsa1_x23]
  · rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩), hsa1_x14]
  · rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩),
        hsa1_reg .x15 (by decide) (by decide) (by decide) (by decide), hsa_x15]
  · rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩),
        hsa1_reg .x25 (by decide) (by decide) (by decide) (by decide), hsa_x25]
  · intro r h6 h14 h20 h23
    rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩), hsa1_reg r h6 h14 h20 h23]
  · rw [show (5 : Nat) = 4 + 1 from rfl, execute_compose_pure ht1, ht2]
    simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

private theorem execute_om1CapsIter (p : Fin 16 → Bool) (mask : Nat)
    (hmaskLt : mask < 2 ^ 16)
    (hmaskBit : ∀ v : Fin 16, (mask / 2 ^ v.val) &&& 1 = if p v then 1 else 0)
    (y : Fin 16 → GF256)
    (cap : Nat) (hcap : cap < 16) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 63))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 cap)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 mask)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (openTrapdoorAddr + 512 + 32 * cap))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (scratchY0 + 32 * cap))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (capsBefore p cap).length)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * (capsBefore p cap).length))
    (hcapVal : readDigest s (openTrapdoorAddr + 512 + 32 * cap) = (y ⟨cap, hcap⟩).bits) :
    let steps := if p ⟨cap, hcap⟩ then 26 else 16
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if cap + 1 = 16 then 89 else 63)) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (cap + 1) ∧
      s'.getReg .x22 = BitVec.ofNat 64 mask ∧
      s'.getReg .x23 = BitVec.ofNat 64 (openTrapdoorAddr + 512 + 32 * (cap + 1)) ∧
      s'.getReg .x14 = BitVec.ofNat 64 (scratchY0 + 32 * (cap + 1)) ∧
      s'.getReg .x15 = BitVec.ofNat 64 (capsBefore p (cap + 1)).length ∧
      s'.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * (capsBefore p (cap + 1)).length) ∧
      readDigest s' (scratchY0 + 32 * cap) = (y ⟨cap, hcap⟩).bits ∧
      (p ⟨cap, hcap⟩ = true →
        readDigest s' (openProofAddr + 32 * (capsBefore p cap).length) = (y ⟨cap, hcap⟩).bits) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x14 → r ≠ .x15 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 →
        s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchY0 + 32 * cap ∨ scratchY0 + 32 * (cap + 1) ≤ w.toNat) →
        (w.toNat < openProofAddr + 32 * (capsBefore p cap).length ∨
          openProofAddr + 32 * (capsBefore p (cap + 1)).length ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) steps s false =
        pure ⟨.unfinished, s', steps, 0⟩ := by
  intro steps
  have hbef_le : (capsBefore p cap).length ≤ 16 :=
    le_trans (capsBefore_length_le p cap) (capsOf_length_le p)
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- [63..70]: copyDigest x23 x14 0 0
  have hslCp1 : HasSlice (submission.image .opening) 63 (copyDigestInstrs .x23 .x14 0 0) :=
    slice_of_chunk hasSlice_chunkCaps 4 (by decide) (by decide)
  rcases execute_copyDigest_post (submission.image .opening) 63 .x23 .x14 0 0
    (openTrapdoorAddr + 512 + 32 * cap) (scratchY0 + 32 * cap) s hslCp1 hpc hx23 hx14
    (by decide) (by decide) (by omega) (by omega) (by unfold openTrapdoorAddr; omega)
    (by unfold scratchY0; omega) (by omega) (by omega)
    (by unfold openTrapdoorAddr; omega) (by unfold scratchY0; omega)
    (Or.inr (Or.inl (by unfold openTrapdoorAddr scratchY0; omega))) with
    ⟨s1, hs1_pc, hs1_y, hs1_reg, hs1_mem, hs1_ex⟩
  simp only [Nat.add_zero] at hs1_y hs1_mem
  rw [hcapVal] at hs1_y
  -- [71..72]: SRL x6 x22 x20; ANDI x6 x6 1
  have hslBit : HasSlice (submission.image .opening) 71 om1CapsBitInstrs :=
    slice_of_chunk hasSlice_chunkCaps 12 (by decide) (by decide)
  have h2 := execute_linear_block (submission.image .opening) 71 om1CapsBitInstrs s1 false hslBit
    hs1_pc (by intro i hi; simp only [om1CapsBitInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1CapsBitInstrs, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = om1CapsBitInstrs.foldl execInstrBr s1 := ⟨_, rfl⟩
  rw [show om1CapsBitInstrs.length = 2 from rfl, ← hs2_def] at h2
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 73) := by
    simp only [hs2_def, om1CapsBitInstrs, List.foldl, execInstrBr, setPC_pc', hs1_pc, pc_add_four]
  have hs2_mem : s2.mem = s1.mem := by
    simp only [hs2_def, om1CapsBitInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs2_reg : ∀ r : Reg, r ≠ .x6 → s2.getReg r = s.getReg r := by
    intro r hr
    simp only [hs2_def, om1CapsBitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne' _ _ hr, hs1_reg r hr]
  have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (if p ⟨cap, hcap⟩ then 1 else 0) := by
    simp only [hs2_def, om1CapsBitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
      hs1_reg .x22 (by decide), hs1_reg .x20 (by decide), hx22, hx20,
      signExtend12_ofNat_lt 1 (by omega)]
    rw [bv_ushr_reg _ _ (lt_trans hmaskLt (by omega)) (by omega),
        bv_and_one _ (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hmaskLt (by omega))),
        hmaskBit ⟨cap, hcap⟩]
  -- [73]: BEQ x6 x0 +44
  have hbeq_f : fetch (submission.image .opening) s2 = some (.base (.BEQ .x6 .x0 0x002c#13)) :=
    fetch_of_chunk hasSlice_chunkCaps 14 _ s2 (by decide) (by decide) hs2_pc
  have h3 := execute_step_base (submission.image .opening) s2 false (.BEQ .x6 .x0 0x002c#13) hbeq_f rfl rfl
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = execInstrBr s2 (.BEQ .x6 .x0 0x002c#13) := ⟨_, rfl⟩
  rw [← hs3_def] at h3
  have hs3_mem : s3.mem = s1.mem := by
    rw [hs3_def, execInstrBr_br_mem _ _ (Or.inr ⟨_, _, _, rfl⟩), hs2_mem]
  have hs3_reg : ∀ r : Reg, r ≠ .x6 → s3.getReg r = s.getReg r := by
    intro r hr; rw [hs3_def, execInstrBr_br_getReg _ _ _ (Or.inr ⟨_, _, _, rfl⟩), hs2_reg r hr]
  cases hp : p ⟨cap, hcap⟩
  · -- Untouched branch: BEQ taken -> [84..88] (16 steps)
    have hst_eq : steps = 16 := by simp only [steps, hp, Bool.false_eq_true, ↓reduceIte]
    have hlen_succ : (capsBefore p (cap + 1)).length = (capsBefore p cap).length := by
      rw [capsBefore_length_succ p cap hcap, hp]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 84) := by
      rw [hs3_def]; simp only [execInstrBr, hs2_x6, hp, Bool.false_eq_true, ↓reduceIte, getReg_x0', hs2_pc,
        show (BitVec.ofNat 64 0 == 0#64) = true by decide, setPC_pc', se13_om1CapsSkip, add_ofNat_eq]
    rcases execute_om1CapsTail cap mask (capsBefore p (cap + 1)).length hcap s3 hs3_pc
      (by rw [hs3_reg .x20 (by decide), hx20])
      (by rw [hs3_reg .x22 (by decide), hx22])
      (by rw [hs3_reg .x23 (by decide), hx23])
      (by rw [hs3_reg .x14 (by decide), hx14])
      (by rw [hs3_reg .x15 (by decide), hx15, hlen_succ])
      (by rw [hs3_reg .x25 (by decide), hx25, hlen_succ]) with
      ⟨sb, hsb_pc, hsb_mem, hsb_x20, hsb_x22, hsb_x23, hsb_x14, hsb_x15, hsb_x25, hsb_reg, hsb_ex⟩
    refine ⟨sb, hsb_pc, hsb_x20, hsb_x22, hsb_x23, hsb_x14, hsb_x15, hsb_x25, ?_, ?_, ?_, ?_, ?_⟩
    · rw [readDigest_congr sb s1 _ (fun _ _ => by simp only [MachineState.getMem, hsb_mem, hs3_mem]), hs1_y]
    · intro h; cases h
    · intro r h6 h14 h15 h20 h23 h25
      rw [hsb_reg r h6 h14 h20 h23, hs3_reg r h6]
    · intro w hwY _
      simp only [MachineState.getMem, hsb_mem, hs3_mem]
      exact hs1_mem w (by omega)
    · rw [hst_eq, show (16 : Nat) = 8 + (2 + (1 + 5)) from rfl,
          execute_compose_pure hs1_ex, execute_compose_pure h2, execute_compose_pure h3, hsb_ex]
      simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]
  · -- Touched branch: BEQ not taken -> [74..83] -> [84..88] (26 steps)
    have hst_eq : steps = 26 := by simp only [steps, hp, ↓reduceIte]
    have hlen_succ : (capsBefore p (cap + 1)).length = (capsBefore p cap).length + 1 := by
      rw [capsBefore_length_succ p cap hcap, hp]; simp only [↓reduceIte]
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 74) := by
      rw [hs3_def]; simp only [execInstrBr, hs2_x6, hp, ↓reduceIte, getReg_x0', hs2_pc,
        show (BitVec.ofNat 64 1 == 0#64) = false by decide, Bool.false_eq_true, setPC_pc', pc_add_four]
    -- [74..81]: copyDigest x23 x25 0 0
    have hslCp2 : HasSlice (submission.image .opening) 74 (copyDigestInstrs .x23 .x25 0 0) :=
      slice_of_chunk hasSlice_chunkCaps 15 (by decide) (by decide)
    rcases execute_copyDigest_post (submission.image .opening) 74 .x23 .x25 0 0
      (openTrapdoorAddr + 512 + 32 * cap) (openProofAddr + 32 * (capsBefore p cap).length)
      s3 hslCp2 hs3_pc (by rw [hs3_reg .x23 (by decide), hx23]) (by rw [hs3_reg .x25 (by decide), hx25])
      (by decide) (by decide) (by omega) (by omega) (by unfold openTrapdoorAddr; omega)
      (by unfold openProofAddr; omega) (by omega) (by omega)
      (by unfold openTrapdoorAddr; omega) (by unfold openProofAddr; omega)
      (Or.inl (by unfold openTrapdoorAddr openProofAddr; omega)) with
      ⟨s4, hs4_pc, hs4_pf, hs4_reg, hs4_mem, hs4_ex⟩
    simp only [Nat.add_zero] at hs4_pf hs4_mem
    have hs3_cap : readDigest s3 (openTrapdoorAddr + 512 + 32 * cap) = (y ⟨cap, hcap⟩).bits := by
      rw [readDigest_congr s3 s _ (fun j hj => by
        simp only [MachineState.getMem, hs3_mem]
        exact hs1_mem _ (Or.inr (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold openTrapdoorAddr; omega)]
          unfold openTrapdoorAddr scratchY0; omega))), hcapVal]
    rw [hs3_cap] at hs4_pf
    -- [82..83]: ADDI x25 x25 32; ADDI x15 x15 1
    have hslHit : HasSlice (submission.image .opening) 82 om1CapsHitTailInstrs :=
      slice_of_chunk hasSlice_chunkCaps 23 (by decide) (by decide)
    have h5 := execute_linear_block (submission.image .opening) 82 om1CapsHitTailInstrs s4 false
      hslHit hs4_pc (by intro i hi; simp only [om1CapsHitTailInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl)
      (by intro k hk; simp only [om1CapsHitTailInstrs, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = om1CapsHitTailInstrs.foldl execInstrBr s4 := ⟨_, rfl⟩
    rw [show om1CapsHitTailInstrs.length = 2 from rfl, ← hs5_def] at h5
    have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 84) := by
      simp only [hs5_def, om1CapsHitTailInstrs, List.foldl, execInstrBr, setPC_pc', hs4_pc, pc_add_four]
    have hs5_mem : s5.mem = s4.mem := by
      simp only [hs5_def, om1CapsHitTailInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs5_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x15 → r ≠ .x25 → s5.getReg r = s.getReg r := by
      intro r h6 h15 h25
      simp only [hs5_def, om1CapsHitTailInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h15, h25, not_false_eq_true, hs4_reg r h6, hs3_reg r h6]
    have hs5_x15 : s5.getReg .x15 = BitVec.ofNat 64 (capsBefore p (cap + 1)).length := by
      simp only [hs5_def, om1CapsHitTailInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hs4_reg .x15 (by decide), hs3_reg .x15 (by decide), hx15,
        signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq, hlen_succ]
    have hs5_x25 : s5.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * (capsBefore p (cap + 1)).length) := by
      simp only [hs5_def, om1CapsHitTailInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hs4_reg .x25 (by decide), hs3_reg .x25 (by decide), hx25,
        signExtend12_ofNat_lt 32 (by omega), add_ofNat_eq, hlen_succ]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rcases execute_om1CapsTail cap mask (capsBefore p (cap + 1)).length hcap s5 hs5_pc
      (by rw [hs5_reg .x20 (by decide) (by decide) (by decide), hx20])
      (by rw [hs5_reg .x22 (by decide) (by decide) (by decide), hx22])
      (by rw [hs5_reg .x23 (by decide) (by decide) (by decide), hx23])
      (by rw [hs5_reg .x14 (by decide) (by decide) (by decide), hx14])
      hs5_x15 hs5_x25 with
      ⟨sb, hsb_pc, hsb_mem, hsb_x20, hsb_x22, hsb_x23, hsb_x14, hsb_x15, hsb_x25, hsb_reg, hsb_ex⟩
    refine ⟨sb, hsb_pc, hsb_x20, hsb_x22, hsb_x23, hsb_x14, hsb_x15, hsb_x25, ?_, ?_, ?_, ?_, ?_⟩
    · rw [readDigest_congr sb s1 _ (fun j hj => by
        simp only [MachineState.getMem, hsb_mem, hs5_mem]
        have h1 := hs4_mem (BitVec.ofNat 64 (scratchY0 + 32 * cap + 8 * j)) (Or.inl (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]
          unfold scratchY0 openProofAddr; omega))
        simp only [MachineState.getMem, hs3_mem] at h1; exact h1), hs1_y]
    · intro _; rw [readDigest_congr sb s4 _ (fun _ _ => by simp only [MachineState.getMem, hsb_mem, hs5_mem]), hs4_pf]
    · intro r h6 h14 h15 h20 h23 h25
      rw [hsb_reg r h6 h14 h20 h23, hs5_reg r h6 h15 h25]
    · intro w hwY hwP
      simp only [MachineState.getMem, hsb_mem, hs5_mem]
      have h1 := hs4_mem w (by rw [hlen_succ] at hwP; omega)
      simp only [MachineState.getMem, hs3_mem] at h1
      rw [h1]; exact hs1_mem w (by omega)
    · rw [hst_eq, show (26 : Nat) = 8 + (2 + (1 + (8 + (2 + 5)))) from rfl,
          execute_compose_pure hs1_ex, execute_compose_pure h2, execute_compose_pure h3,
          execute_compose_pure hs4_ex, execute_compose_pure h5, hsb_ex]
      simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

private theorem execute_om1CapsLoop (p : Fin 16 → Bool) (mask : Nat)
    (hmaskLt : mask < 2 ^ 16)
    (hmaskBit : ∀ v : Fin 16, (mask / 2 ^ v.val) &&& 1 = if p v then 1 else 0)
    (y : Fin 16 → GF256) :
    ∀ (rem : Nat) (_hrem : rem < 16) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 63) →
      s.getReg .x20 = BitVec.ofNat 64 (15 - rem) →
      s.getReg .x22 = BitVec.ofNat 64 mask →
      s.getReg .x23 = BitVec.ofNat 64 (openTrapdoorAddr + 512 + 32 * (15 - rem)) →
      s.getReg .x14 = BitVec.ofNat 64 (scratchY0 + 32 * (15 - rem)) →
      s.getReg .x15 = BitVec.ofNat 64 (capsBefore p (15 - rem)).length →
      s.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * (capsBefore p (15 - rem)).length) →
      (∀ cap (hc : cap < 16), 15 - rem ≤ cap →
        readDigest s (openTrapdoorAddr + 512 + 32 * cap) = (y ⟨cap, hc⟩).bits) →
      let tRem := (capsOf p).length - (capsBefore p (15 - rem)).length
      let steps := 16 * (rem + 1) + 10 * tRem
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 89) ∧
        s'.getReg .x15 = BitVec.ofNat 64 (capsOf p).length ∧
        s'.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * (capsOf p).length) ∧
        (∀ cap (hc : cap < 16), 15 - rem ≤ cap →
          readDigest s' (scratchY0 + 32 * cap) = (y ⟨cap, hc⟩).bits) ∧
        (∀ k (hk : k < (capsOf p).length),
          (capsBefore p (15 - rem)).length ≤ k →
          readDigest s' (openProofAddr + 32 * k) = (y ((capsOf p).get ⟨k, hk⟩)).bits) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x14 → r ≠ .x15 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 →
          s'.getReg r = s.getReg r) ∧
        (∀ w : Word,
          (w.toNat < scratchY0 + 32 * (15 - rem) ∨ scratchY0 + 512 ≤ w.toNat) →
          (w.toNat < openProofAddr + 32 * (capsBefore p (15 - rem)).length ∨
            openProofAddr + 32 * (capsOf p).length ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        execute (submission.image .opening) steps s false =
          pure ⟨.unfinished, s', steps, 0⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc hx20 hx22 hx23 hx14 hx15 hx25 hcaps tRem steps
    have h16 : (15 - 0) + 1 = 16 := rfl
    have hbef16 := capsBefore_16 p
    have hlen16 : (capsOf p).length = (capsBefore p 15).length + if p ⟨15, by omega⟩ then 1 else 0 := by
      rw [← hbef16]; exact capsBefore_length_succ p 15 (by omega)
    rcases execute_om1CapsIter p mask hmaskLt hmaskBit y 15 (by omega) s hpc hx20 hx22 hx23 hx14 hx15 hx25
      (hcaps 15 (by omega) (by omega)) with
      ⟨s', hs'_pc, _, _, _, _, hs'_x15, hs'_x25, hs'_y, hs'_pf, hs'_reg, hs'_mem, hs'_ex⟩
    simp only [h16, ↓reduceIte, hbef16] at hs'_pc hs'_x15 hs'_x25 hs'_mem
    have hsteps_eq : steps = if p ⟨15, by omega⟩ then 26 else 16 := by
      simp only [steps, tRem, hlen16]
      cases p ⟨15, by omega⟩ <;> simp
    refine ⟨s', hs'_pc, hs'_x15, hs'_x25, ?_, ?_, hs'_reg, ?_, ?_⟩
    · intro cap hc hge
      have hcap15 : cap = 15 := by omega
      subst hcap15; exact hs'_y
    · intro k hk hge
      simp only [Nat.sub_zero] at hge
      cases hp : p ⟨15, by omega⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlen16; omega
      · simp only [hp, ↓reduceIte] at hlen16
        have hk_eq : k = (capsBefore p 15).length := by omega
        subst hk_eq
        rw [capsOf_get_at_before p 15 (by omega) hp hk]
        exact hs'_pf hp
    · intro w hwY hwP; exact hs'_mem w (by omega) (by omega)
    · rw [hsteps_eq]; exact hs'_ex
  | succ rem' ih =>
    intro hrem s hpc hx20 hx22 hx23 hx14 hx15 hx25 hcaps tRem steps
    have hcap : 15 - (rem' + 1) < 16 := by omega
    have hnxt : (15 - (rem' + 1)) + 1 = 15 - rem' := by omega
    have hne16 : 15 - rem' ≠ 16 := by omega
    have hbef_le : (capsBefore p (15 - rem')).length ≤ (capsOf p).length :=
      capsBefore_length_le p (15 - rem')
    have hlen_step : (capsBefore p (15 - rem')).length =
        (capsBefore p (15 - (rem' + 1))).length + if p ⟨15 - (rem' + 1), hcap⟩ then 1 else 0 := by
      rw [← hnxt]; exact capsBefore_length_succ p (15 - (rem' + 1)) hcap
    rcases execute_om1CapsIter p mask hmaskLt hmaskBit y (15 - (rem' + 1)) hcap s hpc hx20 hx22 hx23 hx14 hx15 hx25
      (hcaps (15 - (rem' + 1)) hcap (by omega)) with
      ⟨s1, hs1_pc, hs1_x20, hs1_x22, hs1_x23, hs1_x14, hs1_x15, hs1_x25, hs1_y, hs1_pf, hs1_reg, hs1_mem, hs1_ex⟩
    simp only [hnxt, hne16, ↓reduceIte] at hs1_pc hs1_x20 hs1_x23 hs1_x14 hs1_x15 hs1_x25 hs1_mem
    have hs1_caps : ∀ cap (hc : cap < 16), 15 - rem' ≤ cap →
        readDigest s1 (openTrapdoorAddr + 512 + 32 * cap) = (y ⟨cap, hc⟩).bits := by
      intro cap hc hge
      rw [readDigest_congr s1 s _ (fun j hj => hs1_mem _
        (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold openTrapdoorAddr; omega)]
                    unfold openTrapdoorAddr scratchY0; omega))
        (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold openTrapdoorAddr; omega)]
                    unfold openTrapdoorAddr openProofAddr; omega))),
        hcaps cap hc (by omega)]
    rcases ih (by omega) s1 hs1_pc hs1_x20 hs1_x22 hs1_x23 hs1_x14 hs1_x15 hs1_x25 hs1_caps with
      ⟨sf, hsf_pc, hsf_x15, hsf_x25, hsf_y, hsf_pf, hsf_reg, hsf_mem, hsf_ex⟩
    have hsteps_split : steps =
        (if p ⟨15 - (rem' + 1), hcap⟩ then 26 else 16) +
        (16 * (rem' + 1) + 10 * ((capsOf p).length - (capsBefore p (15 - rem')).length)) := by
      simp only [steps, tRem]
      cases hp : p ⟨15 - (rem' + 1), hcap⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlen_step ⊢; omega
      · simp only [hp, ↓reduceIte] at hlen_step ⊢; omega
    refine ⟨sf, hsf_pc, hsf_x15, hsf_x25, ?_, ?_, ?_, ?_, ?_⟩
    · intro cap hc hge
      by_cases heq : cap = 15 - (rem' + 1)
      · subst heq
        rw [readDigest_congr sf s1 _ (fun j hj => hsf_mem _
          (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; omega))
          (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]
                      unfold scratchY0 openProofAddr; omega))), hs1_y]
      · exact hsf_y cap hc (by omega)
    · intro k hk hge
      by_cases hlt : k < (capsBefore p (15 - rem')).length
      · cases hp : p ⟨15 - (rem' + 1), hcap⟩
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlen_step; omega
        · simp only [hp, ↓reduceIte] at hlen_step
          have hk_eq : k = (capsBefore p (15 - (rem' + 1))).length := by omega
          subst hk_eq
          have hbef16_cur : (capsBefore p (15 - (rem' + 1))).length ≤ 16 :=
            le_trans (capsBefore_length_le p _) (capsOf_length_le p)
          rw [capsOf_get_at_before p (15 - (rem' + 1)) hcap hp hk]
          rw [readDigest_congr sf s1 _ (fun j hj => hsf_mem _
            (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold openProofAddr; omega)]
                        unfold scratchY0 openProofAddr; omega))
            (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold openProofAddr; omega)]; omega))),
            hs1_pf hp]
      · exact hsf_pf k hk (by omega)
    · intro r h6 h14 h15 h20 h23 h25
      rw [hsf_reg r h6 h14 h15 h20 h23 h25, hs1_reg r h6 h14 h15 h20 h23 h25]
    · intro w hwY hwP
      have hmono : (capsBefore p (15 - (rem' + 1))).length ≤ (capsBefore p (15 - rem')).length := by
        rw [hlen_step]; omega
      rw [hsf_mem w (by omega) (by omega), hs1_mem w (by omega) (by omega)]
    · rw [hsteps_split, execute_compose_pure hs1_ex, hsf_ex]
      simp only [pure_bind, Execution.charge, Nat.add_zero]

theorem execute_om1_phase2 (positions : Positions) (y : Fin 16 → GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 59))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 openTrapdoorAddr)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (touchedMask positions))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 openProofAddr)
    (hcaps : ∀ cap (hc : cap < 16), readDigest s (openTrapdoorAddr + 512 + 32 * cap) = (y ⟨cap, hc⟩).bits) :
    let t := (touchedCaps positions).length
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 90) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * t) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedT)) = BitVec.ofNat 64 t ∧
      (∀ cap (hc : cap < 16), readDigest s' (scratchY0 + 32 * cap) = (y ⟨cap, hc⟩).bits) ∧
      (∀ k (hk : k < t), readDigest s' (openProofAddr + 32 * k) = (y ((touchedCaps positions).get ⟨k, hk⟩)).bits) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x14 → r ≠ .x15 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 →
        s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchY0 ∨ scratchY0 + 512 ≤ w.toNat) →
        (w.toNat < openProofAddr ∨ openProofAddr + 32 * t ≤ w.toNat) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedT) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) (om1CapsSteps t) s false =
        pure ⟨.unfinished, s', om1CapsSteps t, 0⟩ := by
  intro t
  have hslInit : HasSlice (submission.image .opening) 59 om1CapsInitInstrs :=
    slice_of_chunk hasSlice_chunkCaps 0 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) 59 om1CapsInitInstrs s false
    hslInit hpc (by intro i hi; simp only [om1CapsInitInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1CapsInitInstrs, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = om1CapsInitInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show om1CapsInitInstrs.length = 4 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 63) := by
    simp only [hs1_def, om1CapsInitInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, om1CapsInitInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x14 → r ≠ .x15 → r ≠ .x20 → r ≠ .x23 → s1.getReg r = s.getReg r := by
    intro r h14 h15 h20 h23
    simp only [hs1_def, om1CapsInitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h14, h15, h20, h23, not_false_eq_true]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 (15 - 15) := by
    simp only [hs1_def, om1CapsInitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]
  have hs1_x23 : s1.getReg .x23 = BitVec.ofNat 64 (openTrapdoorAddr + 512 + 32 * (15 - 15)) := by
    simp only [hs1_def, om1CapsInitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hx9, signExtend12_ofNat_lt 0x200 (by omega), add_ofNat_eq]
  have hs1_x14 : s1.getReg .x14 = BitVec.ofNat 64 (scratchY0 + 32 * (15 - 15)) := by
    simp only [hs1_def, om1CapsInitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0x200 (by omega), BitVec.zero_add]; rfl
  have hs1_x15 : s1.getReg .x15 = BitVec.ofNat 64 (capsBefore (touchedPred positions) (15 - 15)).length := by
    rw [show 15 - 15 = 0 from rfl, capsBefore_zero]
    simp only [hs1_def, om1CapsInitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add, List.length_nil]
  rcases execute_om1CapsLoop (touchedPred positions) (touchedMask positions)
    (touchedMask_lt positions) (testBit_touchedMask_pred positions)
    y 15 (by omega) s1 hs1_pc hs1_x20
    (by rw [hs1_reg .x22 (by decide) (by decide) (by decide) (by decide), hx22])
    hs1_x23 hs1_x14 hs1_x15
    (by rw [show 15 - 15 = 0 from rfl, capsBefore_zero, List.length_nil, Nat.mul_zero,
            Nat.add_zero, hs1_reg .x25 (by decide) (by decide) (by decide) (by decide), hx25])
    (fun cap hc _ => by rw [readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem])]; exact hcaps cap hc) with
    ⟨s2, hs2_pc, hs2_x15, hs2_x25, hs2_y, hs2_pf, hs2_reg, hs2_mem, hs2_ex⟩
  have hlen_t : (capsOf (touchedPred positions)).length - (capsBefore (touchedPred positions) (15 - 15)).length = t := by
    rw [show 15 - 15 = 0 from rfl, capsBefore_zero, List.length_nil, Nat.sub_zero, capsOf_touchedPred]
  simp only [show 15 - 15 = 0 from rfl, capsBefore_zero, List.length_nil, Nat.sub_zero,
    Nat.mul_zero, Nat.add_zero, capsOf_touchedPred] at hs2_x15 hs2_x25 hs2_y hs2_pf hs2_mem
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x3 (by decide) (by decide) (by decide) (by decide), hx3]
  have hsd_f : fetch (submission.image .opening) s2 = some (.base (.SD .x3 .x15 0x310#12)) :=
    fetch_of_chunk hasSlice_chunkCaps 30 _ s2 (by decide) (by decide) hs2_pc
  have hsd_mv : memoryArgumentsValid s2 (.SD .x3 .x15 0x310#12) = true := by
    simp only [memoryArgumentsValid, memAccess, hs2_x3, signExtend12_ofNat_lt 0x310 (by omega), add_ofNat_eq]
    exact memValid_ld_sd scratchState 0x310 (by unfold scratchState; omega)
      (by unfold scratchState MEMORY_BYTES; omega) (by unfold scratchState; omega)
  have h3 := execute_step_base (submission.image .opening) s2 false (.SD .x3 .x15 0x310#12) hsd_f rfl hsd_mv
  refine ⟨execInstrBr s2 (.SD .x3 .x15 0x310#12), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  · simp only [execInstrBr, getReg_setPC', getReg_setMem', hs2_x25]; rfl
  · simp only [execInstrBr, getMem_setPC', hs2_x3, hs2_x15,
      signExtend12_ofNat_lt 0x310 (by omega), add_ofNat_eq, show offSavedT = 0x310 from rfl,
      getMem_setMem_eq']; rfl
  · intro cap hc
    rw [readDigest_congr _ s2 _ (fun j hj => by
      simp only [execInstrBr, getMem_setPC', hs2_x3, signExtend12_ofNat_lt 0x310 (by omega), add_ofNat_eq]
      apply getMem_setMem_ne'; intro heq; have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show scratchY0 + 32 * cap + 8 * j < 2 ^ 64 by unfold scratchY0; omega),
        Nat.mod_eq_of_lt (show scratchState + 0x310 < 2 ^ 64 by unfold scratchState; omega)] at this
      unfold scratchY0 scratchState at this; omega)]
    exact hs2_y cap hc (by omega)
  · intro k hk
    have ht_le : t ≤ 16 := touchedCaps_length_le positions
    rw [readDigest_congr _ s2 _ (fun j hj => by
      simp only [execInstrBr, getMem_setPC', hs2_x3, signExtend12_ofNat_lt 0x310 (by omega), add_ofNat_eq]
      apply getMem_setMem_ne'; intro heq; have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show openProofAddr + 32 * k + 8 * j < 2 ^ 64 by unfold openProofAddr; omega),
        Nat.mod_eq_of_lt (show scratchState + 0x310 < 2 ^ 64 by unfold scratchState; omega)] at this
      unfold openProofAddr scratchState at this; omega)]
    exact hs2_pf k hk (by omega)
  · intro r h6 h14 h15 h20 h23 h25
    simp only [execInstrBr, getReg_setPC', getReg_setMem',
      hs2_reg r h6 h14 h15 h20 h23 h25, hs1_reg r h14 h15 h20 h23]
  · intro w hwY hwP hwT
    simp only [execInstrBr, getMem_setPC', hs2_x3, signExtend12_ofNat_lt 0x310 (by omega),
      add_ofNat_eq, show offSavedT = 0x310 from rfl] at hwT ⊢
    rw [getMem_setMem_ne' _ _ hwT, hs2_mem w hwY hwP]
    simp only [MachineState.getMem, hs1_mem]
  · have hsteps : om1CapsSteps t = 4 + ((16 * (15 + 1) + 10 * ((capsOf (touchedPred positions)).length - (capsBefore (touchedPred positions) (15 - 15)).length)) + 1) := by
      rw [hlen_t]; unfold om1CapsSteps; omega
    rw [hsteps, execute_compose_pure h1, execute_compose_pure hs2_ex, h3]
    simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

end CommitGolfCandidate.OpeningSetupCaps
