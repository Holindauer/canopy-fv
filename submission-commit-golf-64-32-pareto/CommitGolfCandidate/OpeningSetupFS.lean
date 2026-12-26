import CommitGolfCandidate.OpeningChunks
import CommitGolfCandidate.Rv64Helpers
import CommitGolfCandidate.VcrMacrosExtra

/-! # Mode 1 Setup Phase 4: Fiat–Shamir Initialization & Cap Absorption (`116 → 205`)

Executes `[116..204]` of `openingCode 24`:
1. Writes `fsInitTag mask` to `scratchCompress + 0`, copies `rt` from `offRT` to `scratchCompress + 32`,
   compresses to obtain `st0 = combine compress (fsInitTag mask) rt`, and copies `st0` to `offTR`.
2. Loops `cap = 0..15`: for each touched cap (`mask[cap] = 1`), absorbs `y cap` from `scratchY0 + 32 * cap`
   into `offTR` via `fsAbsorb`.
3. Copies final `offTR` (`gamma = fsAbsorbCaps compress rt mask capRoots`) to `offGamma`.

Total: `om1FsSteps t = 162 + 32 * t` steps, `om1FsCycles t` cycles, `1 + t` compression calls. -/

namespace CommitGolfCandidate.OpeningSetupFS

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices
open CommitGolfCandidate.CanopyVCRSpec CommitGolfCandidate.VcrMacrosExtra
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.OpeningChunks

private def om1FsLoadConstInstrs : List Instr :=
  [.ADDI .x6 .x0 0x000#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x086#12,
   .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x414#12, .SLLI .x6 .x6 0x0b#6,
   .ADDI .x6 .x6 0x727#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x541#12,
   .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x320#12, .SLLI .x6 .x6 0x0b#6,
   .ADDI .x6 .x6 0x000#12]

private def om1FsStoreTagInstrs : List Instr :=
  [.LD .x7 .x3 0x308#12, .ADD .x6 .x6 .x7,
   .SD .x21 .x6 0x000#12, .SD .x21 .x0 0x008#12, .SD .x21 .x0 0x010#12,
   .SD .x21 .x0 0x018#12]

private def om1FsBitInstrs : List Instr :=
  [.LD .x6 .x3 0x308#12, .SRL .x6 .x6 .x20, .ANDI .x6 .x6 0x001#12]

private def om1FsAddrInstrs : List Instr :=
  [.SLLI .x6 .x20 0x05#6, .ADDI .x22 .x6 0x200#12]

private def om1FsEndInstrs : List Instr :=
  [.ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x010#12]

private theorem se13_om1FsSkip : signExtend13 0x0084#13 = BitVec.ofNat 64 (4 * 33) := by decide
private theorem se13_om1FsBack : signExtend13 0x1f68#13 = -BitVec.ofNat 64 (4 * 38) := by decide

private theorem fsTagConst_eval :
    (((((((((((BitVec.ofNat 64 0 <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 0x086)
      <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 0x414)
      <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 0x727)
      <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 0x541)
      <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 0x320)
      <<< (0x0b#6 : BitVec 6).toNat) + BitVec.ofNat 64 0 =
    BitVec.ofNat 64 0x43414E4F50590000 := by decide

private theorem execute_om1FsEnd (cap : Nat) (hcap : cap < 16) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 194))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 cap) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if cap + 1 = 16 then 197 else 158)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x20 = BitVec.ofNat 64 (cap + 1) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s'.getReg r = s.getReg r) ∧
      execute (submission.image .opening) 3 s false = pure ⟨.unfinished, s', 3, 0⟩ := by
  have hsl : HasSlice (submission.image .opening) 194 om1FsEndInstrs :=
    slice_of_chunk hasSlice_chunkFs 78 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) 194 om1FsEndInstrs s false
    hsl hpc
    (by intro i hi; simp only [om1FsEndInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1FsEndInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = om1FsEndInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show om1FsEndInstrs.length = 2 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 196) := by
    simp only [hs1_def, om1FsEndInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, om1FsEndInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s1.getReg r = s.getReg r := by
    intro r h6 h20
    simp only [hs1_def, om1FsEndInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h20, not_false_eq_true]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 (cap + 1) := by
    simp only [hs1_def, om1FsEndInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
      hx20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 16 := by
    simp only [hs1_def, om1FsEndInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 16 (by omega), BitVec.zero_add]
  have hbne_f : fetch (submission.image .opening) s1 = some (.base (.BNE .x20 .x6 0x1f68#13)) :=
    fetch_of_chunk hasSlice_chunkFs 80 _ s1 (by decide) (by decide) hs1_pc
  have h2 := execute_step_base (submission.image .opening) s1 false (.BNE .x20 .x6 0x1f68#13) hbne_f rfl rfl
  refine ⟨execInstrBr s1 (.BNE .x20 .x6 0x1f68#13), ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hlast : cap + 1 = 16
    · have hne : (s1.getReg .x20 != s1.getReg .x6) = false := by
        rw [hs1_x20, hs1_x6, hlast]; decide
      simp only [execInstrBr, hne, Bool.false_eq_true, ↓reduceIte, setPC_pc', hs1_pc, pc_add_four, hlast]
    · have hne : (s1.getReg .x20 != s1.getReg .x6) = true := by
        rw [hs1_x20, hs1_x6, bne_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cap + 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show (16 : Nat) < 2 ^ 64 by omega)] at this
        omega
      simp only [execInstrBr, hne, ↓reduceIte, setPC_pc', hs1_pc, se13_om1FsBack,
        pc_sub_delta 196 38 (by omega), hlast]
  · rw [execInstrBr_br_mem _ _ (Or.inl ⟨_, _, _, rfl⟩), hs1_mem]
  · rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩), hs1_x20]
  · intro r h6 h20; rw [execInstrBr_br_getReg _ _ _ (Or.inl ⟨_, _, _, rfl⟩), hs1_reg r h6 h20]
  · rw [show (3 : Nat) = 2 + 1 from rfl, execute_compose_pure h1, h2]
    simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

private theorem execute_om1FsIter {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (p : Fin 16 → Bool) (mask : Nat) (hmaskLt : mask < 2 ^ 16)
    (hmaskBit : ∀ v : Fin 16, (mask / 2 ^ v.val) &&& 1 = if p v then 1 else 0)
    (y : Fin 16 → GF256) (cap : Nat) (hcap : cap < 16) (tr : Digest) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 158))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 cap)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hmaskM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 mask)
    (htrM : readDigest s (scratchState + offTR) = tr)
    (hyM : readDigest s (scratchY0 + 32 * cap) = (y ⟨cap, hcap⟩).bits) :
    let hit := p ⟨cap, hcap⟩
    let tr' := if hit then combine compress tr (y ⟨cap, hcap⟩).bits else tr
    let steps := if hit then 39 else 7
    let cyc := if hit then 38 + COMPRESSION_CYCLES else 7
    let calls := if hit then 1 else 0
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if cap + 1 = 16 then 197 else 158)) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (cap + 1) ∧
      readDigest s' (scratchState + offTR) = tr' ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x20 → r ≠ .x22 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) steps s false) =
        pure ⟨.unfinished, s', cyc, calls⟩ := by
  intro hit tr' steps cyc calls
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hslBit : HasSlice (submission.image .opening) 158 om1FsBitInstrs :=
    slice_of_chunk hasSlice_chunkFs 42 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) 158 om1FsBitInstrs s false
    hslBit hpc
    (by intro i hi; simp only [om1FsBitInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1FsBitInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, om1FsBitInstrs,
            memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x308 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = om1FsBitInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show om1FsBitInstrs.length = 3 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 161) := by
    simp only [hs1_def, om1FsBitInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, om1FsBitInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → s1.getReg r = s.getReg r := by
    intro r h6
    simp only [hs1_def, om1FsBitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, not_false_eq_true]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 (if hit then 1 else 0) := by
    simp only [hs1_def, om1FsBitInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, hx20, signExtend12_ofNat_lt 0x308 (by omega), signExtend12_ofNat_lt 1 (by omega),
      add_ofNat_eq]
    rw [show (0x308 : Nat) = offSavedMask from rfl, hmaskM,
        bv_ushr_reg mask cap (by omega) (by omega),
        bv_and_one _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    exact congrArg (BitVec.ofNat 64) (hmaskBit ⟨cap, hcap⟩)
  have hbeq_f : fetch (submission.image .opening) s1 = some (.base (.BEQ .x6 .x0 0x0084#13)) :=
    fetch_of_chunk hasSlice_chunkFs 45 _ s1 (by decide) (by decide) hs1_pc
  have h2 := execute_step_base (submission.image .opening) s1 false (.BEQ .x6 .x0 0x0084#13) hbeq_f rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BEQ .x6 .x0 0x0084#13) := ⟨_, rfl⟩
  rw [← hs2_def] at h2
  have hs2_mem : s2.mem = s.mem := by
    rw [hs2_def, execInstrBr_br_mem _ _ (Or.inr ⟨_, _, _, rfl⟩), hs1_mem]
  have hs2_reg : ∀ r : Reg, r ≠ .x6 → s2.getReg r = s.getReg r := by
    intro r h6; rw [hs2_def, execInstrBr_br_getReg _ _ _ (Or.inr ⟨_, _, _, rfl⟩), hs1_reg r h6]
  cases hhit : p ⟨cap, hcap⟩
  · -- miss: jump to 194
    have hst : steps = 7 := by simp [steps, hit, hhit]
    have hcy : cyc = 7 := by simp [cyc, hit, hhit]
    have hca : calls = 0 := by simp [calls, hit, hhit]
    have htr' : tr' = tr := by simp [tr', hit, hhit]
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 194) := by
      rw [hs2_def]; simp only [execInstrBr, hs1_x6, hit, hhit, Bool.false_eq_true, ↓reduceIte,
        getReg_x0', hs1_pc, show (BitVec.ofNat 64 0 == 0#64) = true by decide, setPC_pc',
        se13_om1FsSkip, add_ofNat_eq]
    rcases execute_om1FsEnd cap hcap s2 hs2_pc (by rw [hs2_reg .x20 (by decide), hx20]) with
      ⟨s3, hs3_pc, hs3_mem, hs3_x20, hs3_reg, hs3_ex⟩
    refine ⟨s3, hs3_pc, hs3_x20, ?_, ?_, ?_, ?_⟩
    · rw [htr', readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem, hs2_mem])]
      exact htrM
    · intro r _ h6 _ _ _ _ h20 _
      rw [hs3_reg r h6 h20, hs2_reg r h6]
    · intro w _ _; simp only [MachineState.getMem, hs3_mem, hs2_mem]
    · rw [hst, hcy, hca, show (7 : Nat) = 3 + (1 + 3) from rfl,
          execute_compose_pure h1, execute_compose_pure h2, hs3_ex]
      simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero, simulateQ_pure]
  · -- hit: compute x22 = scratchY0 + 32 * cap, fsAbsorb, loop end
    have hst : steps = 39 := by simp [steps, hit, hhit]
    have hcy : cyc = 38 + COMPRESSION_CYCLES := by simp [cyc, hit, hhit]
    have hca : calls = 1 := by simp [calls, hit, hhit]
    have htr' : tr' = combine compress tr (y ⟨cap, hcap⟩).bits := by simp [tr', hit, hhit]
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 162) := by
      rw [hs2_def]; simp only [execInstrBr, hs1_x6, hit, hhit, ↓reduceIte, getReg_x0', hs1_pc,
        show (BitVec.ofNat 64 1 == 0#64) = false by decide, Bool.false_eq_true, setPC_pc', pc_add_four]
    have hslAddr : HasSlice (submission.image .opening) 162 om1FsAddrInstrs :=
      slice_of_chunk hasSlice_chunkFs 46 (by decide) (by decide)
    have h3 := execute_linear_block (submission.image .opening) 162 om1FsAddrInstrs s2 false
      hslAddr hs2_pc
      (by intro i hi; simp only [om1FsAddrInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> rfl)
      (by intro k hk; simp only [om1FsAddrInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k <;> rfl)
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = om1FsAddrInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
    rw [show om1FsAddrInstrs.length = 2 from rfl, ← hs3_def] at h3
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 164) := by
      simp only [hs3_def, om1FsAddrInstrs, List.foldl, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
    have hs3_mem : s3.mem = s.mem := by
      simp only [hs3_def, om1FsAddrInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem', hs2_mem]
    have hs3_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x22 → s3.getReg r = s.getReg r := by
      intro r h6 h22
      simp only [hs3_def, om1FsAddrInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h6, h22, not_false_eq_true]
      exact hs2_reg r h6
    have hs3_x22 : s3.getReg .x22 = BitVec.ofNat 64 (scratchY0 + 32 * cap) := by
      simp only [hs3_def, om1FsAddrInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
        hs2_reg .x20 (by decide), hx20, signExtend12_ofNat_lt 0x200 (by omega)]
      rw [show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k cap 5 (by omega), add_ofNat_eq]
      congr 1; unfold scratchY0; omega
    -- fsAbsorb at 164..193 (30 insns)
    have hslAbs : HasSlice (submission.image .opening) 164 (fsAbsorbInstrs .x22 0) :=
      slice_of_chunk hasSlice_chunkFs 48 (by decide) (by decide)
    rcases execute_fsAbsorb (submission.image .opening) 164 .x22 0 (scratchY0 + 32 * cap) s3 false
      hslAbs hs3_pc (by rw [hs3_reg .x3 (by decide) (by decide), hx3])
      (by rw [hs3_reg .x21 (by decide) (by decide), hx21]) hs3_x22 (by decide)
      (by omega) (by omega) (by unfold scratchY0; omega) (by unfold scratchY0; omega)
      (Or.inr (by unfold scratchCompress scratchY0; omega)) with ⟨sOf, hsOf_post, hsOf_ex⟩
    have hs3_tr : readDigest s3 (scratchState + offTR) = tr := by
      rw [readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem])]; exact htrM
    have hs3_y : readDigest s3 (scratchY0 + 32 * cap + 0) = (y ⟨cap, hcap⟩).bits := by
      rw [Nat.add_zero, readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem])]
      exact hyM
    let ans : Digest := combine compress tr (y ⟨cap, hcap⟩).bits
    have hans_eq : compress (readDigest s3 (scratchY0 + 32 * cap + 0) ++ readDigest s3 (scratchState + offTR)) = ans := by
      rw [hs3_y, hs3_tr]; rfl
    rcases hsOf_post ans with ⟨hs4_pc, hs4_tr, hs4_reg, hs4_mem⟩
    have hs4_x20 : (sOf ans).getReg .x20 = BitVec.ofNat 64 cap := by
      rw [hs4_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs3_reg .x20 (by decide) (by decide), hx20]
    rcases execute_om1FsEnd cap hcap (sOf ans) hs4_pc hs4_x20 with
      ⟨s5, hs5_pc, hs5_mem, hs5_x20, hs5_reg, hs5_ex⟩
    have h4_unf : ∀ r ∈ support (execute (submission.image .opening) 30 s3 false), r.exit = .unfinished := by
      intro r hr; rw [hsOf_ex] at hr
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨_, _, rfl⟩; rfl
    refine ⟨s5, hs5_pc, hs5_x20, ?_, ?_, ?_, ?_⟩
    · rw [htr', readDigest_congr s5 (sOf ans) _ (fun _ _ => by simp only [MachineState.getMem, hs5_mem])]
      exact hs4_tr
    · intro r h5 h6 h10 h11 h12 h13 h20 h22
      rw [hs5_reg r h6 h20, hs4_reg r h5 h6 h10 h11 h12 h13, hs3_reg r h6 h22]
    · intro w hwC hwTR
      rw [show s5.getMem w = (sOf ans).getMem w by simp only [MachineState.getMem, hs5_mem],
          hs4_mem w hwC hwTR]
      simp only [MachineState.getMem, hs3_mem]
    · rw [hst, hcy, hca, show (39 : Nat) = 3 + (1 + (2 + (30 + 3))) from rfl,
          execute_compose_pure h1, execute_compose_pure h2, execute_compose_pure h3,
          execute_compose_bind h4_unf, hsOf_ex]
      simp only [bind_assoc, pure_bind]
      rw [simulateQ_bind, simulateQ_spec_query,
          hcomp (readDigest s3 (scratchY0 + 32 * cap + 0) ++ readDigest s3 (scratchState + offTR)),
          pure_bind, hans_eq, hs5_ex]
      simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero, simulateQ_pure]
      have hcy_eq : 3 + (1 + (2 + (29 + COMPRESSION_CYCLES + 3))) = 38 + COMPRESSION_CYCLES := by omega
      rw [hcy_eq]

private theorem execute_om1FsLoop {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (p : Fin 16 → Bool) (mask : Nat) (hmaskLt : mask < 2 ^ 16)
    (hmaskBit : ∀ v : Fin 16, (mask / 2 ^ v.val) &&& 1 = if p v then 1 else 0)
    (y : Fin 16 → GF256) :
    ∀ (rem : Nat) (_hrem : rem < 16) (tr : Digest) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 158) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x20 = BitVec.ofNat 64 (15 - rem) →
      s.getReg .x21 = BitVec.ofNat 64 scratchCompress →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 mask →
      readDigest s (scratchState + offTR) = tr →
      (∀ cap (hc : cap < 16), 15 - rem ≤ cap → readDigest s (scratchY0 + 32 * cap) = (y ⟨cap, hc⟩).bits) →
      let tail := ((List.finRange 16).drop (15 - rem)).filter p
      let tRem := tail.length
      let steps := 7 * (rem + 1) + 32 * tRem
      let cyc := 7 * (rem + 1) + (31 + COMPRESSION_CYCLES) * tRem
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 197) ∧
        readDigest s' (scratchState + offTR) =
          (tail.map fun v => (y v).bits).foldl (fun st d => combine compress st d) tr ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
          r ≠ .x20 → r ≠ .x22 → s'.getReg r = s.getReg r) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .opening) steps s false) =
          pure ⟨.unfinished, s', cyc, tRem⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ tr s hpc hx3 hx20 hx21 hmaskM htrM hyM
    have hdrop : (List.finRange 16).drop 15 = [(15 : Fin 16)] := by decide
    rcases execute_om1FsIter impl compress hcomp p mask hmaskLt hmaskBit y 15 (by omega) tr s
      hpc hx3 hx20 hx21 hmaskM htrM (hyM 15 (by omega) (by omega)) with
      ⟨s', hs'_pc, _, hs'_tr, hs'_reg, hs'_mem, hs'_ex⟩
    simp only [show 15 + 1 = 16 from rfl, ↓reduceIte] at hs'_pc
    have hf15 : (⟨15, by omega⟩ : Fin 16) = (15 : Fin 16) := rfl
    refine ⟨s', hs'_pc, ?_, hs'_reg, hs'_mem, ?_⟩
    · simp only [Nat.sub_zero, hdrop, List.filter_cons, List.filter_nil]
      cases hp : p (15 : Fin 16) <;> simpa [hf15, hp] using hs'_tr
    · have hst : 7 * (0 + 1) + 32 * (((List.finRange 16).drop 15).filter p).length =
          if p ⟨15, by omega⟩ then 39 else 7 := by
        rw [hdrop, hf15]; cases hp : p (15 : Fin 16) <;> simp [hp]
      have hcy : 7 * (0 + 1) + (31 + COMPRESSION_CYCLES) * (((List.finRange 16).drop 15).filter p).length =
          if p ⟨15, by omega⟩ then 38 + COMPRESSION_CYCLES else 7 := by
        rw [hdrop, hf15]; cases hp : p (15 : Fin 16) <;> simp [hp]; omega
      have hca : (((List.finRange 16).drop 15).filter p).length =
          if p ⟨15, by omega⟩ then 1 else 0 := by
        rw [hdrop, hf15]; cases hp : p (15 : Fin 16) <;> simp [hp]
      rw [Nat.sub_zero, hst, hcy, hca]; exact hs'_ex
  | succ rem' ih =>
    intro hrem tr s hpc hx3 hx20 hx21 hmaskM htrM hyM
    have hcap : 15 - (rem' + 1) < 16 := by omega
    have hdrop : (List.finRange 16).drop (15 - (rem' + 1)) =
        ⟨15 - (rem' + 1), hcap⟩ :: (List.finRange 16).drop (15 - rem') := by
      have hle : 15 - (rem' + 1) < (List.finRange 16).length := by simp; omega
      rw [List.drop_eq_getElem_cons hle]
      simp only [List.getElem_finRange, Fin.cast_mk]
      congr 1; congr 1; omega
    rcases execute_om1FsIter impl compress hcomp p mask hmaskLt hmaskBit y (15 - (rem' + 1)) hcap tr s
      hpc hx3 hx20 hx21 hmaskM htrM (hyM (15 - (rem' + 1)) hcap (by omega)) with
      ⟨s1, hs1_pc, hs1_x20, hs1_tr, hs1_reg, hs1_mem, hs1_ex⟩
    have hnot16 : 15 - (rem' + 1) + 1 ≠ 16 := by omega
    simp only [hnot16, ↓reduceIte] at hs1_pc
    have hs1_mask : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 mask := by
      rw [hs1_mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedMask; omega)]; unfold scratchCompress scratchState offSavedMask; omega))
          (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedMask; omega)]; unfold scratchState offTR offSavedMask; omega)), hmaskM]
    have hs1_y : ∀ cap (hc : cap < 16), 15 - rem' ≤ cap → readDigest s1 (scratchY0 + 32 * cap) = (y ⟨cap, hc⟩).bits := by
      intro cap hc hge
      rw [readDigest_congr s1 s _ (fun j hj =>
        hs1_mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; unfold scratchCompress scratchY0; omega))
          (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; unfold scratchState offTR scratchY0; omega)))]
      exact hyM cap hc (by omega)
    let tr1 := if p ⟨15 - (rem' + 1), hcap⟩ then combine compress tr (y ⟨15 - (rem' + 1), hcap⟩).bits else tr
    rcases ih (by omega) tr1 s1 hs1_pc
      (by rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
      (by rw [hs1_x20]; congr 1; omega)
      (by rw [hs1_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx21])
      hs1_mask hs1_tr hs1_y with
      ⟨sf, hsf_pc, hsf_tr, hsf_reg, hsf_mem, hsf_ex⟩
    refine ⟨sf, hsf_pc, ?_, ?_, ?_, ?_⟩
    · rw [hdrop, List.filter_cons]
      cases hp : p ⟨15 - (rem' + 1), hcap⟩
      · simpa only [hp, Bool.false_eq_true, ↓reduceIte, tr1] using hsf_tr
      · simpa only [hp, ↓reduceIte, tr1, List.map_cons, List.foldl_cons] using hsf_tr
    · intro r h5 h6 h10 h11 h12 h13 h20 h22
      rw [hsf_reg r h5 h6 h10 h11 h12 h13 h20 h22, hs1_reg r h5 h6 h10 h11 h12 h13 h20 h22]
    · intro w hwC hwTR; rw [hsf_mem w hwC hwTR, hs1_mem w hwC hwTR]
    · have hlen : (((List.finRange 16).drop (15 - (rem' + 1))).filter p).length =
          (if p ⟨15 - (rem' + 1), hcap⟩ then 1 else 0) +
          (((List.finRange 16).drop (15 - rem')).filter p).length := by
        rw [hdrop, List.filter_cons]; cases p ⟨15 - (rem' + 1), hcap⟩ <;> simp <;> omega
      have hsteps_split : 7 * (rem' + 1 + 1) + 32 * (((List.finRange 16).drop (15 - (rem' + 1))).filter p).length =
          (if p ⟨15 - (rem' + 1), hcap⟩ then 39 else 7) +
          (7 * (rem' + 1) + 32 * (((List.finRange 16).drop (15 - rem')).filter p).length) := by
        rw [hlen]; cases p ⟨15 - (rem' + 1), hcap⟩ <;> simp <;> omega
      rw [hsteps_split, execute_add, simulateQ_bind, hs1_ex, pure_bind]
      simp only [resume, ↓reduceIte]
      rw [simulateQ_bind, hsf_ex, pure_bind, simulateQ_pure]
      simp only [Execution.charge]
      congr 1; congr 1
      · rw [hlen]; cases p ⟨15 - (rem' + 1), hcap⟩ <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.mul_add, Nat.mul_one] <;> omega
      · rw [hlen]

private theorem execute_om1FsInit {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (positions : Positions) (rt : Digest) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 116))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hmaskM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 (touchedMask positions))
    (hrtM : readDigest s (scratchState + offRT) = rt) :
    let st0 := combine compress (fsInitTag (touchedMask positions)) rt
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 158) ∧
      s'.getReg .x20 = BitVec.ofNat 64 0 ∧
      readDigest s' (scratchState + offTR) = st0 ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x20 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) 42 s false) =
        pure ⟨.unfinished, s', 41 + COMPRESSION_CYCLES, 1⟩ := by
  intro st0
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- [116..128] (13 insns): loadImm64 x6 0x43414E4F50590000
  have hslConst : HasSlice (submission.image .opening) 116 om1FsLoadConstInstrs :=
    slice_of_chunk hasSlice_chunkFs 0 (by decide) (by decide)
  have h1a := execute_linear_block (submission.image .opening) 116 om1FsLoadConstInstrs s false
    hslConst hpc
    (by intro i hi; simp only [om1FsLoadConstInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1FsLoadConstInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s1a, hs1a_def⟩ : ∃ s1a, s1a = om1FsLoadConstInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show om1FsLoadConstInstrs.length = 13 from rfl, ← hs1a_def] at h1a
  have hs1a_pc : s1a.pc = BitVec.ofNat 64 (0x1000 + 4 * 129) := by
    simp only [hs1a_def, om1FsLoadConstInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1a_mem : s1a.mem = s.mem := by
    simp only [hs1a_def, om1FsLoadConstInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1a_reg : ∀ r : Reg, r ≠ .x6 → s1a.getReg r = s.getReg r := by
    intro r h6
    simp only [hs1a_def, om1FsLoadConstInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, not_false_eq_true]
  have hs1a_x6 : s1a.getReg .x6 = BitVec.ofNat 64 0x43414E4F50590000 := by
    simp only [hs1a_def, om1FsLoadConstInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), signExtend12_ofNat_lt 0x086 (by omega),
      signExtend12_ofNat_lt 0x414 (by omega), signExtend12_ofNat_lt 0x727 (by omega),
      signExtend12_ofNat_lt 0x541 (by omega), signExtend12_ofNat_lt 0x320 (by omega), BitVec.zero_add]
    exact fsTagConst_eval
  -- [129..134] (6 insns): add mask & store fsInitTag mask to scratchCompress + 0
  have hs1a_x3 : s1a.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs1a_reg .x3 (by decide), hx3]
  have hs1a_x21 : s1a.getReg .x21 = BitVec.ofNat 64 scratchCompress := by rw [hs1a_reg .x21 (by decide), hx21]
  have hslTag : HasSlice (submission.image .opening) 129 om1FsStoreTagInstrs :=
    slice_of_chunk hasSlice_chunkFs 13 (by decide) (by decide)
  have h1b := execute_linear_block (submission.image .opening) 129 om1FsStoreTagInstrs s1a false
    hslTag hs1a_pc
    (by intro i hi; simp only [om1FsStoreTagInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1FsStoreTagInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, om1FsStoreTagInstrs,
            memoryArgumentsValid, memAccess, hs1a_x3, signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x308 (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, om1FsStoreTagInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne',
            ne_eq, reduceCtorEq, not_false_eq_true, hs1a_x21, signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchCompress 0 (by unfold scratchCompress; omega)
            (by unfold scratchCompress; omega) (by unfold scratchCompress; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, om1FsStoreTagInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setMem',
            ne_eq, reduceCtorEq, not_false_eq_true, hs1a_x21, signExtend12_ofNat_lt 8 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchCompress 8 (by unfold scratchCompress; omega)
            (by unfold scratchCompress; omega) (by unfold scratchCompress; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, om1FsStoreTagInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setMem',
            ne_eq, reduceCtorEq, not_false_eq_true, hs1a_x21, signExtend12_ofNat_lt 16 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchCompress 16 (by unfold scratchCompress; omega)
            (by unfold scratchCompress; omega) (by unfold scratchCompress; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, om1FsStoreTagInstrs,
            memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setMem',
            ne_eq, reduceCtorEq, not_false_eq_true, hs1a_x21, signExtend12_ofNat_lt 24 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchCompress 24 (by unfold scratchCompress; omega)
            (by unfold scratchCompress; omega) (by unfold scratchCompress; omega))
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = om1FsStoreTagInstrs.foldl execInstrBr s1a := ⟨_, rfl⟩
  rw [show om1FsStoreTagInstrs.length = 6 from rfl, ← hs1_def] at h1b
  have h1 : execute (submission.image .opening) 19 s false = pure ⟨.unfinished, s1, 19, 0⟩ := by
    rw [show (19 : Nat) = 13 + 6 from rfl, execute_compose_pure h1a, h1b]
    simp only [pure_bind, Execution.charge, Nat.add_zero]
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 135) := by
    simp only [hs1_def, om1FsStoreTagInstrs, List.foldl, execInstrBr, setPC_pc', hs1a_pc, pc_add_four]
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s1.getReg r = s.getReg r := by
    intro r h6 h7
    simp only [hs1_def, om1FsStoreTagInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', getReg_setMem', ne_eq, h6, h7, not_false_eq_true]
    exact hs1a_reg r h6
  have hs1_mem : ∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 32 ≤ w.toNat) → s1.getMem w = s.getMem w := by
    intro w hw
    have hne : ∀ off ∈ ({0, 8, 16, 24} : Finset Nat), w ≠ BitVec.ofNat 64 (scratchCompress + off) := by
      intro off hoff heq; have htn := congrArg BitVec.toNat heq
      have hoff_le : off ≤ 24 := by fin_cases hoff <;> omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchCompress; omega)] at htn; omega
    simp only [hs1_def, om1FsStoreTagInstrs, List.foldl, execInstrBr, getMem_setPC', getMem_setReg',
      getReg_setPC', getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true,
      hs1a_x21, signExtend12_ofNat_lt 0 (by omega), signExtend12_ofNat_lt 8 (by omega),
      signExtend12_ofNat_lt 16 (by omega), signExtend12_ofNat_lt 24 (by omega), add_ofNat_eq,
      getMem_setMem_ne' _ _ (hne 24 (by decide)), getMem_setMem_ne' _ _ (hne 16 (by decide)),
      getMem_setMem_ne' _ _ (hne 8 (by decide)), getMem_setMem_ne' _ _ (hne 0 (by decide))]
    simp only [MachineState.getMem, hs1a_mem]
  have hs1_tag : readDigest s1 scratchCompress = fsInitTag (touchedMask positions) := by
    have hmaskLt := touchedMask_lt positions
    have hs1a_mask : s1a.getMem (BitVec.ofNat 64 (scratchState + 0x308)) = BitVec.ofNat 64 (touchedMask positions) := by
      simp only [MachineState.getMem, hs1a_mem]; exact hmaskM
    have hne0_8 : BitVec.ofNat 64 scratchCompress ≠ BitVec.ofNat 64 (scratchCompress + 8) := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold scratchCompress at this; omega
    have hne0_16 : BitVec.ofNat 64 scratchCompress ≠ BitVec.ofNat 64 (scratchCompress + 16) := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold scratchCompress at this; omega
    have hne0_24 : BitVec.ofNat 64 scratchCompress ≠ BitVec.ofNat 64 (scratchCompress + 24) := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold scratchCompress at this; omega
    have hne8_16 : BitVec.ofNat 64 (scratchCompress + 8) ≠ BitVec.ofNat 64 (scratchCompress + 16) := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold scratchCompress at this; omega
    have hne8_24 : BitVec.ofNat 64 (scratchCompress + 8) ≠ BitVec.ofNat 64 (scratchCompress + 24) := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold scratchCompress at this; omega
    have hne16_24 : BitVec.ofNat 64 (scratchCompress + 16) ≠ BitVec.ofNat 64 (scratchCompress + 24) := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; unfold scratchCompress at this; omega
    have hval : s1.getMem (BitVec.ofNat 64 scratchCompress) =
        BitVec.ofNat 64 (0x43414E4F50590000 + touchedMask positions) := by
      simp only [hs1_def, om1FsStoreTagInstrs, List.foldl, execInstrBr, getMem_setPC',
        getReg_setPC', getReg_setReg_eq', getReg_setReg_ne', getReg_setMem',
        ne_eq, reduceCtorEq, not_false_eq_true, hs1a_x3, hs1a_x6, hs1a_x21,
        signExtend12_ofNat_lt 0 (by omega), signExtend12_ofNat_lt 8 (by omega),
        signExtend12_ofNat_lt 16 (by omega), signExtend12_ofNat_lt 24 (by omega),
        signExtend12_ofNat_lt 0x308 (by omega), add_ofNat_eq, hs1a_mask,
        getMem_setMem_ne' _ _ hne0_24, getMem_setMem_ne' _ _ hne0_16, getMem_setMem_ne' _ _ hne0_8,
        show BitVec.ofNat 64 (scratchCompress + 0) = BitVec.ofNat 64 scratchCompress from rfl,
        getMem_setMem_eq']
    have h0_8 : s1.getMem (BitVec.ofNat 64 (scratchCompress + 8)) = 0 := by
      simp only [hs1_def, om1FsStoreTagInstrs, List.foldl, execInstrBr, getMem_setPC',
        getReg_setPC', getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq,
        not_false_eq_true, hs1a_x21, signExtend12_ofNat_lt 8 (by omega), signExtend12_ofNat_lt 16 (by omega),
        signExtend12_ofNat_lt 24 (by omega), add_ofNat_eq,
        getMem_setMem_ne' _ _ hne8_24, getMem_setMem_ne' _ _ hne8_16, getMem_setMem_eq']; rfl
    have h0_16 : s1.getMem (BitVec.ofNat 64 (scratchCompress + 16)) = 0 := by
      simp only [hs1_def, om1FsStoreTagInstrs, List.foldl, execInstrBr, getMem_setPC',
        getReg_setPC', getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq,
        not_false_eq_true, hs1a_x21, signExtend12_ofNat_lt 16 (by omega), signExtend12_ofNat_lt 24 (by omega),
        add_ofNat_eq, getMem_setMem_ne' _ _ hne16_24, getMem_setMem_eq']; rfl
    have h0_24 : s1.getMem (BitVec.ofNat 64 (scratchCompress + 24)) = 0 := by
      simp only [hs1_def, om1FsStoreTagInstrs, List.foldl, execInstrBr, getMem_setPC',
        getReg_setPC', getReg_setReg_ne', getReg_setMem', getReg_x0', ne_eq, reduceCtorEq,
        not_false_eq_true, hs1a_x21, signExtend12_ofNat_lt 24 (by omega), add_ofNat_eq, getMem_setMem_eq']; rfl
    unfold readDigest fsInitTag
    rw [hval, h0_8, h0_16, h0_24]
    exact wordsToDigest_low64 (0x43414E4F50590000 + touchedMask positions) (by omega)
  -- [135..142] (8 insns): copyDigest x3 x21 0 32
  have hslCpRt : HasSlice (submission.image .opening) 135 (copyDigestInstrs .x3 .x21 0 32) :=
    slice_of_chunk hasSlice_chunkFs 19 (by decide) (by decide)
  rcases execute_copyDigest_post (submission.image .opening) 135 .x3 .x21 0 32 scratchState scratchCompress s1
    hslCpRt hs1_pc (by rw [hs1_reg .x3 (by decide) (by decide), hx3]) (by rw [hs1_reg .x21 (by decide) (by decide), hx21])
    (by decide) (by decide) (by omega) (by omega) (by unfold scratchState; omega) (by unfold scratchCompress; omega)
    (by omega) (by omega) (by unfold scratchState; omega) (by unfold scratchCompress; omega)
    (Or.inr (Or.inl (by unfold scratchState scratchCompress; omega))) with
    ⟨s2, hs2_pc, hs2_d1, hs2_reg, hs2_mem, hs2_ex⟩
  have hs2_d0 : readDigest s2 scratchCompress = fsInitTag (touchedMask positions) := by
    rw [readDigest_congr s2 s1 _ (fun j hj =>
      hs2_mem _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchCompress; omega)]; omega)))]
    exact hs1_tag
  have hs2_rt : readDigest s2 (scratchCompress + 32) = rt := by
    rw [hs2_d1, Nat.add_zero, readDigest_congr s1 s _ (fun j hj =>
      hs1_mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega)))]
    exact hrtM
  -- [143..148] (6 insns): compressScratch
  have hslComp : HasSlice (submission.image .opening) 143 compressScratchInstrs :=
    slice_of_chunk hasSlice_chunkFs 27 (by decide) (by decide)
  have h3 := execute_compressScratch (submission.image .opening) 143 scratchCompress s2 false
    hslComp hs2_pc (by rw [hs2_reg .x21 (by decide), hs1_reg .x21 (by decide) (by decide), hx21])
    (by unfold scratchCompress; omega) (by unfold scratchCompress; omega)
  rw [hs2_d0, hs2_rt] at h3
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = compressScratchNext s2 143 scratchCompress st0 := ⟨_, rfl⟩
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 149) := by rw [hs3_def]; rfl
  have hs3_reg : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      s3.getReg r = s.getReg r := by
    intro r h5 h6 h7 h10 h11 h12 h13
    rw [hs3_def]; dsimp [compressScratchNext]
    rw [getReg_setPC', getReg_setReg_ne' _ _ h13, getReg_setReg_ne' _ _ h12,
        getReg_setReg_ne' _ _ h11, getReg_setReg_ne' _ _ h10, getReg_setReg_ne' _ _ h5,
        setDigestWords_getReg, hs2_reg r h6, hs1_reg r h6 h7]
  have hs3_mem : ∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) → s3.getMem w = s.getMem w := by
    intro w hw
    rw [hs3_def]; dsimp [compressScratchNext]
    rw [getMem_setReg', getMem_setReg', getMem_setReg', getMem_setReg', getMem_setReg',
        setDigestWords_getMem_out' s2 scratchCompress st0 w (by omega) (by unfold scratchCompress; omega),
        hs2_mem w (by omega), hs1_mem w (by omega)]
  have hs3_st0 : readDigest s3 scratchCompress = st0 := by
    rw [readDigest_congr s3 (setDigestWords s2 scratchCompress st0) scratchCompress (fun j _ => by
          rw [hs3_def]; dsimp [compressScratchNext]
          rw [getMem_setReg', getMem_setReg', getMem_setReg', getMem_setReg', getMem_setReg']),
        readDigest_setDigestWords_eq s2 scratchCompress st0 (by unfold scratchCompress; omega)]
  -- [149..156] (8 insns): copyDigest x21 x3 0 0xc0
  have hslCpTr : HasSlice (submission.image .opening) 149 (copyDigestInstrs .x21 .x3 0 offTR) :=
    slice_of_chunk hasSlice_chunkFs 33 (by decide) (by decide)
  rcases execute_copyDigest_post (submission.image .opening) 149 .x21 .x3 0 offTR scratchCompress scratchState s3
    hslCpTr hs3_pc
    (by rw [hs3_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx21])
    (by rw [hs3_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
    (by decide) (by decide) (by omega) (by unfold offTR; omega) (by unfold scratchCompress; omega)
    (by unfold scratchState offTR; omega) (by omega) (by unfold offTR; omega)
    (by unfold scratchCompress; omega) (by unfold scratchState offTR; omega)
    (Or.inl (by unfold scratchCompress scratchState offTR; omega)) with
    ⟨s4, hs4_pc, hs4_tr, hs4_reg, hs4_mem, hs4_ex⟩
  -- [157] (1 insn): ADDI x20 x0 0
  have haddi_f : fetch (submission.image .opening) s4 = some (.base (.ADDI .x20 .x0 0x000#12)) :=
    fetch_of_chunk hasSlice_chunkFs 41 _ s4 (by decide) (by decide) hs4_pc
  have h5 := execute_step_base (submission.image .opening) s4 false (.ADDI .x20 .x0 0x000#12) haddi_f rfl rfl
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = execInstrBr s4 (.ADDI .x20 .x0 0x000#12) := ⟨_, rfl⟩
  rw [← hs5_def] at h5
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 158) := by
    rw [hs5_def]; simp only [execInstrBr, setPC_pc', hs4_pc, pc_add_four]
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_def]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have hs5_reg : ∀ r : Reg, r ≠ .x20 → s5.getReg r = s4.getReg r := by
    intro r h20; rw [hs5_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h20]
  have hs5_x20 : s5.getReg .x20 = BitVec.ofNat 64 0 := by
    rw [hs5_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true, signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]
  have hs5_tr : readDigest s5 (scratchState + offTR) = st0 := by
    rw [readDigest_congr s5 s4 _ (fun _ _ => by simp only [MachineState.getMem, hs5_mem]),
        hs4_tr, Nat.add_zero, hs3_st0]
  have h3_unf : ∀ r ∈ support (execute (submission.image .opening) 6 s2 false), r.exit = .unfinished := by
    intro r hr; rw [h3] at hr
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨_, _, rfl⟩; rfl
  refine ⟨s5, hs5_pc, hs5_x20, hs5_tr, ?_, ?_, ?_⟩
  · intro r h5' h6 h7 h10 h11 h12 h13 h20
    rw [hs5_reg r h20, hs4_reg r h6, hs3_reg r h5' h6 h7 h10 h11 h12 h13]
  · intro w hwC hwTR
    simp only [MachineState.getMem, hs5_mem]
    change s4.getMem w = s.getMem w
    rw [hs4_mem w hwTR, hs3_mem w hwC]
  · rw [show (42 : Nat) = 19 + (8 + (6 + (8 + 1))) from rfl,
        execute_compose_pure h1, execute_compose_pure hs2_ex, execute_compose_bind h3_unf, h3]
    simp only [bind_assoc, pure_bind]
    rw [simulateQ_bind, simulateQ_spec_query,
        hcomp (rt ++ fsInitTag (touchedMask positions)), pure_bind]
    have hst0_eq : compress (rt ++ fsInitTag (touchedMask positions)) = st0 := rfl
    rw [hst0_eq, ← hs3_def, execute_compose_pure hs4_ex, h5]
    simp only [pure_bind, simulateQ_pure, Execution.charge, instructionCycles, Nat.add_zero, Nat.zero_add]
    have hcy : 19 + (8 + (5 + COMPRESSION_CYCLES + (8 + 1))) = 41 + COMPRESSION_CYCLES := by omega
    rw [hcy]

theorem execute_om1_phase4 {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (positions : Positions) (rt : Digest) (y : Fin 16 → GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 116))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hmaskM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) = BitVec.ofNat 64 (touchedMask positions))
    (hrtM : readDigest s (scratchState + offRT) = rt)
    (hyM : ∀ cap (hc : cap < 16), readDigest s (scratchY0 + 32 * cap) = (y ⟨cap, hc⟩).bits) :
    let t := (touchedCaps positions).length
    let capRoots := (touchedCaps positions).map (fun c => (y c).bits)
    let gamma := fsAbsorbCaps compress rt (touchedMask positions) capRoots
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 205) ∧
      readDigest s' (scratchState + offTR) = gamma ∧
      readDigest s' (scratchState + offGamma) = gamma ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x20 → r ≠ .x22 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offGamma ∨ scratchState + offGamma + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) (om1FsSteps t) s false) =
        pure ⟨.unfinished, s', om1FsCycles t, 1 + t⟩ := by
  intro t capRoots gamma
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  let st0 : Digest := combine compress (fsInitTag (touchedMask positions)) rt
  rcases execute_om1FsInit impl compress hcomp positions rt s hpc hx3 hx21 hmaskM hrtM with
    ⟨s5, hs5_pc, hs5_x20, hs5_tr, hs5_reg, hs5_mem, hs5_ex⟩
  -- [158..196]: 16-iter loop
  rcases execute_om1FsLoop impl compress hcomp (touchedPred positions) (touchedMask positions)
    (touchedMask_lt positions) (testBit_touchedMask_pred positions) y 15 (by omega) st0 s5
    hs5_pc
    (by rw [hs5_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
    hs5_x20
    (by rw [hs5_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx21])
    (by rw [hs5_mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedMask; omega)]; unfold scratchCompress scratchState offSavedMask; omega))
            (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedMask; omega)]; unfold scratchState offTR offSavedMask; omega)), hmaskM])
    hs5_tr
    (fun cap hc _ => by
      rw [readDigest_congr s5 s _ (fun j hj =>
        hs5_mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; unfold scratchCompress scratchY0; omega))
          (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; unfold scratchState offTR scratchY0; omega)))]
      exact hyM cap hc) with
    ⟨s6, hs6_pc, hs6_tr, hs6_reg, hs6_mem, hs6_ex⟩
  have htail_eq : ((List.finRange 16).drop (15 - 15)).filter (touchedPred positions) = touchedCaps positions := by
    rw [show 15 - 15 = 0 from rfl, List.drop_zero]; exact capsOf_touchedPred positions
  have hs6_tr' : readDigest s6 (scratchState + offTR) = gamma := by
    rw [hs6_tr, htail_eq]
    dsimp only [gamma, capRoots, fsAbsorbCaps, st0]
  -- [197..204] (8 insns): copyDigest x3 x3 0xc0 0x20
  have hslCpGam : HasSlice (submission.image .opening) 197 (copyDigestInstrs .x3 .x3 offTR offGamma) :=
    slice_of_chunk hasSlice_chunkFs 81 (by decide) (by decide)
  rcases execute_copyDigest_post (submission.image .opening) 197 .x3 .x3 offTR offGamma scratchState scratchState s6
    hslCpGam hs6_pc
    (by rw [hs6_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs5_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
    (by rw [hs6_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs5_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
    (by decide) (by decide) (by unfold offTR; omega) (by unfold offGamma; omega)
    (by unfold scratchState offTR; omega) (by unfold scratchState offGamma; omega)
    (by unfold offTR; omega) (by unfold offGamma; omega)
    (by unfold scratchState offTR; omega) (by unfold scratchState offGamma; omega)
    (Or.inr (Or.inl (by unfold scratchState offTR offGamma; omega))) with
    ⟨s7, hs7_pc, hs7_gam, hs7_reg, hs7_mem, hs7_ex⟩
  refine ⟨s7, hs7_pc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readDigest_congr s7 s6 _ (fun j hj =>
      hs7_mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)]; unfold scratchState offTR offGamma; omega))),
      hs6_tr']
  · rw [hs7_gam, hs6_tr']
  · intro r h5 h6 h7 h10 h11 h12 h13 h20 h22
    rw [hs7_reg r h6, hs6_reg r h5 h6 h10 h11 h12 h13 h20 h22,
        hs5_reg r h5 h6 h7 h10 h11 h12 h13 h20]
  · intro w hwC hwTR hwGam
    rw [hs7_mem w hwGam, hs6_mem w hwC hwTR, hs5_mem w hwC hwTR]
  · have hs7_sim : simulateQ impl (execute (submission.image .opening) 8 s6 false) =
        pure ⟨.unfinished, s7, 8, 0⟩ := by rw [hs7_ex, simulateQ_pure]
    have h67 := sim_execute_compose_eq impl (submission.image .opening) _ 8 s5 s6 s7 .unfinished _ _ 8 0 hs6_ex hs7_sim
    have h567 := sim_execute_compose_eq impl (submission.image .opening) 42 _ s s5 s7 .unfinished
      (41 + COMPRESSION_CYCLES) 1 _ _ hs5_ex h67
    have hst_all : om1FsSteps t =
        42 + ((7 * (15 + 1) + 32 * (((List.finRange 16).drop (15 - 15)).filter (touchedPred positions)).length) + 8) := by
      rw [htail_eq]; unfold om1FsSteps; dsimp only [t]; omega
    have hcy_all :
        41 + COMPRESSION_CYCLES +
          (7 * (15 + 1) + (31 + COMPRESSION_CYCLES) *
            (((List.finRange 16).drop (15 - 15)).filter (touchedPred positions)).length + 8) =
        om1FsCycles t := by
      rw [htail_eq]; unfold om1FsCycles; dsimp only [t]; omega
    have hca_all :
        1 + ((((List.finRange 16).drop (15 - 15)).filter (touchedPred positions)).length + 0) = 1 + t := by
      rw [htail_eq]; omega
    rw [hst_all, h567, hcy_all, hca_all]

end CommitGolfCandidate.OpeningSetupFS
