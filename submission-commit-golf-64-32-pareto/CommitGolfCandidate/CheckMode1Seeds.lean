import CommitGolfCandidate.CheckChunks

/-!
# Mode 1 Check — Query Seed Derivation (`idx 489 → 527`)

Derives the 7 BaseFold query seeds `seed_m = combine compress trFinal (querySeedTag m)`
for `m ∈ {0..6}`, stores them at `scratchState + offSeeds + 32 * m`, and initializes
`scratchState + offSavedSeedM := 0` (instruction `526`), advancing `pc` from `489` to `527`.

Total: `260` steps (`7 * 37 + 1`), `253 + 7 * COMPRESSION_CYCLES` cycles, `7` oracle calls.
-/

set_option maxRecDepth 2048

namespace CommitGolfCandidate.CheckMode1Seeds

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.Rv64Helpers CommitGolfCandidate.CheckSlices CommitGolfCandidate.CheckChunks

/-- Step count for `check` query-seed derivation (`489 → 527`): `7 * 37 + 1 = 260`. -/
def checkM1SeedsSteps : Nat := 260

/-- Cycle count for `check` query-seed derivation (`489 → 527`): `253 + 7 * COMPRESSION_CYCLES`. -/
def checkM1SeedsCycles : Nat := 253 + 7 * COMPRESSION_CYCLES

/-- Registers preserved across `check` query-seed derivation (`489 → 527`). -/
def CheckM1SeedsPresReg (r : Reg) : Prop :=
  r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x20

private theorem word_ne_of_nat_ne (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    (BitVec.ofNat 64 a : Word) ≠ BitVec.ofNat 64 b := fun h => by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
  exact hne ht

private theorem exec_comp_pure (prog : Image) (n1 n2 N c1 c2 C : Nat) (s s1 s2 : MachineState) (ex : Exit)
    (h1 : execute prog n1 s false = pure ⟨.unfinished, s1, c1, 0⟩)
    (h2 : execute prog n2 s1 false = pure ⟨ex, s2, c2, 0⟩)
    (hN : N = n1 + n2) (hC : C = c1 + c2) :
    execute prog N s false = pure ⟨ex, s2, C, 0⟩ := by
  subst hN; subst hC
  rw [execute_compose_pure h1, h2]; simp only [pure_bind, Execution.charge, Nat.add_zero]

private theorem exec_comp3_pure (prog : Image) (n1 n2 n3 N c1 c2 c3 C : Nat)
    (s s1 s2 s3 : MachineState) (ex : Exit)
    (h1 : execute prog n1 s false = pure ⟨.unfinished, s1, c1, 0⟩)
    (h2 : execute prog n2 s1 false = pure ⟨.unfinished, s2, c2, 0⟩)
    (h3 : execute prog n3 s2 false = pure ⟨ex, s3, c3, 0⟩)
    (hN : N = n1 + n2 + n3) (hC : C = c1 + c2 + c3) :
    execute prog N s false = pure ⟨ex, s3, C, 0⟩ := by
  have h12 := exec_comp_pure prog n1 n2 (n1 + n2) c1 c2 (c1 + c2) s s1 s2 .unfinished h1 h2 rfl rfl
  exact exec_comp_pure prog (n1 + n2) n3 N (c1 + c2) c3 C s s2 s3 ex h12 h3 hN hC

private theorem sim_comp_ps {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (prog : Image) (n1 n2 N c1 c2 C q2 : Nat)
    (s s1 s2 : MachineState) (ex : Exit)
    (h1 : execute prog n1 s false = pure ⟨.unfinished, s1, c1, 0⟩)
    (h2 : simulateQ impl (execute prog n2 s1 false) = pure ⟨ex, s2, c2, q2⟩)
    (hN : N = n1 + n2) (hC : C = c1 + c2) :
    simulateQ impl (execute prog N s false) = pure ⟨ex, s2, C, q2⟩ := by
  subst hN; subst hC
  rw [execute_compose_pure h1, simulateQ_bind, h2, pure_bind, simulateQ_pure]
  simp only [Execution.charge, Nat.zero_add]

private theorem sim_comp_sp {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (prog : Image) (n1 n2 N c1 c2 C q1 : Nat)
    (s s1 s2 : MachineState) (ex : Exit)
    (h1 : simulateQ impl (execute prog n1 s false) = pure ⟨.unfinished, s1, c1, q1⟩)
    (h2 : execute prog n2 s1 false = pure ⟨ex, s2, c2, 0⟩)
    (hN : N = n1 + n2) (hC : C = c1 + c2) :
    simulateQ impl (execute prog N s false) = pure ⟨ex, s2, C, q1⟩ := by
  subst hN; subst hC
  rw [execute_add, simulateQ_bind, h1, pure_bind]
  simp only [resume, ↓reduceIte]
  rw [simulateQ_bind, h2, simulateQ_pure, pure_bind, simulateQ_pure]
  simp only [Execution.charge, Nat.add_zero]

private theorem sim_comp_ss {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (prog : Image) (n1 n2 N c1 c2 C q1 q2 Q : Nat)
    (s s1 s2 : MachineState) (ex : Exit)
    (h1 : simulateQ impl (execute prog n1 s false) = pure ⟨.unfinished, s1, c1, q1⟩)
    (h2 : simulateQ impl (execute prog n2 s1 false) = pure ⟨ex, s2, c2, q2⟩)
    (hN : N = n1 + n2) (hC : C = c1 + c2) (hQ : Q = q1 + q2) :
    simulateQ impl (execute prog N s false) = pure ⟨ex, s2, C, Q⟩ := by
  subst hN; subst hC; subst hQ
  rw [execute_add, simulateQ_bind, h1, pure_bind]
  simp only [resume, ↓reduceIte]
  rw [simulateQ_bind, h2, pure_bind, simulateQ_pure]
  simp only [Execution.charge]

private def liTagA : List Instr :=
  [.ADDI .x6 .x0 0x000#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x0a2#12,
   .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x554#12]

private def liTagB : List Instr :=
  [.SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x2a9#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x164#12]

private def liTagC : List Instr :=
  [.SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x000#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x000#12]

private def ecallSetupInstrs : List Instr :=
  [.SLLI .x7 .x20 0x05#6, .ADDI .x7 .x7 0x200#12, .ADD .x12 .x3 .x7,
   .ADDI .x5 .x0 0x000#12, .ADDI .x10 .x21 0x000#12, .ADDI .x11 .x0 0x040#12,
   .ADDI .x13 .x0 0x000#12]

private theorem pc_seed_back :
    BitVec.ofNat 64 (0x1000 + 4 * 525) + signExtend13 0x1f70#13 =
      BitVec.ofNat 64 (0x1000 + 4 * 489) := by decide

private theorem querySeedTag_eq_words (k : Nat) (hk : k < 7) :
    (BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0 ++
      BitVec.ofNat 64 (0x5155455259000000 + k)) = querySeedTag k := by
  unfold querySeedTag
  interval_cases k <;> decide

private theorem step_sd_x21 {idx off : Nat} {rs : Reg} (h_off : off < 2048) (h_al : off % 8 = 0)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hf : fetch (submission.image .check) s = some (.base (.SD .x21 rs (BitVec.ofNat 12 off)))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchCompress + off)) = s.getReg rs ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ w, w ≠ BitVec.ofNat 64 (scratchCompress + off) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .check) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hvalid : memoryArgumentsValid s (.SD .x21 rs (BitVec.ofNat 12 off)) = true := by
    simp only [memoryArgumentsValid, memAccess, hx21, signExtend12_ofNat_lt off h_off, add_ofNat_eq]
    exact memValid_ld_sd scratchCompress off (by unfold scratchCompress; omega)
      (by rw [hMB]; unfold scratchCompress; omega) (by unfold scratchCompress; omega)
  have hstep := execute_step_base (submission.image .check) s false (.SD .x21 rs (BitVec.ofNat 12 off)) hf rfl hvalid
  refine ⟨execInstrBr s (.SD .x21 rs (BitVec.ofNat 12 off)), ?_, ?_, ?_, ?_, hstep⟩
  · simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  · simp only [execInstrBr, getMem_setPC', hx21, signExtend12_ofNat_lt off h_off, add_ofNat_eq, getMem_setMem_eq']
  · intro r; simp only [execInstrBr, getReg_setPC', getReg_setMem']
  · intro w hw; simp only [execInstrBr, getMem_setPC', hx21, signExtend12_ofNat_lt off h_off, add_ofNat_eq]
    exact getMem_setMem_ne' _ _ hw

private theorem ne_comp_pair (a b : Nat) (hab : a ≠ b) (ha : a < 64) (hb : b < 64) :
    BitVec.ofNat 64 (scratchCompress + a) ≠ BitVec.ofNat 64 (scratchCompress + b) := by
  intro h; have hv := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold scratchCompress; omega),
      Nat.mod_eq_of_lt (by unfold scratchCompress; omega)] at hv
  omega

/-- Execute the 13-instruction `li x6, 0x5155455259000000` (`idx 497 → 510`). -/
private theorem execute_li_tag (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 497)) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 510) ∧
      s'.getReg .x6 = BitVec.ofNat 64 0x5155455259000000 ∧
      (∀ r : Reg, r ≠ .x6 → s'.getReg r = s.getReg r) ∧
      s'.mem = s.mem ∧
      execute (submission.image .check) 13 s false = pure ⟨.unfinished, s', 13, 0⟩ := by
  have hA := execute_linear_block (submission.image .check) 497 liTagA s false
    (check_slice_of_chunk hasSlice_chunkM1Seeds 8 (by decide) (by decide)) hpc
    (by intro ins h; simp only [liTagA, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [liTagA, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨sA, hsA⟩ : ∃ sA, sA = liTagA.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show liTagA.length = 5 from rfl, ← hsA] at hA
  have hA_pc : sA.pc = BitVec.ofNat 64 (0x1000 + 4 * 502) := by
    simp only [hsA, liTagA, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hA_mem : sA.mem = s.mem := by simp only [hsA, liTagA, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hA_reg : ∀ r : Reg, r ≠ .x6 → sA.getReg r = s.getReg r := fun r hr => by
    simp only [hsA, liTagA, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, hr, not_false_eq_true]
  have hA_x6 : sA.getReg .x6 = BitVec.ofNat 64 0x0000000000051554 := by
    simp only [hsA, liTagA, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true]
    decide
  have hB := execute_linear_block (submission.image .check) 502 liTagB sA false
    (check_slice_of_chunk hasSlice_chunkM1Seeds 13 (by decide) (by decide)) hA_pc
    (by intro ins h; simp only [liTagB, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [liTagB, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨sB, hsB⟩ : ∃ sB, sB = liTagB.foldl execInstrBr sA := ⟨_, rfl⟩
  rw [show liTagB.length = 4 from rfl, ← hsB] at hB
  have hB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * 506) := by
    simp only [hsB, liTagB, List.foldl, execInstrBr, setPC_pc', hA_pc, pc_add_four]
  have hB_mem : sB.mem = sA.mem := by simp only [hsB, liTagB, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hB_reg : ∀ r : Reg, r ≠ .x6 → sB.getReg r = sA.getReg r := fun r hr => by
    simp only [hsB, liTagB, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, hr, not_false_eq_true]
  have hB_x6 : sB.getReg .x6 = BitVec.ofNat 64 0x0000014555154964 := by
    simp only [hsB, liTagB, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hA_x6]
    decide
  have hC := execute_linear_block (submission.image .check) 506 liTagC sB false
    (check_slice_of_chunk hasSlice_chunkM1Seeds 17 (by decide) (by decide)) hB_pc
    (by intro ins h; simp only [liTagC, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [liTagC, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨sC, hsC⟩ : ∃ sC, sC = liTagC.foldl execInstrBr sB := ⟨_, rfl⟩
  rw [show liTagC.length = 4 from rfl, ← hsC] at hC
  refine ⟨sC, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hsC, liTagC, List.foldl, execInstrBr, setPC_pc', hB_pc, pc_add_four]
  · simp only [hsC, liTagC, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hB_x6]
    decide
  · intro r hr
    simp only [hsC, liTagC, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, hr, not_false_eq_true]
    rw [hB_reg r hr, hA_reg r hr]
  · simp only [hsC, liTagC, List.foldl, execInstrBr, setPC_mem', setReg_mem', hB_mem, hA_mem]
  · exact exec_comp3_pure (submission.image .check) 5 4 4 13 5 4 4 13 s sA sB sC .unfinished
      hA hB hC rfl rfl

/-- Single iteration `k < 7` of `check` query-seed loop (`idx 489 → 489` if `k + 1 < 7` else `526`). -/
private theorem seed_iter {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (k : Nat) (hk : k < 7) (trFinal : Digest) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 489))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 k)
    (htr : readDigest s (scratchState + offTR) = trFinal) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if k + 1 = 7 then 526 else 489)) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (k + 1) ∧
      readDigest s' (scratchState + offSeeds + 32 * k) = combine compress trFinal (querySeedTag k) ∧
      (∀ r : Reg, CheckM1SeedsPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offSeeds + 32 * k ∨ scratchState + offSeeds + 32 * k + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .check) 37 s false) =
        pure ⟨.unfinished, s', 36 + COMPRESSION_CYCLES, 1⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 1. [489..496]: copyDigest trFinal -> scratchCompress
  have h1 := execute_copyDigest (submission.image .check) 489 .x3 .x21 offTR 0
    scratchState scratchCompress s false
    (check_slice_of_chunk hasSlice_chunkM1Seeds 0 (by decide) (by decide)) hpc hx3 hx21
    (by decide) (by decide)
    (by unfold offTR; omega) (by omega)
    (by unfold scratchState offTR; omega) (by unfold scratchCompress; omega)
    (by unfold offTR; omega) (by omega)
    (by rw [hMB]; unfold scratchState offTR; omega) (by rw [hMB]; unfold scratchCompress; omega)
    (Or.inr (Or.inl (by unfold scratchCompress scratchState offTR; omega)))
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = ((setDigestWords s (scratchCompress + 0) (readDigest s (scratchState + offTR))).setReg .x6
      (digestWord (readDigest s (scratchState + offTR)) 3)).setPC (BitVec.ofNat 64 (0x1000 + 4 * (489 + 8))) := ⟨_, rfl⟩
  rw [← hs1_def] at h1
  have h1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 497) := by rw [hs1_def]; simp only [setPC_pc']
  have h1_reg : ∀ r : Reg, r ≠ .x6 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1_def, getReg_setPC', getReg_setReg_ne' _ _ hr, setDigestWords_getReg]
  have h1_mem : ∀ w : Word, w.toNat < scratchCompress ∨ scratchCompress + 32 ≤ w.toNat → s1.getMem w = s.getMem w :=
    fun w hw => by
      rw [hs1_def, getMem_setPC', getMem_setReg']
      exact setDigestWords_getMem_outside _ _ _ _ (fun j hj heq => by
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchCompress; omega)] at hw; omega)
  have h1_tr : readDigest s1 scratchCompress = trFinal := by
    rw [hs1_def]
    have hmem : ∀ j < 4,
        (((setDigestWords s (scratchCompress + 0) (readDigest s (scratchState + offTR))).setReg .x6
          (digestWord (readDigest s (scratchState + offTR)) 3)).setPC
          (BitVec.ofNat 64 (0x1000 + 4 * (489 + 8)))).getMem (BitVec.ofNat 64 (scratchCompress + 8 * j)) =
        (setDigestWords s (scratchCompress + 0) (readDigest s (scratchState + offTR))).getMem
          (BitVec.ofNat 64 (scratchCompress + 8 * j)) :=
      fun _ _ => by rw [getMem_setPC', getMem_setReg']
    rw [readDigest_congr _ _ _ hmem, ← htr]
    simpa only [Nat.add_zero] using readDigest_setDigestWords_eq s (scratchCompress + 0)
      (readDigest s (scratchState + offTR)) (by unfold scratchCompress; omega)
  -- 2. [497..509]: li x6, 0x5155455259000000
  rcases execute_li_tag s1 h1_pc with ⟨s2, h2_pc, h2_x6, h2_reg, h2_mem, h2_ex⟩
  -- 3. [510]: ADD x6, x6, x20
  have hf_add := check_fetch_of_chunk hasSlice_chunkM1Seeds 21 (.ADD .x6 .x6 .x20) s2 (by decide) (by decide) h2_pc
  have h3_ex := execute_step_base (submission.image .check) s2 false (.ADD .x6 .x6 .x20) hf_add rfl rfl
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = execInstrBr s2 (.ADD .x6 .x6 .x20) := ⟨_, rfl⟩
  rw [← hs3_def] at h3_ex
  have h3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 511) := by
    rw [hs3_def]; simp only [execInstrBr, setPC_pc', h2_pc, pc_add_four]
  have h3_mem : s3.mem = s1.mem := by rw [hs3_def]; simp only [execInstrBr, setPC_mem', setReg_mem', h2_mem]
  have h3_reg : ∀ r : Reg, r ≠ .x6 → s3.getReg r = s.getReg r := fun r hr => by
    rw [hs3_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
    rw [h2_reg r hr, h1_reg r hr]
  have h3_x6 : s3.getReg .x6 = BitVec.ofNat 64 (0x5155455259000000 + k) := by
    rw [hs3_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true, h2_x6]
    rw [h2_reg .x20 (by decide), h1_reg .x20 (by decide), hx20, add_ofNat_eq]
  have h3_x21 : s3.getReg .x21 = BitVec.ofNat 64 scratchCompress := by rw [h3_reg .x21 (by decide), hx21]
  -- 4. [511..514]: four SDs writing querySeedTag k to scratchCompress + 32..56
  rcases step_sd_x21 (idx := 511) (off := 0x20) (rs := .x6) (by decide) (by decide) s3 h3_pc h3_x21
    (check_fetch_of_chunk hasSlice_chunkM1Seeds 22 _ s3 (by decide) (by decide) h3_pc) with ⟨s4, h4_pc, h4_w0, h4_reg, h4_mem, h4_ex⟩
  rcases step_sd_x21 (idx := 512) (off := 0x28) (rs := .x0) (by decide) (by decide) s4 h4_pc (by rw [h4_reg, h3_x21])
    (check_fetch_of_chunk hasSlice_chunkM1Seeds 23 _ s4 (by decide) (by decide) h4_pc) with ⟨s5, h5_pc, h5_w1, h5_reg, h5_mem, h5_ex⟩
  rcases step_sd_x21 (idx := 513) (off := 0x30) (rs := .x0) (by decide) (by decide) s5 h5_pc (by rw [h5_reg, h4_reg, h3_x21])
    (check_fetch_of_chunk hasSlice_chunkM1Seeds 24 _ s5 (by decide) (by decide) h5_pc) with ⟨s6, h6_pc, h6_w2, h6_reg, h6_mem, h6_ex⟩
  rcases step_sd_x21 (idx := 514) (off := 0x38) (rs := .x0) (by decide) (by decide) s6 h6_pc (by rw [h6_reg, h5_reg, h4_reg, h3_x21])
    (check_fetch_of_chunk hasSlice_chunkM1Seeds 25 _ s6 (by decide) (by decide) h6_pc) with ⟨s7, h7_pc, h7_w3, h7_reg, h7_mem, h7_ex⟩
  have h7_reg_s : ∀ r : Reg, r ≠ .x6 → s7.getReg r = s.getReg r := fun r hr => by
    rw [h7_reg, h6_reg, h5_reg, h4_reg, h3_reg r hr]
  have h7_mem_out : ∀ w : Word, w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat → s7.getMem w = s.getMem w := by
    intro w hw
    have hne : ∀ off, 32 ≤ off → off < 64 → w ≠ BitVec.ofNat 64 (scratchCompress + off) := by
      intro off h1 h2 heq; rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchCompress; omega)] at hw; omega
    rw [h7_mem w (hne 0x38 (by decide) (by decide)), h6_mem w (hne 0x30 (by decide) (by decide)),
        h5_mem w (hne 0x28 (by decide) (by decide)), h4_mem w (hne 0x20 (by decide) (by decide))]
    have h31 : s3.getMem w = s1.getMem w := by simp only [MachineState.getMem, h3_mem]
    rw [h31]; exact h1_mem w (by rcases hw with h | h; left; exact h; right; omega)
  have h7_comp0 : readDigest s7 scratchCompress = trFinal := by
    rw [readDigest_congr s7 s1 _ (fun j hj => by
      have hne : ∀ off, 32 ≤ off → off < 64 → BitVec.ofNat 64 (scratchCompress + 8 * j) ≠ BitVec.ofNat 64 (scratchCompress + off) :=
        fun off h1 h2 => ne_comp_pair (8 * j) off (by omega) (by omega) (by omega)
      rw [h7_mem _ (hne 0x38 (by decide) (by decide)), h6_mem _ (hne 0x30 (by decide) (by decide)),
          h5_mem _ (hne 0x28 (by decide) (by decide)), h4_mem _ (hne 0x20 (by decide) (by decide))]
      simp only [MachineState.getMem, h3_mem]), h1_tr]
  have h7_comp1 : readDigest s7 (scratchCompress + 32) = querySeedTag k := by
    unfold readDigest
    have hm0 : s7.getMem (BitVec.ofNat 64 (scratchCompress + 32 + 8 * 0)) = BitVec.ofNat 64 (0x5155455259000000 + k) := by
      rw [show scratchCompress + 32 + 8 * 0 = scratchCompress + 0x20 by omega,
          h7_mem _ (ne_comp_pair 0x20 0x38 (by decide) (by decide) (by decide)),
          h6_mem _ (ne_comp_pair 0x20 0x30 (by decide) (by decide) (by decide)),
          h5_mem _ (ne_comp_pair 0x20 0x28 (by decide) (by decide) (by decide)), h4_w0, h3_x6]
    have hm1 : s7.getMem (BitVec.ofNat 64 (scratchCompress + 32 + 8 * 1)) = BitVec.ofNat 64 0 := by
      rw [show scratchCompress + 32 + 8 * 1 = scratchCompress + 0x28 by omega,
          h7_mem _ (ne_comp_pair 0x28 0x38 (by decide) (by decide) (by decide)),
          h6_mem _ (ne_comp_pair 0x28 0x30 (by decide) (by decide) (by decide)), h5_w1, getReg_x0']
    have hm2 : s7.getMem (BitVec.ofNat 64 (scratchCompress + 32 + 8 * 2)) = BitVec.ofNat 64 0 := by
      rw [show scratchCompress + 32 + 8 * 2 = scratchCompress + 0x30 by omega,
          h7_mem _ (ne_comp_pair 0x30 0x38 (by decide) (by decide) (by decide)), h6_w2, getReg_x0']
    have hm3 : s7.getMem (BitVec.ofNat 64 (scratchCompress + 32 + 8 * 3)) = BitVec.ofNat 64 0 := by
      rw [show scratchCompress + 32 + 8 * 3 = scratchCompress + 0x38 by omega, h7_w3, getReg_x0']
    rw [hm0, hm1, hm2, hm3]; exact querySeedTag_eq_words k hk
  -- 5. [515..521]: ECALL argument setup
  have h8_ex := execute_linear_block (submission.image .check) 515 ecallSetupInstrs s7 false
    (check_slice_of_chunk hasSlice_chunkM1Seeds 26 (by decide) (by decide)) h7_pc
    (by intro ins h; simp only [ecallSetupInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro j hj; simp only [ecallSetupInstrs, List.length_cons, List.length_nil] at hj; interval_cases j <;> rfl)
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = ecallSetupInstrs.foldl execInstrBr s7 := ⟨_, rfl⟩
  rw [show ecallSetupInstrs.length = 7 from rfl, ← hs8_def] at h8_ex
  have h8_pc : s8.pc = BitVec.ofNat 64 (0x1000 + 4 * 522) := by
    simp only [hs8_def, ecallSetupInstrs, List.foldl, execInstrBr, setPC_pc', h7_pc, pc_add_four]
  have h8_mem : s8.mem = s7.mem := by simp only [hs8_def, ecallSetupInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have h8_reg : ∀ r : Reg, r ≠ .x5 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s8.getReg r = s7.getReg r := by
    intro r h5 h7 h10 h11 h12 h13
    simp only [hs8_def, ecallSetupInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
      h5, h7, h10, h11, h12, h13, not_false_eq_true]
  have h8_x5 : s8.getReg .x5 = 0 := by
    simp only [hs8_def, ecallSetupInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have h8_x10 : s8.getReg .x10 = BitVec.ofNat 64 scratchCompress := by
    simp only [hs8_def, ecallSetupInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, h7_reg_s .x21 (by decide), hx21,
      signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have h8_x11 : s8.getReg .x11 = 64 := by
    simp only [hs8_def, ecallSetupInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have h8_x12 : s8.getReg .x12 = BitVec.ofNat 64 (scratchState + offSeeds + 32 * k) := by
    simp only [hs8_def, ecallSetupInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, h7_reg_s .x3 (by decide), hx3,
      h7_reg_s .x20 (by decide), hx20, signExtend12_ofNat_lt 0x200 (by omega)]
    rw [show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k k 5 (by omega), add_ofNat_eq, add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by unfold offSeeds; omega)
  have h8_x13 : s8.getReg .x13 = 0 := by
    simp only [hs8_def, ecallSetupInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  -- 6. [522]: ECALL compress
  have hf_ec := check_fetch_of_chunk hasSlice_chunkM1Seeds 33 .ECALL s8 (by decide) (by decide) h8_pc
  have h9_raw := execute_step_compress (submission.image .check) s8 false scratchCompress
    (scratchState + offSeeds + 32 * k) hf_ec h8_x5 h8_x10 h8_x11 h8_x12 h8_x13
    (by unfold scratchCompress; omega) (by rw [hMB]; unfold scratchCompress; omega)
    (by unfold scratchState offSeeds; omega) (by rw [hMB]; unfold scratchState offSeeds; omega)
  have h64 : readBuffer s8 scratchCompress 64 = (querySeedTag k ++ trFinal : BitVec COMPRESSION_INPUT_LENGTH) := by
    rw [readBuffer_64_eq_readDigest s8 scratchCompress (by unfold scratchCompress; omega),
        readDigest_congr s8 s7 _ (fun _ _ => by simp only [MachineState.getMem, h8_mem]),
        readDigest_congr s8 s7 _ (fun _ _ => by simp only [MachineState.getMem, h8_mem]),
        h7_comp0, h7_comp1]
  have h9_sim : simulateQ impl (execute (submission.image .check) 1 s8 false) =
      pure ⟨.unfinished, (setDigestWords s8 (scratchState + offSeeds + 32 * k)
        (combine compress trFinal (querySeedTag k))).setPC (BitVec.ofNat 64 (0x1000 + 4 * 523)),
        COMPRESSION_CYCLES, 1⟩ := by
    have hans : compress (readBuffer s8 scratchCompress 64) = combine compress trFinal (querySeedTag k) := by
      rw [h64]; rfl
    rw [h9_raw, simulateQ_bind, simulateQ_spec_query,
        hcomp (readBuffer s8 scratchCompress 64), pure_bind, simulateQ_pure]
    dsimp only [COMPRESSION_OUTPUT_LENGTH]
    rw [hans, writeBits_256_eq_setDigestWords s8 (scratchState + offSeeds + 32 * k) _
          (by unfold scratchState offSeeds; omega), h8_pc, pc_add_four]
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = (setDigestWords s8 (scratchState + offSeeds + 32 * k)
      (combine compress trFinal (querySeedTag k))).setPC (BitVec.ofNat 64 (0x1000 + 4 * 523)) := ⟨_, rfl⟩
  rw [← hs9_def] at h9_sim
  have h9_pc : s9.pc = BitVec.ofNat 64 (0x1000 + 4 * 523) := by rw [hs9_def]; simp only [setPC_pc']
  have h9_reg : ∀ r : Reg, s9.getReg r = s8.getReg r := fun r => by
    rw [hs9_def]; simp only [getReg_setPC', setDigestWords_getReg]
  have h9_seed : readDigest s9 (scratchState + offSeeds + 32 * k) = combine compress trFinal (querySeedTag k) := by
    rw [hs9_def]
    have hm : ∀ j < 4,
        ((setDigestWords s8 (scratchState + offSeeds + 32 * k)
          (combine compress trFinal (querySeedTag k))).setPC
          (BitVec.ofNat 64 (0x1000 + 4 * 523))).getMem
          (BitVec.ofNat 64 (scratchState + offSeeds + 32 * k + 8 * j)) =
        (setDigestWords s8 (scratchState + offSeeds + 32 * k)
          (combine compress trFinal (querySeedTag k))).getMem
          (BitVec.ofNat 64 (scratchState + offSeeds + 32 * k + 8 * j)) :=
      fun _ _ => getMem_setPC' _ _ _
    rw [readDigest_congr _ _ _ hm]
    exact readDigest_setDigestWords_eq s8 (scratchState + offSeeds + 32 * k) _
      (by unfold scratchState offSeeds; omega)
  have h9_mem : ∀ w : Word,
      (w.toNat < scratchState + offSeeds + 32 * k ∨ scratchState + offSeeds + 32 * k + 32 ≤ w.toNat) →
      s9.getMem w = s7.getMem w := by
    intro w hw
    rw [hs9_def, getMem_setPC', setDigestWords_getMem_outside _ _ _ _ (fun j hj heq => by
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSeeds; omega)] at hw; omega)]
    simp only [MachineState.getMem, h8_mem]
  -- 7. [523..525]: ADDI x20, x20, 1; ADDI x6, x0, 7; BNE x20, x6, 489
  have h10_ex := execute_linear_block (submission.image .check) 523
    [.ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x007#12] s9 false
    (check_slice_of_chunk hasSlice_chunkM1Seeds 34 (by decide) (by decide)) h9_pc
    (by intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl)
    (by intro j hj; simp only [List.length_cons, List.length_nil] at hj; interval_cases j <;> rfl)
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = ([.ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x007#12] : List Instr).foldl execInstrBr s9 := ⟨_, rfl⟩
  rw [show ([.ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x007#12] : List Instr).length = 2 from rfl, ← hs10_def] at h10_ex
  have h10_pc : s10.pc = BitVec.ofNat 64 (0x1000 + 4 * 525) := by
    simp only [hs10_def, List.foldl, execInstrBr, setPC_pc', h9_pc, pc_add_four]
  have h10_mem : s10.mem = s9.mem := by simp only [hs10_def, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have h10_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s10.getReg r = s9.getReg r := fun r h6 h20 => by
    simp only [hs10_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h6, h20, not_false_eq_true]
  have h10_x20 : s10.getReg .x20 = BitVec.ofNat 64 (k + 1) := by
    simp only [hs10_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, h9_reg .x20,
      h8_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h7_reg_s .x20 (by decide), hx20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
  have h10_x6 : s10.getReg .x6 = BitVec.ofNat 64 7 := by
    simp only [hs10_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have hf_bne := check_fetch_of_chunk hasSlice_chunkM1Seeds 36 (.BNE .x20 .x6 0x1f70#13) s10 (by decide) (by decide) h10_pc
  have h11_ex := execute_step_base (submission.image .check) s10 false (.BNE .x20 .x6 0x1f70#13) hf_bne rfl rfl
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = execInstrBr s10 (.BNE .x20 .x6 0x1f70#13) := ⟨_, rfl⟩
  rw [← hs11_def] at h11_ex
  have h11_mem : s11.mem = s9.mem := by
    rw [hs11_def]; dsimp only [execInstrBr]; split <;> rw [setPC_mem', h10_mem]
  have h11_reg : ∀ r : Reg, s11.getReg r = s10.getReg r := fun r => by
    rw [hs11_def]; dsimp only [execInstrBr]; split <;> exact getReg_setPC' _ _ _
  refine ⟨s11, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs11_def]; simp only [execInstrBr, h10_x20, h10_x6, h10_pc]
    by_cases hdone : k + 1 = 7
    · rw [if_pos hdone, hdone]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc', pc_add_four]
    · have hneq : (BitVec.ofNat 64 (k + 1) != BitVec.ofNat 64 7) = true := by
        rw [bne_iff_ne]; intro heq; have hv := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact hdone hv
      rw [if_neg hdone, if_pos hneq]; simp only [setPC_pc', pc_seed_back]
  · rw [h11_reg, h10_x20]
  · rw [readDigest_congr s11 s9 _ (fun _ _ => by simp only [MachineState.getMem, h11_mem]), h9_seed]
  · intro r ⟨h5, h6, h7, h10, h11, h12, h13, h20⟩
    rw [h11_reg, h10_reg r h6 h20, h9_reg, h8_reg r h5 h7 h10 h11 h12 h13, h7_reg_s r h6]
  · intro w hC hS
    have h119 : s11.getMem w = s9.getMem w := by simp only [MachineState.getMem, h11_mem]
    rw [h119, h9_mem w hS, h7_mem_out w hC]
  · have h03 := exec_comp3_pure (submission.image .check) 8 13 1 22 8 13 1 22 s s1 s2 s3 .unfinished
      h1 h2_ex h3_ex rfl rfl
    have h36 := exec_comp3_pure (submission.image .check) 1 1 1 3 1 1 1 3 s3 s4 s5 s6 .unfinished
      h4_ex h5_ex h6_ex rfl rfl
    have h68 := exec_comp_pure (submission.image .check) 1 7 8 1 7 8 s6 s7 s8 .unfinished
      h7_ex h8_ex rfl rfl
    have h08 := exec_comp3_pure (submission.image .check) 22 3 8 33 22 3 8 33 s s3 s6 s8 .unfinished
      h03 h36 h68 rfl rfl
    have h09 := sim_comp_ps impl (submission.image .check) 33 1 34 33 COMPRESSION_CYCLES
      (33 + COMPRESSION_CYCLES) 1 s s8 s9 .unfinished h08 h9_sim rfl rfl
    have h911 := exec_comp_pure (submission.image .check) 2 1 3 2 1 3 s9 s10 s11 .unfinished
      h10_ex h11_ex rfl rfl
    exact sim_comp_sp impl (submission.image .check) 34 3 37 (33 + COMPRESSION_CYCLES) 3
      (36 + COMPRESSION_CYCLES) 1 s s9 s11 .unfinished h09 h911 rfl (by omega)

private theorem seed_loop {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (trFinal : Digest) :
    ∀ (rem : Nat), rem < 7 → ∀ (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 489) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x21 = BitVec.ofNat 64 scratchCompress →
      s.getReg .x20 = BitVec.ofNat 64 (6 - rem) →
      readDigest s (scratchState + offTR) = trFinal →
      (∀ i < 6 - rem, readDigest s (scratchState + offSeeds + 32 * i) = combine compress trFinal (querySeedTag i)) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 526) ∧
        (∀ i < 7, readDigest s' (scratchState + offSeeds + 32 * i) = combine compress trFinal (querySeedTag i)) ∧
        (∀ r : Reg, CheckM1SeedsPresReg r → s'.getReg r = s.getReg r) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + offSeeds ∨ scratchState + offSeeds + 32 * 7 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .check) (37 * (rem + 1)) s false) =
          pure ⟨.unfinished, s', (36 + COMPRESSION_CYCLES) * (rem + 1), rem + 1⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc hx3 hx21 hx20 htr hprev
    rcases seed_iter impl compress hcomp 6 (by omega) trFinal s hpc hx3 hx21 hx20 htr with
      ⟨s', hpc', _, hsd', hreg', hmem', hex'⟩
    simp only [↓reduceIte] at hpc'
    refine ⟨s', hpc', ?_, hreg', ?_, ?_⟩
    · intro i hi
      by_cases heq : i = 6
      · subst heq; exact hsd'
      · rw [readDigest_congr s' s _ (fun j hj => hmem' _
          (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSeeds; omega)]; unfold scratchCompress scratchState offSeeds; omega))
          (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSeeds; omega)]; omega))), hprev i (by omega)]
    · intro w hC hS; exact hmem' w hC (by rcases hS with h | h; left; omega; right; omega)
    · simpa only [Nat.zero_add, Nat.mul_one] using hex'
  | succ rem' ih =>
    intro hrem s hpc hx3 hx21 hx20 htr hprev
    set idx := 6 - (rem' + 1)
    have hidx : idx < 7 := by omega
    have hne : idx + 1 ≠ 7 := by omega
    have hnxt : idx + 1 = 6 - rem' := by omega
    rcases seed_iter impl compress hcomp idx hidx trFinal s hpc hx3 hx21 hx20 htr with
      ⟨s1, h1_pc, h1_x20, h1_sd, h1_reg, h1_mem, h1_ex⟩
    simp only [hne, ↓reduceIte] at h1_pc; rw [hnxt] at h1_x20
    rcases ih (by omega) s1 h1_pc
      (by rw [h1_reg .x3 (by unfold CheckM1SeedsPresReg; decide), hx3])
      (by rw [h1_reg .x21 (by unfold CheckM1SeedsPresReg; decide), hx21]) h1_x20
      (by rw [readDigest_congr s1 s _ (fun j hj => h1_mem _
            (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)]; unfold scratchCompress scratchState offTR; omega))
            (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)]; unfold offTR offSeeds; omega))), htr])
      (fun i hi => by
        by_cases heq : i = idx
        · subst heq; exact h1_sd
        · rw [readDigest_congr s1 s _ (fun j hj => h1_mem _
            (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSeeds; omega)]; unfold scratchCompress scratchState offSeeds; omega))
            (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSeeds; omega)]; omega))), hprev i (by omega)]) with
      ⟨s2, h2_pc, h2_sd, h2_reg, h2_mem, h2_ex⟩
    refine ⟨s2, h2_pc, h2_sd, ?_, ?_, ?_⟩
    · intro r hr; rw [h2_reg r hr, h1_reg r hr]
    · intro w hC hS
      rw [h2_mem w hC hS, h1_mem w hC (by rcases hS with h | h; left; omega; right; omega)]
    · exact sim_comp_ss impl (submission.image .check) 37 (37 * (rem' + 1)) (37 * (rem' + 1 + 1))
        (36 + COMPRESSION_CYCLES) ((36 + COMPRESSION_CYCLES) * (rem' + 1))
        ((36 + COMPRESSION_CYCLES) * (rem' + 1 + 1)) 1 (rem' + 1) (rem' + 1 + 1)
        s s1 s2 .unfinished h1_ex h2_ex (by ring) (by ring) (by omega)

/-- Full `check` Mode 1 seed derivation (`idx 489 → 527`): derives all 7 query seeds
into `scratchState + offSeeds + 32 * m` (`m = 0..6`) and sets `offSavedSeedM := 0`. -/
theorem execute_check_m1_seeds {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (trFinal : Digest) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 489))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 0)
    (htr : readDigest s (scratchState + offTR) = trFinal) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 527) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 0 ∧
      (∀ i < 7, readDigest s' (scratchState + offSeeds + 32 * i) = combine compress trFinal (querySeedTag i)) ∧
      (∀ r : Reg, CheckM1SeedsPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offSeeds ∨ scratchState + offSeeds + 32 * 7 ≤ w.toNat) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedSeedM) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .check) checkM1SeedsSteps s false) =
        pure ⟨.unfinished, s', checkM1SeedsCycles, 7⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  rcases seed_loop impl compress hcomp trFinal 6 (by omega) s hpc hx3 hx21
    (by simpa only [Nat.sub_self] using hx20) htr (fun i hi => by omega) with
    ⟨s1, h1_pc, h1_sd, h1_reg, h1_mem, h1_sim⟩
  -- 526: SD x3, x0, 0x328 (offSavedSeedM)
  have h1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h1_reg .x3 (by unfold CheckM1SeedsPresReg; decide), hx3]
  have hf526 := check_fetch_of_chunk hasSlice_chunkM1Seeds 37 (.SD .x3 .x0 0x328#12) s1
    (by decide) (by decide) h1_pc
  have hval526 : memoryArgumentsValid s1 (.SD .x3 .x0 0x328#12) = true := by
    simp only [memoryArgumentsValid, memAccess, h1_x3, signExtend12_ofNat_lt 0x328 (by omega), add_ofNat_eq]
    exact memValid_ld_sd scratchState 0x328
      (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
  have h526 := execute_step_base (submission.image .check) s1 false (.SD .x3 .x0 0x328#12) hf526 rfl hval526
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.SD .x3 .x0 0x328#12) := ⟨_, rfl⟩
  rw [← hs2_def] at h526
  have h2_mem : ∀ w : Word, w ≠ BitVec.ofNat 64 (scratchState + offSavedSeedM) → s2.getMem w = s1.getMem w :=
    fun w hw => by
      rw [hs2_def]; simp only [execInstrBr, getMem_setPC', h1_x3, signExtend12_ofNat_lt 0x328 (by omega), add_ofNat_eq]
      exact getMem_setMem_ne' _ _ hw
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs2_def]; simp only [execInstrBr, setPC_pc', h1_pc, pc_add_four]
  · rw [hs2_def]; change (execInstrBr s1 (.SD .x3 .x0 0x328#12)).getMem (BitVec.ofNat 64 (scratchState + 0x328)) = _
    simp only [execInstrBr, getMem_setPC', h1_x3, signExtend12_ofNat_lt 0x328 (by omega), add_ofNat_eq,
      getMem_setMem_eq', getReg_x0']
  · intro i hi
    rw [readDigest_congr s2 s1 _ (fun k hk => h2_mem _ (word_ne_of_nat_ne _ _
      (by unfold scratchState offSeeds; omega) (by unfold scratchState offSavedSeedM; omega)
      (by unfold offSeeds offSavedSeedM; omega))), h1_sd i hi]
  · intro r hr
    rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setMem']; exact h1_reg r hr
  · intro w hC hS hSM
    rw [h2_mem w hSM, h1_mem w hC hS]
  · exact sim_comp_sp impl (submission.image .check) (37 * (6 + 1)) 1 checkM1SeedsSteps
      ((36 + COMPRESSION_CYCLES) * (6 + 1)) 1 checkM1SeedsCycles 7 s s1 s2 .unfinished
      h1_sim h526 rfl (by unfold checkM1SeedsCycles; omega)

end CommitGolfCandidate.CheckMode1Seeds
