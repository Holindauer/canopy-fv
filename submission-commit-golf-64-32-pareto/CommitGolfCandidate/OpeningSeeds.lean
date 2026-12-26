import CommitGolfCandidate.OpeningRoundHelpers

/-!
# Mode 1 Opening — Query Seed Derivation `om1-seed` (`idx 583 → 621`)

Derives the 7 BaseFold query seeds `seed_m = combine compress trFinal (querySeedTag m)`
for `m ∈ {0..6}` and stores them at `scratchState + offSeeds + 32 * m`.

Total: `260` steps, `253 + 7 * COMPRESSION_CYCLES` cycles, `7` compression oracle calls.
-/

namespace CommitGolfCandidate.OpeningSeeds

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.OpeningChunks
open CommitGolfCandidate.Rv64Helpers CommitGolfCandidate.OpeningRoundHelpers

/-- Step count for `om1-seed` (`idx 583 → 621`): `1 + 7 * 37 = 260`. -/
def om1SeedsSteps : Nat := 260

/-- Cycle count for `om1-seed` (`idx 583 → 621`): `253 + 7 * COMPRESSION_CYCLES`. -/
def om1SeedsCycles : Nat := 253 + 7 * COMPRESSION_CYCLES

/-- Registers preserved across `om1-seed`. -/
def Om1SeedsPresReg (r : Reg) : Prop :=
  r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x20

private def liTagA : List Instr :=
  [.ADDI .x6 .x0 0x000#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x0a2#12,
   .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x554#12]

private def liTagB : List Instr :=
  [.SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x2a9#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x164#12]

private def liTagC : List Instr :=
  [.SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x000#12, .SLLI .x6 .x6 0x0b#6, .ADDI .x6 .x6 0x000#12]

private def writeTagInstrs : List Instr :=
  [.ADD .x6 .x6 .x20, .SD .x21 .x6 0x020#12, .SD .x21 .x0 0x028#12,
   .SD .x21 .x0 0x030#12, .SD .x21 .x0 0x038#12]

private def ecallSetupInstrs : List Instr :=
  [.SLLI .x7 .x20 0x05#6, .ADDI .x7 .x7 0x200#12, .ADD .x12 .x3 .x7,
   .ADDI .x5 .x0 0x000#12, .ADDI .x10 .x21 0x000#12, .ADDI .x11 .x0 0x040#12,
   .ADDI .x13 .x0 0x000#12]

private theorem se13_seed_back : signExtend13 0x1f70#13 = -BitVec.ofNat 64 (4 * 36) := by decide
private theorem pc_seed_back :
    BitVec.ofNat 64 (0x1000 + 4 * 620) + -BitVec.ofNat 64 (4 * 36) =
      BitVec.ofNat 64 (0x1000 + 4 * 584) := by decide

private theorem querySeedTag_eq_words (k : Nat) (hk : k < 7) :
    (BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0 ++
      BitVec.ofNat 64 (0x5155455259000000 + k)) = querySeedTag k := by
  unfold querySeedTag
  interval_cases k <;> decide

private theorem step_sd_x21 {idx off : Nat} {rs : Reg} (h_off : off < 2048) (h_al : off % 8 = 0)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hf : fetch (submission.image .opening) s = some (.base (.SD .x21 rs (BitVec.ofNat 12 off)))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchCompress + off)) = s.getReg rs ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ w, w ≠ BitVec.ofNat 64 (scratchCompress + off) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hvalid : memoryArgumentsValid s (.SD .x21 rs (BitVec.ofNat 12 off)) = true := by
    simp only [memoryArgumentsValid, memAccess, hx21, signExtend12_ofNat_lt off h_off, add_ofNat_eq]
    exact memValid_ld_sd scratchCompress off (by unfold scratchCompress; omega)
      (by unfold scratchCompress; omega) (by unfold scratchCompress; omega)
  have hstep := execute_step_base (submission.image .opening) s false (.SD .x21 rs (BitVec.ofNat 12 off)) hf rfl hvalid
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

/-- Execute the 13-instruction `li x6, 0x5155455259000000` (`idx 592 → 605`). -/
private theorem execute_li_tag (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 592)) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 605) ∧
      s'.getReg .x6 = BitVec.ofNat 64 0x5155455259000000 ∧
      (∀ r : Reg, r ≠ .x6 → s'.getReg r = s.getReg r) ∧
      s'.mem = s.mem ∧
      execute (submission.image .opening) 13 s false = pure ⟨.unfinished, s', 13, 0⟩ := by
  have hslA : HasSlice (submission.image .opening) 592 liTagA :=
    slice_of_chunk hasSlice_chunkRound3 37 (by decide) (by decide)
  have hA := execute_linear_block (submission.image .opening) 592 liTagA s false hslA hpc
    (by intro ins h; simp only [liTagA, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [liTagA, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨sA, hsA⟩ : ∃ sA, sA = liTagA.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show liTagA.length = 5 from rfl, ← hsA] at hA
  have hA_pc : sA.pc = BitVec.ofNat 64 (0x1000 + 4 * 597) := by
    simp only [hsA, liTagA, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hA_mem : sA.mem = s.mem := by simp only [hsA, liTagA, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hA_reg : ∀ r : Reg, r ≠ .x6 → sA.getReg r = s.getReg r := by
    intro r hr; simp only [hsA, liTagA, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, hr, not_false_eq_true]
  have hA_x6 : sA.getReg .x6 = BitVec.ofNat 64 0x0000000000051554 := by
    simp only [hsA, liTagA, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true]
    decide
  have hslB : HasSlice (submission.image .opening) 597 liTagB :=
    slice_of_chunk hasSlice_chunkRound3 42 (by decide) (by decide)
  have hB := execute_linear_block (submission.image .opening) 597 liTagB sA false hslB hA_pc
    (by intro ins h; simp only [liTagB, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [liTagB, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨sB, hsB⟩ : ∃ sB, sB = liTagB.foldl execInstrBr sA := ⟨_, rfl⟩
  rw [show liTagB.length = 4 from rfl, ← hsB] at hB
  have hB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * 601) := by
    simp only [hsB, liTagB, List.foldl, execInstrBr, setPC_pc', hA_pc, pc_add_four]
  have hB_mem : sB.mem = sA.mem := by simp only [hsB, liTagB, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hB_reg : ∀ r : Reg, r ≠ .x6 → sB.getReg r = sA.getReg r := by
    intro r hr; simp only [hsB, liTagB, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, hr, not_false_eq_true]
  have hB_x6 : sB.getReg .x6 = BitVec.ofNat 64 0x0000014555154964 := by
    simp only [hsB, liTagB, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hA_x6]
    decide
  have hslC : HasSlice (submission.image .opening) 601 liTagC :=
    slice_of_chunk hasSlice_chunkRound3 46 (by decide) (by decide)
  have hC := execute_linear_block (submission.image .opening) 601 liTagC sB false hslC hB_pc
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
  · rw [show (13 : Nat) = 5 + (4 + 4) from rfl, execute_compose_pure hA, execute_compose_pure hB, hC]
    simp only [pure_bind, Execution.charge]

/-- Single iteration `k < 7` of `om1-seed` (`idx 584 → 584` if `k+1 < 7` else `621`). -/
private theorem seed_iter {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (k : Nat) (hk : k < 7) (trFinal : Digest) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 584))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 k)
    (htr : readDigest s (scratchState + offTR) = trFinal) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if k + 1 = 7 then 621 else 584)) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (k + 1) ∧
      readDigest s' (scratchState + offSeeds + 32 * k) = combine compress trFinal (querySeedTag k) ∧
      (∀ r : Reg, Om1SeedsPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offSeeds + 32 * k ∨ scratchState + offSeeds + 32 * k + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) 37 s false) =
        pure ⟨.unfinished, s', 36 + COMPRESSION_CYCLES, 1⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 1. [584..591]: copyDigest trFinal -> scratchCompress
  have hslCp : HasSlice (submission.image .opening) 584 (copyDigestInstrs .x3 .x21 offTR 0) :=
    slice_of_chunk hasSlice_chunkRound3 29 (by decide) (by decide)
  have h1 := execute_copyDigest (submission.image .opening) 584 .x3 .x21 offTR 0
    scratchState scratchCompress s false hslCp hpc hx3 hx21 (by decide) (by decide)
    (by unfold offTR; omega) (by omega) (by unfold scratchState offTR; omega) (by unfold scratchCompress; omega)
    (by unfold offTR; omega) (by omega) (by unfold scratchState offTR; omega) (by unfold scratchCompress; omega)
    (Or.inr (Or.inl (by unfold scratchCompress scratchState offTR; omega)))
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = ((setDigestWords s (scratchCompress + 0) (readDigest s (scratchState + offTR))).setReg .x6
      (digestWord (readDigest s (scratchState + offTR)) 3)).setPC (BitVec.ofNat 64 (0x1000 + 4 * (584 + 8))) := ⟨_, rfl⟩
  rw [← hs1_def] at h1
  have h1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 592) := by
    rw [hs1_def]; simp only [setPC_pc']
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
          (BitVec.ofNat 64 (0x1000 + 4 * (584 + 8)))).getMem (BitVec.ofNat 64 (scratchCompress + 8 * j)) =
        (setDigestWords s (scratchCompress + 0) (readDigest s (scratchState + offTR))).getMem
          (BitVec.ofNat 64 (scratchCompress + 8 * j)) :=
      fun j _ => by rw [getMem_setPC', getMem_setReg']
    rw [readDigest_congr _ _ _ hmem, ← htr]
    simpa only [Nat.add_zero] using readDigest_setDigestWords_eq s (scratchCompress + 0) (readDigest s (scratchState + offTR))
      (by unfold scratchCompress; omega)
  -- 2. [592..604]: li x6, 0x5155455259000000
  rcases execute_li_tag s1 h1_pc with ⟨s2, h2_pc, h2_x6, h2_reg, h2_mem, h2_ex⟩
  -- 3. [605]: ADD x6, x6, x20
  have hf_add : fetch (submission.image .opening) s2 = some (.base (.ADD .x6 .x6 .x20)) :=
    fetch_of_chunk hasSlice_chunkRound3 50 _ s2 (by decide) (by decide) h2_pc
  have h3_ex := execute_step_base (submission.image .opening) s2 false (.ADD .x6 .x6 .x20) hf_add rfl rfl
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = execInstrBr s2 (.ADD .x6 .x6 .x20) := ⟨_, rfl⟩
  rw [← hs3_def] at h3_ex
  have h3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 606) := by
    rw [hs3_def]; simp only [execInstrBr, setPC_pc', h2_pc, pc_add_four]
  have h3_mem : s3.mem = s1.mem := by rw [hs3_def]; simp only [execInstrBr, setPC_mem', setReg_mem', h2_mem]
  have h3_reg : ∀ r : Reg, r ≠ .x6 → s3.getReg r = s.getReg r := fun r hr => by
    rw [hs3_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
    rw [h2_reg r hr, h1_reg r hr]
  have h3_x6 : s3.getReg .x6 = BitVec.ofNat 64 (0x5155455259000000 + k) := by
    rw [hs3_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true, h2_x6]
    rw [h2_reg .x20 (by decide), h1_reg .x20 (by decide), hx20, add_ofNat_eq]
  have h3_x21 : s3.getReg .x21 = BitVec.ofNat 64 scratchCompress := by rw [h3_reg .x21 (by decide), hx21]
  -- 4. [606..609]: four SDs writing querySeedTag k to scratchCompress + 32..56
  rcases step_sd_x21 (idx := 606) (off := 0x20) (rs := .x6) (by decide) (by decide) s3 h3_pc h3_x21
    (fetch_of_chunk hasSlice_chunkRound3 51 _ s3 (by decide) (by decide) h3_pc) with ⟨s4, h4_pc, h4_w0, h4_reg, h4_mem, h4_ex⟩
  rcases step_sd_x21 (idx := 607) (off := 0x28) (rs := .x0) (by decide) (by decide) s4 h4_pc (by rw [h4_reg, h3_x21])
    (fetch_of_chunk hasSlice_chunkRound3 52 _ s4 (by decide) (by decide) h4_pc) with ⟨s5, h5_pc, h5_w1, h5_reg, h5_mem, h5_ex⟩
  rcases step_sd_x21 (idx := 608) (off := 0x30) (rs := .x0) (by decide) (by decide) s5 h5_pc (by rw [h5_reg, h4_reg, h3_x21])
    (fetch_of_chunk hasSlice_chunkRound3 53 _ s5 (by decide) (by decide) h5_pc) with ⟨s6, h6_pc, h6_w2, h6_reg, h6_mem, h6_ex⟩
  rcases step_sd_x21 (idx := 609) (off := 0x38) (rs := .x0) (by decide) (by decide) s6 h6_pc (by rw [h6_reg, h5_reg, h4_reg, h3_x21])
    (fetch_of_chunk hasSlice_chunkRound3 54 _ s6 (by decide) (by decide) h6_pc) with ⟨s7, h7_pc, h7_w3, h7_reg, h7_mem, h7_ex⟩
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
  -- 5. [610..616]: ECALL argument setup
  have hslSet : HasSlice (submission.image .opening) 610 ecallSetupInstrs :=
    slice_of_chunk hasSlice_chunkRound3 55 (by decide) (by decide)
  have h8_ex := execute_linear_block (submission.image .opening) 610 ecallSetupInstrs s7 false hslSet h7_pc
    (by intro ins h; simp only [ecallSetupInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro j hj; simp only [ecallSetupInstrs, List.length_cons, List.length_nil] at hj; interval_cases j <;> rfl)
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = ecallSetupInstrs.foldl execInstrBr s7 := ⟨_, rfl⟩
  rw [show ecallSetupInstrs.length = 7 from rfl, ← hs8_def] at h8_ex
  have h8_pc : s8.pc = BitVec.ofNat 64 (0x1000 + 4 * 617) := by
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
  -- 6. [617]: ECALL compress
  have hf_ec : fetch (submission.image .opening) s8 = some (.base .ECALL) :=
    fetch_of_chunk hasSlice_chunkRound3 62 _ s8 (by decide) (by decide) h8_pc
  have h9_raw := execute_step_compress (submission.image .opening) s8 false scratchCompress
    (scratchState + offSeeds + 32 * k) hf_ec h8_x5 h8_x10 h8_x11 h8_x12 h8_x13
    (by unfold scratchCompress; omega) (by unfold scratchCompress; omega)
    (by unfold scratchState offSeeds; omega) (by unfold scratchState offSeeds; omega)
  have h64 : readBuffer s8 scratchCompress 64 = (querySeedTag k ++ trFinal : BitVec COMPRESSION_INPUT_LENGTH) := by
    rw [readBuffer_64_eq_readDigest s8 scratchCompress (by unfold scratchCompress; omega),
        readDigest_congr s8 s7 _ (fun _ _ => by simp only [MachineState.getMem, h8_mem]),
        readDigest_congr s8 s7 _ (fun _ _ => by simp only [MachineState.getMem, h8_mem]),
        h7_comp0, h7_comp1]
  have h9_sim : simulateQ impl (execute (submission.image .opening) 1 s8 false) =
      pure ⟨.unfinished, (setDigestWords s8 (scratchState + offSeeds + 32 * k)
        (combine compress trFinal (querySeedTag k))).setPC (BitVec.ofNat 64 (0x1000 + 4 * 618)),
        COMPRESSION_CYCLES, 1⟩ := by
    have hans : compress (readBuffer s8 scratchCompress 64) = combine compress trFinal (querySeedTag k) := by
      rw [h64]; rfl
    rw [h9_raw, simulateQ_bind, simulateQ_spec_query,
        hcomp (readBuffer s8 scratchCompress 64), pure_bind, simulateQ_pure]
    dsimp only [COMPRESSION_OUTPUT_LENGTH]
    rw [hans, writeBits_256_eq_setDigestWords s8 (scratchState + offSeeds + 32 * k) _
          (by unfold scratchState offSeeds; omega), h8_pc, pc_add_four]
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = (setDigestWords s8 (scratchState + offSeeds + 32 * k)
      (combine compress trFinal (querySeedTag k))).setPC (BitVec.ofNat 64 (0x1000 + 4 * 618)) := ⟨_, rfl⟩
  rw [← hs9_def] at h9_sim
  have h9_pc : s9.pc = BitVec.ofNat 64 (0x1000 + 4 * 618) := by
    rw [hs9_def]; simp only [setPC_pc']
  have h9_reg : ∀ r : Reg, s9.getReg r = s8.getReg r := fun r => by
    rw [hs9_def]; simp only [getReg_setPC', setDigestWords_getReg]
  have h9_seed : readDigest s9 (scratchState + offSeeds + 32 * k) = combine compress trFinal (querySeedTag k) := by
    rw [hs9_def]
    have hm : ∀ j < 4,
        ((setDigestWords s8 (scratchState + offSeeds + 32 * k)
          (combine compress trFinal (querySeedTag k))).setPC
          (BitVec.ofNat 64 (0x1000 + 4 * 618))).getMem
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
  -- 7. [618..620]: ADDI x20, x20, 1; ADDI x6, x0, 7; BNE x20, x6, 584
  have hslInc : HasSlice (submission.image .opening) 618 [.ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x007#12] :=
    slice_of_chunk hasSlice_chunkRound3 63 (by decide) (by decide)
  have h10_ex := execute_linear_block (submission.image .opening) 618
    [.ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x007#12] s9 false hslInc h9_pc
    (by intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl)
    (by intro j hj; simp only [List.length_cons, List.length_nil] at hj; interval_cases j <;> rfl)
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = ([.ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x007#12] : List Instr).foldl execInstrBr s9 := ⟨_, rfl⟩
  rw [show ([.ADDI .x20 .x20 0x001#12, .ADDI .x6 .x0 0x007#12] : List Instr).length = 2 from rfl, ← hs10_def] at h10_ex
  have h10_pc : s10.pc = BitVec.ofNat 64 (0x1000 + 4 * 620) := by
    simp only [hs10_def, List.foldl, execInstrBr, setPC_pc', h9_pc, pc_add_four]
  have h10_mem : s10.mem = s9.mem := by simp only [hs10_def, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have h10_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x20 → s10.getReg r = s9.getReg r := by
    intro r h6 h20; simp only [hs10_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h6, h20, not_false_eq_true]
  have h10_x20 : s10.getReg .x20 = BitVec.ofNat 64 (k + 1) := by
    simp only [hs10_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, h9_reg .x20, h8_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h7_reg_s .x20 (by decide), hx20, signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq]
  have h10_x6 : s10.getReg .x6 = BitVec.ofNat 64 7 := by
    simp only [hs10_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have hf_bne : fetch (submission.image .opening) s10 = some (.base (.BNE .x20 .x6 0x1f70#13)) :=
    fetch_of_chunk hasSlice_chunkRound3 65 _ s10 (by decide) (by decide) h10_pc
  have h11_ex := execute_step_base (submission.image .opening) s10 false (.BNE .x20 .x6 0x1f70#13) hf_bne rfl rfl
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = execInstrBr s10 (.BNE .x20 .x6 0x1f70#13) := ⟨_, rfl⟩
  rw [← hs11_def] at h11_ex
  have h11_mem : s11.mem = s9.mem := by
    rw [hs11_def, execInstrBr_br_mem s10 _ (Or.inl ⟨.x20, .x6, 0x1f70#13, rfl⟩), h10_mem]
  have h11_reg : ∀ r : Reg, s11.getReg r = s10.getReg r := fun r => by
    rw [hs11_def, execInstrBr_br_getReg s10 _ r (Or.inl ⟨.x20, .x6, 0x1f70#13, rfl⟩)]
  refine ⟨s11, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs11_def]; simp only [execInstrBr, h10_x20, h10_x6, h10_pc]
    by_cases hdone : k + 1 = 7
    · simp only [hdone, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, setPC_pc', pc_add_four]
    · have hneq : (BitVec.ofNat 64 (k + 1) != BitVec.ofNat 64 7) = true := by
        rw [bne_iff_ne]; intro heq; have hv := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact hdone hv
      simp only [hdone, hneq, ↓reduceIte, setPC_pc', se13_seed_back, pc_seed_back]
  · rw [h11_reg, h10_x20]
  · rw [readDigest_congr s11 s9 _ (fun _ _ => by simp only [MachineState.getMem, h11_mem]), h9_seed]
  · intro r ⟨h5, h6, h7, h10, h11, h12, h13, h20⟩
    rw [h11_reg, h10_reg r h6 h20, h9_reg, h8_reg r h5 h7 h10 h11 h12 h13, h7_reg_s r h6]
  · intro w hC hS
    have h119 : s11.getMem w = s9.getMem w := by simp only [MachineState.getMem, h11_mem]
    rw [h119, h9_mem w hS, h7_mem_out w hC]
  · rw [show (37 : Nat) = 8 + (13 + (1 + (1 + (1 + (1 + (1 + (7 + (1 + (2 + 1))))))))) from rfl,
        execute_compose_pure h1, simulateQ_bind, execute_compose_pure h2_ex, simulateQ_bind,
        execute_compose_pure h3_ex, simulateQ_bind, execute_compose_pure h4_ex, simulateQ_bind,
        execute_compose_pure h5_ex, simulateQ_bind, execute_compose_pure h6_ex, simulateQ_bind,
        execute_compose_pure h7_ex, simulateQ_bind, execute_compose_pure h8_ex, simulateQ_bind,
        execute_add, simulateQ_bind, h9_sim, pure_bind]
    simp only [resume, ↓reduceIte]
    rw [simulateQ_bind, execute_compose_pure h10_ex, simulateQ_bind, h11_ex]
    simp only [pure_bind, simulateQ_pure, Execution.charge, instructionCycles, Nat.add_zero, Nat.zero_add]
    have hc : 8 + (13 + (1 + (1 + (1 + (1 + (1 + (7 + (COMPRESSION_CYCLES + (2 + 1))))))))) =
        36 + COMPRESSION_CYCLES := by omega
    rw [hc]

private theorem seed_loop {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (trFinal : Digest) :
    ∀ (rem : Nat), rem < 7 → ∀ (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 584) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x21 = BitVec.ofNat 64 scratchCompress →
      s.getReg .x20 = BitVec.ofNat 64 (6 - rem) →
      readDigest s (scratchState + offTR) = trFinal →
      (∀ i < 6 - rem, readDigest s (scratchState + offSeeds + 32 * i) = combine compress trFinal (querySeedTag i)) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 621) ∧
        (∀ i < 7, readDigest s' (scratchState + offSeeds + 32 * i) = combine compress trFinal (querySeedTag i)) ∧
        (∀ r : Reg, Om1SeedsPresReg r → s'.getReg r = s.getReg r) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + offSeeds ∨ scratchState + offSeeds + 32 * 7 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .opening) (37 * (rem + 1)) s false) =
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
      (by rw [h1_reg .x3 (by unfold Om1SeedsPresReg; decide), hx3])
      (by rw [h1_reg .x21 (by unfold Om1SeedsPresReg; decide), hx21]) h1_x20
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
    · rw [show 37 * (rem' + 1 + 1) = 37 + 37 * (rem' + 1) by ring,
          execute_add, simulateQ_bind, h1_ex, pure_bind]
      simp only [resume, ↓reduceIte]
      rw [simulateQ_bind, h2_ex]
      simp only [pure_bind, simulateQ_pure, Execution.charge]
      congr 1; congr 1
      · ring
      · omega

/-- Full `om1-seed` execution (`idx 583 → 621`): writes all 7 query seeds to `scratchState + offSeeds + 32 * m`. -/
theorem execute_om1_seeds {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (trFinal : Digest) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 583))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (htr : readDigest s (scratchState + offTR) = trFinal) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 621) ∧
      (∀ i < 7, readDigest s' (scratchState + offSeeds + 32 * i) = combine compress trFinal (querySeedTag i)) ∧
      (∀ r : Reg, Om1SeedsPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offSeeds ∨ scratchState + offSeeds + 32 * 7 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) om1SeedsSteps s false) =
        pure ⟨.unfinished, s', om1SeedsCycles, 7⟩ := by
  have hf : fetch (submission.image .opening) s = some (.base (.ADDI .x20 .x0 0x000#12)) :=
    fetch_of_chunk hasSlice_chunkRound3 28 _ s (by decide) (by decide) hpc
  have h0_ex := execute_step_base (submission.image .opening) s false (.ADDI .x20 .x0 0x000#12) hf rfl rfl
  obtain ⟨s0, hs0_def⟩ : ∃ s0, s0 = execInstrBr s (.ADDI .x20 .x0 0x000#12) := ⟨_, rfl⟩
  rw [← hs0_def] at h0_ex
  have h0_pc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 584) := by
    rw [hs0_def]; simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  have h0_mem : s0.mem = s.mem := by rw [hs0_def]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have h0_reg : ∀ r : Reg, r ≠ .x20 → s0.getReg r = s.getReg r := fun r hr => by
    rw [hs0_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have h0_x20 : s0.getReg .x20 = BitVec.ofNat 64 (6 - 6) := by
    rw [hs0_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  rcases seed_loop impl compress hcomp trFinal 6 (by omega) s0 h0_pc
    (by rw [h0_reg .x3 (by decide), hx3]) (by rw [h0_reg .x21 (by decide), hx21]) h0_x20
    (by rw [readDigest_congr s0 s _ (fun _ _ => by simp only [MachineState.getMem, h0_mem]), htr])
    (fun i hi => by omega) with
    ⟨s1, h1_pc, h1_sd, h1_reg, h1_mem, h1_ex⟩
  refine ⟨s1, h1_pc, h1_sd, ?_, ?_, ?_⟩
  · intro r hr; rw [h1_reg r hr, h0_reg r hr.2.2.2.2.2.2.2]
  · intro w hC hS; rw [h1_mem w hC hS]; simp only [MachineState.getMem, h0_mem]
  · rw [show om1SeedsSteps = 1 + 37 * (6 + 1) from rfl,
        execute_compose_pure h0_ex, simulateQ_bind, h1_ex]
    simp only [pure_bind, simulateQ_pure, Execution.charge, instructionCycles]
    have hc : 1 + (36 + COMPRESSION_CYCLES) * (6 + 1) = om1SeedsCycles := by unfold om1SeedsCycles; omega
    rw [hc]

end CommitGolfCandidate.OpeningSeeds
