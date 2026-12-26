import CommitGolfCandidate.CheckChunks
import CommitGolfCandidate.CheckBottom
import CommitGolfCandidate.OpeningSlices

/-!
# Mode 1 Check — BaseFold Query Verification Loop (`idx 527 → 871`)

Executes the `7 × 50 = 350` BaseFold query verification loop (`m = 0..6`, `sl = 0..49`),
checking `CanopyVCRSpec.verifyQuery` for every `t : Fin vcrNumQueries` against the
608-byte `BaseFoldQueryProof` at `qBase + bfQueryBytes * t.val`.

- If every query passes `verifyQuery`, reaches `pc = 871` (`CheckBottom.execute_check_bottom_loop`)
  with `x25 = qBase + bfQueryBytes * 350`, `oracleCalls = 6300` (`350 * 18`), and all state
  outside `scratchCompress` and `scratchState + 384..1152` preserved.
- If any query fails `verifyQuery`, halts at `907` with `Exit.failure`, `oracleCalls ≤ 6300`,
  and bounded cycles.
-/

set_option maxRecDepth 2048

namespace CommitGolfCandidate.CheckMode1Queries

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.Rv64Helpers CommitGolfCandidate.VcrMacrosExtra CommitGolfCandidate.VcrSubFull
open CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.CheckSlices CommitGolfCandidate.CheckChunks CommitGolfCandidate.CheckBottom

/-! ## 0. Kernel-Safe Helpers & Step/Cycle Bounds -/

private theorem check_dataBase_eq : dataBase (submission.image .check) = MEMORY_BYTES - 480 := by
  unfold dataBase
  have hlen : (submission.image .check).data.length = 480 := twiddleData_length
  rw [hlen]; rfl

private theorem hasSlice_split {image : Image} {base : Nat} (a b : List Instr)
    (h : HasSlice image base (a ++ b)) :
    HasSlice image base a ∧ HasSlice image (base + a.length) b :=
  ⟨hasSlice_extract h 0 (by simp) (by simp),
   hasSlice_extract h a.length (by simp) (by simp)⟩

private theorem setMem_mem_eq (st : MachineState) (a v w : Word) :
    (st.setMem a v).mem w = if w = a then v else st.mem w := by
  by_cases h : w = a
  · subst h; simp only [↓reduceIte]; exact getMem_setMem_eq' st w v
  · simp only [h, ↓reduceIte]; exact getMem_setMem_ne' st v h

private theorem word_toNat_ofNat_lt (a : Nat) (h : a < 2 ^ 64) :
    (BitVec.ofNat 64 a : Word).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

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

private theorem sim_fail_pad {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (prog : Image) (n1 n2 cy q : Nat) (s s' : MachineState)
    (h1 : simulateQ impl (execute prog n1 s false) = pure ⟨.failure, s', cy, q⟩)
    (hle : n1 ≤ n2) :
    simulateQ impl (execute prog n2 s false) = pure ⟨.failure, s', cy, q⟩ := by
  rw [show n2 = n1 + (n2 - n1) by omega]
  exact sim_execute_done_add impl prog n1 (n2 - n1) s s' .failure cy q (by decide) h1

private theorem climbCycles_le (idx depth : Nat) :
    climbCycles idx depth ≤ (28 + COMPRESSION_CYCLES) * depth + 1 := by
  induction depth generalizing idx with
  | zero => simp [climbCycles]
  | succ d ih =>
    simp only [climbCycles, climbLevelCycles]
    rw [Nat.mul_add, Nat.mul_one]
    have h1 := ih (idx / 2)
    split <;> omega

private theorem extractQuerySteps_le (qIdx : Nat) : extractQuerySteps qIdx ≤ 17 := by
  unfold extractQuerySteps; split <;> omega

/-- Per-query step upper bound (`528..870`, generous exact bound covering both pass & fail). -/
def checkM1OneQueryMaxSteps : Nat := 760 + 4 * bfFoldPairStepCount

/-- Per-query cycle upper bound (`528..870`). -/
def checkM1OneQueryMaxCycles : Nat := 742 + 18 * COMPRESSION_CYCLES + 4 * bfFoldPairStepCount

/-- Total step upper bound for all `350` BaseFold queries (`527..870`). -/
def checkM1QueriesMaxSteps : Nat := 7 + 350 * checkM1OneQueryMaxSteps

/-- Total cycle upper bound for all `350` BaseFold queries (`527..870`). -/
def checkM1QueriesMaxCycles : Nat := 7 + 350 * checkM1OneQueryMaxCycles

/-- Registers preserved across the entire query verification loop (`527..870`). -/
def CheckM1QueriesPresReg (r : Reg) : Prop :=
  r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧
  r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x20 ∧ r ≠ .x22 ∧ r ≠ .x25 ∧
  r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

/-- Memory/register preservation helper for `HasTwiddles` across `scratchCompress` / `scratchState` writes. -/
private theorem hasTwiddles_of_mem_eq (s s' : MachineState)
    (htw : HasTwiddles (submission.image .check) s)
    (hx2 : s'.getReg .x2 = s.getReg .x2)
    (hmem : ∀ w : Word, scratchState + 1152 ≤ w.toNat → s'.getMem w = s.getMem w) :
    HasTwiddles (submission.image .check) s' := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  refine ⟨by rw [hx2, htw.1], fun k hk => ?_⟩
  rw [← htw.2 k hk]
  exact hmem _ (by
    rw [word_toNat_ofNat_lt _ (by rw [check_dataBase_eq, hMB]; omega), check_dataBase_eq, hMB]
    unfold scratchState; omega)

private theorem bfpScratch_range (w : Word) (h : BfFoldPairScratch w) :
    scratchState + 384 ≤ w.toNat ∧ w.toNat < scratchState + 1152 := by
  rcases h with ⟨h1, h2⟩ | rfl | rfl | rfl | rfl | ⟨h1, h2⟩
  · unfold offTmpA at h1; unfold offTmpC at h2; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA; omega)]; unfold offSavedRA; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA2; omega)]; unfold offSavedRA2; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedL; omega)]; unfold offSavedL; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedR; omega)]; unfold offSavedR; omega
  · unfold offTmpE at h1 h2; omega

private theorem not_bfpScratch_of_lt_384 (w : Word) (h : w.toNat < scratchState + 384) :
    ¬ BfFoldPairScratch w := fun hsc => by have := (bfpScratch_range w hsc).1; omega

private theorem not_bfpScratch_of_ge_1152 (w : Word) (h : scratchState + 1152 ≤ w.toNat) :
    ¬ BfFoldPairScratch w := fun hsc => by have := (bfpScratch_range w hsc).2; omega

private theorem not_bfpScratch_of_between_512_768 (w : Word)
    (h1 : scratchState + 512 ≤ w.toNat) (h2 : w.toNat < scratchState + 768) :
    ¬ BfFoldPairScratch w := fun hsc => by
  rcases hsc with ⟨_, hb⟩ | rfl | rfl | rfl | rfl | ⟨ha, _⟩
  · unfold offTmpC at hb; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA; omega)] at h2; unfold offSavedRA at h2; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA2; omega)] at h2; unfold offSavedRA2 at h2; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedL; omega)] at h2; unfold offSavedL at h2; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedR; omega)] at h2; unfold offSavedR at h2; omega
  · unfold offTmpE at ha; omega

private theorem not_bfpScratch_saved_loop (off : Nat)
    (hlo : 808 ≤ off) (hhi : off ≤ 824) :
    ¬ BfFoldPairScratch (BitVec.ofNat 64 (scratchState + off)) := fun hsc => by
  have htn := word_toNat_ofNat_lt (scratchState + off) (by unfold scratchState; omega)
  rcases hsc with ⟨_, hb⟩ | h1 | h1 | h1 | h1 | ⟨ha, _⟩
  · rw [htn] at hb; unfold offTmpC at hb; omega
  · have ht := congrArg BitVec.toNat h1
    rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA; omega)] at ht; unfold offSavedRA at ht; omega
  · have ht := congrArg BitVec.toNat h1
    rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA2; omega)] at ht; unfold offSavedRA2 at ht; omega
  · have ht := congrArg BitVec.toNat h1
    rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedL; omega)] at ht; unfold offSavedL at ht; omega
  · have ht := congrArg BitVec.toNat h1
    rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedR; omega)] at ht; unfold offSavedR at ht; omega
  · rw [htn] at ha; unfold offTmpE at ha; omega

private theorem disjFromBfpScratch_of_lt_384 (addr : Nat) (h : addr + 32 ≤ scratchState + 384) :
    DisjFromBfpScratch addr := fun k hk =>
  not_bfpScratch_of_lt_384 _ (by
    rw [word_toNat_ofNat_lt _ (by unfold scratchState at *; omega)]; omega)

/-! ## 1. Reusable Block: 22-Instruction Pair Hash (`offQPairL, offQPairR → scratchCompress`) -/

private def pairEcallSetupInstrs : List Instr :=
  [.ADDI .x5 .x0 0x0#12, .ADDI .x10 .x21 0x0#12, .ADDI .x11 .x0 0x40#12,
   .ADDI .x12 .x21 0x0#12, .ADDI .x13 .x0 0x0#12]

private def pairHashInstrs : List Instr :=
  copyDigestInstrs .x3 .x21 0x420 0 ++ copyDigestInstrs .x3 .x21 0x440 0x20 ++
  pairEcallSetupInstrs ++ [.ECALL]

private theorem execute_pairHash {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (baseIdx : Nat) (L R : Digest) (s : MachineState)
    (hsl : HasSlice (submission.image .check) baseIdx pairHashInstrs)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hL : readDigest s (scratchState + offQPairL) = L)
    (hR : readDigest s (scratchState + offQPairR) = R) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 22)) ∧
      readDigest s' scratchCompress = combine compress L R ∧
      (∀ rg : Reg, rg ≠ .x5 → rg ≠ .x6 → rg ≠ .x10 → rg ≠ .x11 → rg ≠ .x12 → rg ≠ .x13 →
        s'.getReg rg = s.getReg rg) ∧
      (∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .check) 22 s false) =
        pure ⟨.unfinished, s', 21 + COMPRESSION_CYCLES, 1⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hsl_split : HasSlice (submission.image .check) baseIdx (copyDigestInstrs .x3 .x21 0x420 0) ∧
      HasSlice (submission.image .check) (baseIdx + 8) (copyDigestInstrs .x3 .x21 0x440 0x20) ∧
      HasSlice (submission.image .check) (baseIdx + 16) pairEcallSetupInstrs ∧
      HasSlice (submission.image .check) (baseIdx + 21) [.ECALL] := by
    unfold pairHashInstrs at hsl
    rw [List.append_assoc, List.append_assoc] at hsl
    have ⟨h1, hr1⟩ := hasSlice_split (copyDigestInstrs .x3 .x21 0x420 0) _ hsl
    rw [show (copyDigestInstrs .x3 .x21 0x420 0).length = 8 from rfl] at hr1
    have ⟨h2, hr2⟩ := hasSlice_split (copyDigestInstrs .x3 .x21 0x440 0x20) _ hr1
    rw [show baseIdx + 8 + (copyDigestInstrs .x3 .x21 0x440 0x20).length = baseIdx + 16 by rfl] at hr2
    have ⟨h3, h4⟩ := hasSlice_split pairEcallSetupInstrs [.ECALL] hr2
    rw [show baseIdx + 16 + pairEcallSetupInstrs.length = baseIdx + 21 by rfl] at h4
    exact ⟨h1, h2, h3, h4⟩
  rcases hsl_split with ⟨hsl1, hsl2, hsl3, hsl4⟩
  -- 1. copy L -> scratchCompress + 0 (8 steps)
  rcases execute_copyDigest_post (submission.image .check) baseIdx .x3 .x21 0x420 0
    scratchState scratchCompress s hsl1 hpc hx3 hx21 (by decide) (by decide)
    (by omega) (by omega) (by unfold scratchState; omega) (by unfold scratchCompress; omega)
    (by omega) (by omega) (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchCompress; omega)
    (Or.inr (Or.inl (by unfold scratchCompress scratchState; omega))) with
    ⟨s1, hs1_pc, hs1_L, hs1_reg, hs1_mem, hs1_ex⟩
  have hs1_L' : readDigest s1 scratchCompress = L := by
    rw [show scratchCompress = scratchCompress + 0 by omega, hs1_L]; exact hL
  -- 2. copy R -> scratchCompress + 32 (8 steps)
  rcases execute_copyDigest_post (submission.image .check) (baseIdx + 8) .x3 .x21 0x440 0x20
    scratchState scratchCompress s1 hsl2 hs1_pc
    (by rw [hs1_reg .x3 (by decide), hx3]) (by rw [hs1_reg .x21 (by decide), hx21])
    (by decide) (by decide)
    (by omega) (by omega) (by unfold scratchState; omega) (by unfold scratchCompress; omega)
    (by omega) (by omega) (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchCompress; omega)
    (Or.inr (Or.inl (by unfold scratchCompress scratchState; omega))) with
    ⟨s2, hs2_pc, hs2_R, hs2_reg, hs2_mem, hs2_ex⟩
  have hs2_pc' : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 16)) := by
    rw [hs2_pc, show baseIdx + 8 + 8 = baseIdx + 16 by omega]
  have hs2_L' : readDigest s2 scratchCompress = L := by
    rw [readDigest_congr s2 s1 _ (fun k hk => hs2_mem _ (by
      left; rw [word_toNat_ofNat_lt _ (by unfold scratchCompress; omega)]; omega)), hs1_L']
  have hs2_R' : readDigest s2 (scratchCompress + 32) = R := by
    rw [show scratchCompress + 32 = scratchCompress + 0x20 by omega, hs2_R,
        readDigest_congr s1 s _ (fun k hk => hs1_mem _ (by
          right; rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]
          unfold scratchCompress scratchState; omega))]; exact hR
  -- 3. pairEcallSetupInstrs (5 steps)
  have h3 := execute_linear_block (submission.image .check) (baseIdx + 16) pairEcallSetupInstrs s2 false hsl3 hs2_pc'
    (by intro ins h; simp only [pairEcallSetupInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [pairEcallSetupInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = pairEcallSetupInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
  rw [show pairEcallSetupInstrs.length = 5 from rfl, ← hs3_def] at h3
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 21)) := by
    simp only [hs3_def, pairEcallSetupInstrs, List.foldl, execInstrBr, setPC_pc', hs2_pc', pc_add_four]
  have hs3_mem : s3.mem = s2.mem := by
    simp only [hs3_def, pairEcallSetupInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs3_reg : ∀ rg : Reg, rg ≠ .x5 → rg ≠ .x10 → rg ≠ .x11 → rg ≠ .x12 → rg ≠ .x13 →
      s3.getReg rg = s2.getReg rg := fun rg h5 h10 h11 h12 h13 => by
    simp only [hs3_def, pairEcallSetupInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h5, h10, h11, h12, h13, not_false_eq_true]
  have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs2_reg .x21 (by decide), hs1_reg .x21 (by decide), hx21]
  have hs3_x5 : s3.getReg .x5 = 0 := by
    simp only [hs3_def, pairEcallSetupInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 scratchCompress := by
    simp only [hs3_def, pairEcallSetupInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x21,
      signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hs3_x11 : s3.getReg .x11 = 64 := by
    simp only [hs3_def, pairEcallSetupInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have hs3_x12 : s3.getReg .x12 = BitVec.ofNat 64 scratchCompress := by
    simp only [hs3_def, pairEcallSetupInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x21,
      signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hs3_x13 : s3.getReg .x13 = 0 := by
    simp only [hs3_def, pairEcallSetupInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  -- 4. ECALL compress (1 step)
  have hf_ec : fetch (submission.image .check) s3 = some (.base .ECALL) :=
    fetch_of_hasSlice hsl4 s3 0 (by decide) (by simpa [Nat.add_zero] using hs3_pc)
  have h4_raw := execute_step_compress (submission.image .check) s3 false scratchCompress scratchCompress
    hf_ec hs3_x5 hs3_x10 hs3_x11 hs3_x12 hs3_x13
    (by unfold scratchCompress; omega) (by rw [hMB]; unfold scratchCompress; omega)
    (by unfold scratchCompress; omega) (by rw [hMB]; unfold scratchCompress; omega)
  have h64 : readBuffer s3 scratchCompress 64 = (R ++ L : BitVec COMPRESSION_INPUT_LENGTH) := by
    rw [readBuffer_64_eq_readDigest s3 scratchCompress (by unfold scratchCompress; omega),
        readDigest_congr s3 s2 _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem]),
        readDigest_congr s3 s2 _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem]),
        hs2_L', hs2_R']
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = (setDigestWords s3 scratchCompress (combine compress L R)).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 22))) := ⟨_, rfl⟩
  have h4_sim : simulateQ impl (execute (submission.image .check) 1 s3 false) =
      pure ⟨.unfinished, s4, COMPRESSION_CYCLES, 1⟩ := by
    have hans : compress (readBuffer s3 scratchCompress 64) = combine compress L R := by rw [h64]; rfl
    rw [h4_raw, simulateQ_bind, simulateQ_spec_query, hcomp (readBuffer s3 scratchCompress 64),
        pure_bind, simulateQ_pure]
    dsimp only [COMPRESSION_OUTPUT_LENGTH]
    rw [hans, writeBits_256_eq_setDigestWords s3 scratchCompress _ (by unfold scratchCompress; omega),
        hs3_pc, pc_add_four, show baseIdx + 21 + 1 = baseIdx + 22 by omega, ← hs4_def]
  refine ⟨s4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs4_def]; simp only [setPC_pc']
  · rw [hs4_def]
    rw [readDigest_congr _ _ _ (fun _ _ => getMem_setPC' _ _ _)]
    exact readDigest_setDigestWords_eq s3 scratchCompress _ (by unfold scratchCompress; omega)
  · intro rg h5 h6 h10 h11 h12 h13
    rw [hs4_def, getReg_setPC', setDigestWords_getReg, hs3_reg rg h5 h10 h11 h12 h13,
        hs2_reg rg h6, hs1_reg rg h6]
  · intro w hw
    rw [hs4_def, getMem_setPC', setDigestWords_getMem_outside _ _ _ _ (fun j hj heq => by
      rw [heq, word_toNat_ofNat_lt _ (by unfold scratchCompress; omega)] at hw; omega)]
    change s3.mem w = s.getMem w
    rw [hs3_mem, show s2.mem w = s2.getMem w from rfl,
        hs2_mem w (by rcases hw with h | h; left; omega; right; omega),
        hs1_mem w (by rcases hw with h | h; left; omega; right; omega)]
  · have h02 := exec_comp_pure (submission.image .check) 8 8 16 8 8 16 s s1 s2 .unfinished hs1_ex hs2_ex rfl rfl
    have h03 := exec_comp_pure (submission.image .check) 16 5 21 16 5 21 s s2 s3 .unfinished h02 h3 rfl rfl
    exact sim_comp_ps impl (submission.image .check) 21 1 22 21 COMPRESSION_CYCLES (21 + COMPRESSION_CYCLES) 1
      s s3 s4 .unfinished h03 h4_sim rfl rfl

/-! ## 2. Reusable Block: 37-Instruction `placePair` (`597..633`, `681..717`, `765..801`) -/

private def placePairPartA (maskImm : BitVec 12) : List Instr :=
  [.LD .x6 .x3 0x338#12, .ANDI .x6 .x6 maskImm, .BEQ .x6 .x0 0x48#13] ++
  copyDigestInstrs .x25 .x3 0 0x420 ++ copyDigestInstrs .x3 .x3 0x400 0x440 ++
  [.JAL .x0 0x44#21]

private def placePairPartB : List Instr :=
  copyDigestInstrs .x3 .x3 0x400 0x420 ++ copyDigestInstrs .x25 .x3 0 0x440 ++
  [.ADDI .x25 .x25 0x20#12]

private theorem execute_placePair (ppIdx maskBit q pPtr : Nat) (isUpper : Bool) (v coset : Digest)
    (s : MachineState)
    (hmaskLt : maskBit < 2048) (hq : q < 32)
    (hbit : ((BitVec.ofNat 64 q &&& BitVec.ofNat 64 maskBit) != (0#64 : Word)) = isUpper)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 1152 ≤ pPtr) (hpHi : pPtr + 32 ≤ MEMORY_BYTES)
    (hslA : HasSlice (submission.image .check) ppIdx (placePairPartA (BitVec.ofNat 12 maskBit)))
    (hslB : HasSlice (submission.image .check) (ppIdx + 20) placePairPartB)
    (hbr1 : BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 2)) + signExtend13 0x48#13 =
            BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 20)))
    (hbr2 : BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 19)) + signExtend21 0x44#21 =
            BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 36)))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * ppIdx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hqM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q)
    (hvM : readDigest s (scratchState + offQVal) = v)
    (hcosM : readDigest s pPtr = coset) :
    let steps := if isUpper then 21 else 20
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 37)) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) ∧
      readDigest s' (scratchState + offQPairL) = (placePair v coset isUpper).1 ∧
      readDigest s' (scratchState + offQPairR) = (placePair v coset isUpper).2 ∧
      (∀ rg : Reg, rg ≠ .x6 → rg ≠ .x25 → s'.getReg rg = s.getReg rg) ∧
      (∀ w : Word, (w.toNat < scratchState + offQPairL ∨ scratchState + offQPairR + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .check) steps s false = pure ⟨.unfinished, s', steps, 0⟩ := by
  dsimp only
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- Split hslA and hslB
  have hA_split :
      HasSlice (submission.image .check) ppIdx [.LD .x6 .x3 0x338#12, .ANDI .x6 .x6 (BitVec.ofNat 12 maskBit)] ∧
      HasSlice (submission.image .check) (ppIdx + 2) [.BEQ .x6 .x0 0x48#13] ∧
      HasSlice (submission.image .check) (ppIdx + 3) (copyDigestInstrs .x25 .x3 0 0x420) ∧
      HasSlice (submission.image .check) (ppIdx + 11) (copyDigestInstrs .x3 .x3 0x400 0x440) ∧
      HasSlice (submission.image .check) (ppIdx + 19) [.JAL .x0 0x44#21] := by
    unfold placePairPartA at hslA
    rw [show ([.LD .x6 .x3 0x338#12, .ANDI .x6 .x6 (BitVec.ofNat 12 maskBit), .BEQ .x6 .x0 0x48#13] : List Instr) =
        [.LD .x6 .x3 0x338#12, .ANDI .x6 .x6 (BitVec.ofNat 12 maskBit)] ++ [.BEQ .x6 .x0 0x48#13] from rfl] at hslA
    rw [List.append_assoc, List.append_assoc, List.append_assoc] at hslA
    have ⟨h1, hr1⟩ := hasSlice_split [.LD .x6 .x3 0x338#12, .ANDI .x6 .x6 (BitVec.ofNat 12 maskBit)] _ hslA
    rw [show ([.LD .x6 .x3 0x338#12, .ANDI .x6 .x6 (BitVec.ofNat 12 maskBit)] : List Instr).length = 2 from rfl] at hr1
    have ⟨h2, hr2⟩ := hasSlice_split [.BEQ .x6 .x0 0x48#13] _ hr1
    rw [show ppIdx + 2 + ([.BEQ .x6 .x0 0x48#13] : List Instr).length = ppIdx + 3 by rfl] at hr2
    have ⟨h3, hr3⟩ := hasSlice_split (copyDigestInstrs .x25 .x3 0 0x420) _ hr2
    rw [show ppIdx + 3 + (copyDigestInstrs .x25 .x3 0 0x420).length = ppIdx + 11 by rfl] at hr3
    have ⟨h4, h5⟩ := hasSlice_split (copyDigestInstrs .x3 .x3 0x400 0x440) [.JAL .x0 0x44#21] hr3
    rw [show ppIdx + 11 + (copyDigestInstrs .x3 .x3 0x400 0x440).length = ppIdx + 19 by rfl] at h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hB_split :
      HasSlice (submission.image .check) (ppIdx + 20) (copyDigestInstrs .x3 .x3 0x400 0x420) ∧
      HasSlice (submission.image .check) (ppIdx + 28) (copyDigestInstrs .x25 .x3 0 0x440) ∧
      HasSlice (submission.image .check) (ppIdx + 36) [.ADDI .x25 .x25 0x20#12] := by
    unfold placePairPartB at hslB
    rw [List.append_assoc] at hslB
    have ⟨h1, hr1⟩ := hasSlice_split (copyDigestInstrs .x3 .x3 0x400 0x420) _ hslB
    rw [show ppIdx + 20 + (copyDigestInstrs .x3 .x3 0x400 0x420).length = ppIdx + 28 by rfl] at hr1
    have ⟨h2, h3⟩ := hasSlice_split (copyDigestInstrs .x25 .x3 0 0x440) [.ADDI .x25 .x25 0x20#12] hr1
    rw [show ppIdx + 28 + (copyDigestInstrs .x25 .x3 0 0x440).length = ppIdx + 36 by rfl] at h3
    exact ⟨h1, h2, h3⟩
  rcases hA_split with ⟨hA0, hA_beq, hA_cp1, hA_cp2, hA_jal⟩
  rcases hB_split with ⟨hB_cp1, hB_cp2, hB_add⟩
  -- Execute LD x6, ANDI x6 (2 steps)
  have hpre := execute_linear_block (submission.image .check) ppIdx
    [.LD .x6 .x3 0x338#12, .ANDI .x6 .x6 (BitVec.ofNat 12 maskBit)] s false hA0 hpc
    (by intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl)
    (by intro k hk; simp only [List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
            hx3, signExtend12_ofNat_lt 0x338 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x338 (by unfold scratchState; omega)
            (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = ([.LD .x6 .x3 0x338#12, .ANDI .x6 .x6 (BitVec.ofNat 12 maskBit)] : List Instr).foldl execInstrBr s := ⟨_, rfl⟩
  rw [show ([.LD .x6 .x3 0x338#12, .ANDI .x6 .x6 (BitVec.ofNat 12 maskBit)] : List Instr).length = 2 from rfl, ← hs1_def] at hpre
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 2)) := by
    simp only [hs1_def, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by simp only [hs1_def, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ rg : Reg, rg ≠ .x6 → s1.getReg rg = s.getReg rg := fun rg h6 => by
    simp only [hs1_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h6, not_false_eq_true]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 q &&& BitVec.ofNat 64 maskBit := by
    have hqm : s.mem (BitVec.ofNat 64 (scratchState + 0x338)) = BitVec.ofNat 64 q := hqM
    simp only [hs1_def, List.foldl, execInstrBr, MachineState.getMem, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x338 (by omega),
      signExtend12_ofNat_lt maskBit hmaskLt, add_ofNat_eq, hqm]
  -- Execute BEQ x6 x0 +0x48 (1 step)
  have hf_beq : fetch (submission.image .check) s1 = some (.base (.BEQ .x6 .x0 0x48#13)) :=
    fetch_of_hasSlice hA_beq s1 0 (by decide) (by simpa [Nat.add_zero] using hs1_pc)
  have hbeq := execute_step_base (submission.image .check) s1 false (.BEQ .x6 .x0 0x48#13) hf_beq rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BEQ .x6 .x0 0x48#13) := ⟨_, rfl⟩
  rw [← hs2_def] at hbeq
  have hs2_mem : s2.mem = s.mem := by
    rw [hs2_def]; dsimp only [execInstrBr]; split <;> rw [setPC_mem', hs1_mem]
  have hs2_reg : ∀ rg : Reg, rg ≠ .x6 → s2.getReg rg = s.getReg rg := fun rg h6 => by
    rw [hs2_def]; dsimp only [execInstrBr]; split <;> rw [getReg_setPC', hs1_reg rg h6]
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs2_reg .x3 (by decide), hx3]
  have hs2_x25 : s2.getReg .x25 = BitVec.ofNat 64 pPtr := by rw [hs2_reg .x25 (by decide), hx25]
  have h02 := exec_comp_pure (submission.image .check) 2 1 3 2 1 3 s s1 s2 .unfinished hpre hbeq rfl rfl
  -- Helper for final ADDI x25 x25 32 at ppIdx + 36
  have run_tail : ∀ (st : MachineState),
      st.pc = BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 36)) →
      st.getReg .x25 = BitVec.ofNat 64 pPtr →
      ∃ sf, sf.pc = BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 37)) ∧
        sf.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) ∧
        (∀ rg : Reg, rg ≠ .x25 → sf.getReg rg = st.getReg rg) ∧
        sf.mem = st.mem ∧
        execute (submission.image .check) 1 st false = pure ⟨.unfinished, sf, 1, 0⟩ := fun st hst_pc hst_x25 => by
    have hf := fetch_of_hasSlice hB_add st 0 (by decide) (by simpa [Nat.add_zero] using hst_pc)
    have hx := execute_step_base (submission.image .check) st false (.ADDI .x25 .x25 0x20#12) hf rfl rfl
    refine ⟨execInstrBr st (.ADDI .x25 .x25 0x20#12), ?_, ?_, ?_, ?_, hx⟩
    · simp only [execInstrBr, setPC_pc', hst_pc, pc_add_four]
    · simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
        hst_x25, signExtend12_ofNat_lt 0x20 (by omega), add_ofNat_eq]
    · intro rg h25; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h25]
    · simp only [execInstrBr, setPC_mem', setReg_mem']
  -- Branch on isUpper
  cases isUpper with
  | true =>
    have hneq0 : ((BitVec.ofNat 64 q &&& BitVec.ofNat 64 maskBit) == (0#64 : Word)) = false := by
      simpa only [bne, Bool.not_eq_true'] using hbit
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 3)) := by
      rw [hs2_def]; simp only [execInstrBr, hs1_x6, getReg_x0', hneq0, Bool.false_eq_true,
        ↓reduceIte, setPC_pc', hs1_pc, pc_add_four]
    -- copy coset (x25) -> offQPairL (0x420)
    rcases execute_copyDigest_post (submission.image .check) (ppIdx + 3) .x25 .x3 0 0x420 pPtr scratchState s2
      hA_cp1 hs2_pc hs2_x25 hs2_x3 (by decide) (by decide) (by omega) (by omega)
      (by omega) (by unfold scratchState; omega) (by omega) (by omega)
      (by omega) (by rw [hMB]; unfold scratchState; omega)
      (Or.inr (Or.inl (by unfold scratchState at *; omega))) with
      ⟨s3, hs3_pc, hs3_L, hs3_reg, hs3_mem, hs3_ex⟩
    have hs3_pc' : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 11)) := by
      rw [hs3_pc, show ppIdx + 3 + 8 = ppIdx + 11 by omega]
    -- copy v (0x400) -> offQPairR (0x440)
    rcases execute_copyDigest_post (submission.image .check) (ppIdx + 11) .x3 .x3 0x400 0x440 scratchState scratchState s3
      hA_cp2 hs3_pc' (by rw [hs3_reg .x3 (by decide), hs2_x3]) (by rw [hs3_reg .x3 (by decide), hs2_x3])
      (by decide) (by decide) (by omega) (by omega)
      (by unfold scratchState; omega) (by unfold scratchState; omega) (by omega) (by omega)
      (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
      (Or.inl (by unfold scratchState; omega)) with
      ⟨s4, hs4_pc, hs4_R, hs4_reg, hs4_mem, hs4_ex⟩
    have hs4_pc' : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 19)) := by
      rw [hs4_pc, show ppIdx + 11 + 8 = ppIdx + 19 by omega]
    -- JAL x0 +0x44 -> ppIdx + 36
    have hf_jal := fetch_of_hasSlice hA_jal s4 0 (by decide) (by simpa [Nat.add_zero] using hs4_pc')
    have hjal := execute_step_base (submission.image .check) s4 false (.JAL .x0 0x44#21) hf_jal rfl rfl
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = execInstrBr s4 (.JAL .x0 0x44#21) := ⟨_, rfl⟩
    rw [← hs5_def] at hjal
    have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 36)) := by
      rw [hs5_def]; simp only [execInstrBr, setPC_pc', hs4_pc', hbr2]
    have hs5_mem : s5.mem = s4.mem := by rw [hs5_def]; simp only [execInstrBr, setPC_mem', setReg_mem']
    have hs5_reg : ∀ rg : Reg, s5.getReg rg = s4.getReg rg := fun rg => by
      rw [hs5_def]; simp only [execInstrBr, getReg_setPC']
      by_cases h0 : rg = .x0
      · subst h0; simp only [getReg_x0']
      · exact getReg_setReg_ne' _ _ h0
    rcases run_tail s5 hs5_pc (by rw [hs5_reg, hs4_reg .x25 (by decide), hs3_reg .x25 (by decide), hs2_x25]) with
      ⟨s6, hs6_pc, hs6_x25, hs6_reg, hs6_mem, hs6_ex⟩
    refine ⟨s6, hs6_pc, hs6_x25, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [placePair, ↓reduceIte]
      change readDigest s6 (scratchState + 0x420) = coset
      rw [readDigest_congr s6 s3 _ (fun k hk => by
        change s6.mem _ = s3.getMem _
        rw [hs6_mem, hs5_mem, show s4.mem _ = s4.getMem _ from rfl,
            hs4_mem _ (by left; rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)]),
          hs3_L, readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]
      simpa only [Nat.add_zero] using hcosM
    · simp only [placePair, ↓reduceIte]
      change readDigest s6 (scratchState + 0x440) = v
      rw [readDigest_congr s6 s4 _ (fun _ _ => by simp only [MachineState.getMem, hs6_mem, hs5_mem]), hs4_R,
          readDigest_congr s3 s _ (fun k hk => by
            rw [hs3_mem _ (by left; rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)]
            simp only [MachineState.getMem, hs2_mem])]; exact hvM
    · intro rg h6 h25
      rw [hs6_reg rg h25, hs5_reg, hs4_reg rg h6, hs3_reg rg h6, hs2_reg rg h6]
    · intro w hw
      change s6.mem w = s.getMem w
      rw [hs6_mem, hs5_mem, show s4.mem w = s4.getMem w from rfl,
          hs4_mem w (by unfold offQPairL offQPairR at hw; omega),
          hs3_mem w (by unfold offQPairL offQPairR at hw; omega)]
      simp only [MachineState.getMem, hs2_mem]
    · simp only [↓reduceIte]
      have h03 := exec_comp_pure (submission.image .check) 3 8 11 3 8 11 s s2 s3 .unfinished h02 hs3_ex rfl rfl
      have h04 := exec_comp_pure (submission.image .check) 11 8 19 11 8 19 s s3 s4 .unfinished h03 hs4_ex rfl rfl
      have h46 := exec_comp_pure (submission.image .check) 1 1 2 1 1 2 s4 s5 s6 .unfinished hjal hs6_ex rfl rfl
      exact exec_comp_pure (submission.image .check) 19 2 21 19 2 21 s s4 s6 .unfinished h04 h46 rfl rfl
  | false =>
    have heq0 : ((BitVec.ofNat 64 q &&& BitVec.ofNat 64 maskBit) == (0#64 : Word)) = true := by
      simpa only [bne, Bool.not_eq_false'] using hbit
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 20)) := by
      rw [hs2_def]; simp only [execInstrBr, hs1_x6, getReg_x0', heq0, ↓reduceIte, setPC_pc', hs1_pc, hbr1]
    -- copy v (0x400) -> offQPairL (0x420)
    rcases execute_copyDigest_post (submission.image .check) (ppIdx + 20) .x3 .x3 0x400 0x420 scratchState scratchState s2
      hB_cp1 hs2_pc hs2_x3 hs2_x3 (by decide) (by decide) (by omega) (by omega)
      (by unfold scratchState; omega) (by unfold scratchState; omega) (by omega) (by omega)
      (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
      (Or.inl (by unfold scratchState; omega)) with
      ⟨s3, hs3_pc, hs3_L, hs3_reg, hs3_mem, hs3_ex⟩
    have hs3_pc' : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 28)) := by
      rw [hs3_pc, show ppIdx + 20 + 8 = ppIdx + 28 by omega]
    -- copy coset (x25) -> offQPairR (0x440)
    rcases execute_copyDigest_post (submission.image .check) (ppIdx + 28) .x25 .x3 0 0x440 pPtr scratchState s3
      hB_cp2 hs3_pc' (by rw [hs3_reg .x25 (by decide), hs2_x25]) (by rw [hs3_reg .x3 (by decide), hs2_x3])
      (by decide) (by decide) (by omega) (by omega)
      (by omega) (by unfold scratchState; omega) (by omega) (by omega)
      (by omega) (by rw [hMB]; unfold scratchState; omega)
      (Or.inr (Or.inl (by unfold scratchState at *; omega))) with
      ⟨s4, hs4_pc, hs4_R, hs4_reg, hs4_mem, hs4_ex⟩
    have hs4_pc' : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (ppIdx + 36)) := by
      rw [hs4_pc, show ppIdx + 28 + 8 = ppIdx + 36 by omega]
    rcases run_tail s4 hs4_pc' (by rw [hs4_reg .x25 (by decide), hs3_reg .x25 (by decide), hs2_x25]) with
      ⟨s5, hs5_pc, hs5_x25, hs5_reg, hs5_mem, hs5_ex⟩
    refine ⟨s5, hs5_pc, hs5_x25, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [placePair, Bool.false_eq_true, ↓reduceIte]
      change readDigest s5 (scratchState + 0x420) = v
      rw [readDigest_congr s5 s3 _ (fun k hk => by
        change s5.mem _ = s3.getMem _
        rw [hs5_mem, show s4.mem _ = s4.getMem _ from rfl,
            hs4_mem _ (by left; rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)]),
          hs3_L, readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]; exact hvM
    · simp only [placePair, Bool.false_eq_true, ↓reduceIte]
      change readDigest s5 (scratchState + 0x440) = coset
      rw [readDigest_congr s5 s4 _ (fun _ _ => by simp only [MachineState.getMem, hs5_mem]), hs4_R,
          readDigest_congr s3 s _ (fun k hk => by
            rw [hs3_mem _ (by right; rw [word_toNat_ofNat_lt _ (by rw [hMB] at hpHi; omega)]; omega)]
            simp only [MachineState.getMem, hs2_mem])]
      simpa only [Nat.add_zero] using hcosM
    · intro rg h6 h25
      rw [hs5_reg rg h25, hs4_reg rg h6, hs3_reg rg h6, hs2_reg rg h6]
    · intro w hw
      change s5.mem w = s.getMem w
      rw [hs5_mem, show s4.mem w = s4.getMem w from rfl,
          hs4_mem w (by unfold offQPairL offQPairR at hw; omega),
          hs3_mem w (by unfold offQPairL offQPairR at hw; omega)]
      simp only [MachineState.getMem, hs2_mem]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h03 := exec_comp_pure (submission.image .check) 3 8 11 3 8 11 s s2 s3 .unfinished h02 hs3_ex rfl rfl
      have h04 := exec_comp_pure (submission.image .check) 11 8 19 11 8 19 s s3 s4 .unfinished h03 hs4_ex rfl rfl
      exact exec_comp_pure (submission.image .check) 19 1 20 19 1 20 s s4 s5 .unfinished h04 hs5_ex rfl rfl

/-! ## 3. Shared Level Verifier (`climb + cmp + bfFoldPair`) for Levels `j = 0, 1, 2, 3` -/

private theorem execute_level_core {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (j qj rtOff rOff cmpIdx foldSetupLen jalFoldIdx pPtr fuel : Nat)
    (cmpImms : Fin 4 → BitVec 13) (foldSetupInstrs : List Instr) (jalFoldImm : BitVec 21)
    (L R rtJ rJ : Digest) (s : MachineState)
    (hj : j < 4) (hqj : qj < bfCodeLen (j + 1))
    (hrtOff : rtOff % 8 = 0 ∧ rtOff + 32 ≤ offTmpA)
    (hrOff : rOff % 8 = 0 ∧ rOff + 32 ≤ offTmpA)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 1152 ≤ pPtr)
    (hpHi : pPtr + 32 * (5 - j) ≤ MEMORY_BYTES)
    (hjalC : cmpIdx + (12 + foldSetupLen) = jalFoldIdx)
    (hjalB : jalFoldIdx < 1000)
    (hcmpSl : HasSlice (submission.image .check) cmpIdx (cmpDigestInstrs .x21 .x3 0 rtOff cmpImms))
    (hcmpImms : ∀ k : Fin 4,
      BitVec.ofNat 64 (0x1000 + 4 * (cmpIdx + 3 * k.val + 2)) + signExtend13 (cmpImms k) =
        BitVec.ofNat 64 (0x1000 + 4 * 907))
    (hfoldSl : HasSlice (submission.image .check) (cmpIdx + 12) foldSetupInstrs)
    (hfoldLen : foldSetupInstrs.length = foldSetupLen)
    (hfoldLin : ∀ ins ∈ foldSetupInstrs, IsLinearOneCycle ins = true)
    (hfoldValid : ∀ (st : MachineState),
      st.pc = BitVec.ofNat 64 (0x1000 + 4 * (cmpIdx + 12)) →
      st.getReg .x3 = BitVec.ofNat 64 scratchState →
      st.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = s.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) →
      (∀ k (hk : k < foldSetupInstrs.length), memoryArgumentsValid ((foldSetupInstrs.take k).foldl execInstrBr st) (foldSetupInstrs[k]'hk) = true) ∧
      let sf := foldSetupInstrs.foldl execInstrBr st
      sf.pc = BitVec.ofNat 64 (0x1000 + 4 * jalFoldIdx) ∧
      sf.mem = st.mem ∧
      sf.getReg .x3 = BitVec.ofNat 64 scratchState ∧
      sf.getReg .x10 = BitVec.ofNat 64 (scratchState + offQPairL) ∧
      sf.getReg .x11 = BitVec.ofNat 64 (scratchState + offQPairR) ∧
      sf.getReg .x12 = BitVec.ofNat 64 (scratchState + rOff) ∧
      sf.getReg .x13 = BitVec.ofNat 64 (scratchState + offQVal) ∧
      sf.getReg .x20 = BitVec.ofNat 64 ((512 - 16 * bfCodeLen (j + 1)) + 8 * qj) ∧
      (∀ rg : Reg, rg ≠ .x10 → rg ≠ .x11 → rg ≠ .x12 → rg ≠ .x13 → rg ≠ .x20 → sf.getReg rg = st.getReg rg))
    (hjalFSl : HasSlice (submission.image .check) jalFoldIdx [.JAL .x1 jalFoldImm])
    (hjalFTgt : BitVec.ofNat 64 (0x1000 + 4 * jalFoldIdx) + signExtend21 jalFoldImm =
      BitVec.ofNat 64 (0x1000 + 4 * (931 + 210)))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 1299))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * cmpIdx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 qj)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (5 - j))
    (hcur : readDigest s scratchCompress = combine compress L R)
    (hLM : readDigest s (scratchState + offQPairL) = L)
    (hRM : readDigest s (scratchState + offQPairR) = R)
    (hrtM : readDigest s (scratchState + rtOff) = rtJ)
    (hrM : readDigest s (scratchState + rOff) = rJ)
    (htw : HasTwiddles (submission.image .check) s) :
    let sibs := (List.range (5 - j)).map fun d => readDigest s (pPtr + 32 * d)
    (climbPath compress (combine compress L R) qj sibs = rtJ →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (jalFoldIdx + 1)) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 32 * (5 - j)) ∧
        readDigest s' (scratchState + offQVal) = (bfFoldPair j qj (digestToGF L) (digestToGF R) (digestToGF rJ)).bits ∧
        HasTwiddles (submission.image .check) s' ∧
        (∀ rg : Reg, CheckM1QueriesPresReg rg → s'.getReg rg = s.getReg rg) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        (∀ w : Word, scratchState + 512 ≤ w.toNat → w.toNat < scratchState + 768 → s'.getMem w = s.getMem w) ∧
        (∀ off, 808 ≤ off → off ≤ 824 →
          s'.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getMem (BitVec.ofNat 64 (scratchState + off))) ∧
        simulateQ impl (execute (submission.image .check)
          (climbSteps qj (5 - j) + 12 + foldSetupLen + 1 + bfFoldPairStepCount) s false) =
          pure ⟨.unfinished, s',
            climbCycles qj (5 - j) + 12 + foldSetupLen + 1 + bfFoldPairStepCount, 5 - j⟩) ∧
    (climbPath compress (combine compress L R) qj sibs ≠ rtJ →
      ∃ s' cy, cy ≤ climbCycles qj (5 - j) + 15 ∧
        simulateQ impl (execute (submission.image .check)
          (climbSteps qj (5 - j) + 15 + fuel) s false) =
          pure ⟨.failure, s', cy, 5 - j⟩) := by
  dsimp only
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 1. climbProof (1299 -> cmpIdx)
  rcases sim_execute_climb_x20 impl compress hcomp scratchCompress pPtr qj (5 - j) cmpIdx s
    (by omega) (by omega) (by unfold bfCodeLen at hqj; interval_cases j <;> omega)
    (by unfold scratchCompress; omega) (by rw [hMB]; unfold scratchCompress; omega)
    hpA hpHi (Or.inr (by unfold scratchCompress scratchState at *; omega))
    hpc hx1 (by omega) hx20 hx21 hx25 hx29 with
    ⟨s1, hs1_pc, hs1_root, _, hs1_x25, hs1_reg, hs1_mem, hs1_sim⟩
  rw [hcur] at hs1_root
  have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), hx3]
  have hs1_x21 : s1.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs1_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), hx21]
  have hs1_rt : readDigest s1 (scratchState + rtOff) = rtJ := by
    rw [readDigest_congr s1 s _ (fun k hk => hs1_mem _ (by
      right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offTmpA at *; omega)]
      unfold scratchCompress scratchState; omega)), hrtM]
  -- 2. cmpDigestOrReject x21 0 vs x3 rtOff
  rcases execute_check_cmpDigest cmpIdx .x21 .x3 0 rtOff scratchCompress scratchState cmpImms s1 fuel
    hcmpSl hs1_pc hs1_x21 hs1_x3 (by decide) (by decide) (by decide) (by decide)
    (by omega) (by unfold offTmpA at hrtOff; omega)
    (by unfold scratchCompress; omega) (by unfold scratchState offTmpA at *; omega)
    (by omega) hrtOff.1
    (by rw [hMB]; unfold scratchCompress; omega) (by rw [hMB]; unfold scratchState offTmpA at *; omega)
    hcmpImms with ⟨hcmp_eq, hcmp_ne⟩
  constructor
  · intro heq
    have hcmpeq : readDigest s1 (scratchCompress + 0) = readDigest s1 (scratchState + rtOff) := by
      rw [Nat.add_zero, hs1_root, hs1_rt, heq]
    rcases hcmp_eq hcmpeq with ⟨s2, hs2_pc, hs2_mem, hs2_reg, hs2_ex⟩
    have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs2_reg .x3 (by decide) (by decide), hs1_x3]
    have hs2_qM : s2.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) =
        s.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) := by
      change s2.mem _ = s.getMem _
      rw [hs2_mem, show s1.mem _ = s1.getMem _ from rfl, hs1_mem _ (by
        right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedQ; omega)]
        unfold scratchCompress scratchState offSavedQ; omega)]
    -- 3. foldSetupInstrs
    rcases hfoldValid s2 hs2_pc hs2_x3 hs2_qM with
      ⟨hval, hs3_pc, hs3_mem, hs3_x3, hs3_x10, hs3_x11, hs3_x12, hs3_x13, hs3_x20, hs3_reg⟩
    have hfold_ex := execute_linear_block (submission.image .check) (cmpIdx + 12) foldSetupInstrs s2 false
      hfoldSl hs2_pc hfoldLin hval
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = foldSetupInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
    rw [hfoldLen, ← hs3_def] at hfold_ex
    rw [← hs3_def] at hs3_pc hs3_mem hs3_x3 hs3_x10 hs3_x11 hs3_x12 hs3_x13 hs3_x20 hs3_reg
    -- 4. JAL x1 -> bfFoldPairSub (931 + 210)
    have hf_jalF := fetch_of_hasSlice hjalFSl s3 0 (Nat.zero_lt_succ 0) (by simpa [Nat.add_zero] using hs3_pc)
    have hjalF := execute_step_base (submission.image .check) s3 false (.JAL .x1 jalFoldImm) hf_jalF rfl rfl
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = execInstrBr s3 (.JAL .x1 jalFoldImm) := ⟨_, rfl⟩
    rw [← hs4_def] at hjalF
    have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (931 + 210)) := by
      rw [hs4_def]; simp only [execInstrBr, setPC_pc', hs3_pc, hjalFTgt]
    have hs4_x1 : s4.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * (jalFoldIdx + 1)) := by
      rw [hs4_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
        not_false_eq_true, hs3_pc, pc_add_four]
    have hs4_mem : s4.mem = s1.mem := by
      rw [hs4_def]; simp only [execInstrBr, setPC_mem', setReg_mem', hs3_mem, hs2_mem]
    have hs4_reg : ∀ rg : Reg, rg ≠ .x1 → s4.getReg rg = s3.getReg rg := fun rg h1 => by
      rw [hs4_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h1]
    have hs4_tw : HasTwiddles (submission.image .check) s4 :=
      hasTwiddles_of_mem_eq s s4 htw
        (by rw [hs4_reg .x2 (by decide), hs3_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
                hs2_reg .x2 (by decide) (by decide), hs1_reg .x2 (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
        (fun w hw => by
          change s4.mem w = s.getMem w
          rw [hs4_mem, show s1.mem w = s1.getMem w from rfl,
              hs1_mem w (by right; unfold scratchCompress scratchState at *; omega)])
    -- 5. bfFoldPairSub
    rcases execute_bfFoldPairSub (submission.image .check) 931 j qj
      (scratchState + offQPairL) (scratchState + offQPairR) (scratchState + rOff)
      (scratchState + offQVal) (jalFoldIdx + 1) s4 false check_hasVcrLibFull
      (by rw [check_dataBase_eq, hMB]; omega)
      (by rw [check_dataBase_eq, hMB]; omega)
      (by rw [check_dataBase_eq, hMB]; unfold scratchState; omega)
      hj hqj hs4_tw hs4_pc hs4_x1 (by omega)
      (by rw [hs4_reg .x3 (by decide), hs3_x3])
      (by rw [hs4_reg .x10 (by decide), hs3_x10])
      (by rw [hs4_reg .x11 (by decide), hs3_x11])
      (by rw [hs4_reg .x12 (by decide), hs3_x12])
      (by rw [hs4_reg .x13 (by decide), hs3_x13])
      (by rw [hs4_reg .x20 (by decide), hs3_x20])
      (by unfold scratchState offQPairL; omega) (by rw [hMB]; unfold scratchState offQPairL; omega)
      (disjFromBfpScratch_of_between _ (by unfold offSavedR offQPairL; omega) (by unfold offQPairL offTmpE; omega))
      (by unfold scratchState offQPairR; omega) (by rw [hMB]; unfold scratchState offQPairR; omega)
      (disjFromBfpScratch_of_between _ (by unfold offSavedR offQPairR; omega) (by unfold offQPairR offTmpE; omega))
      (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState offTmpA at *; omega)
      (disjFromBfpScratch_of_lt_384 _ (by unfold offTmpA at hrOff; omega))
      (by unfold scratchState offQVal; omega) (by rw [hMB]; unfold scratchState offQVal; omega)
      (disjFromBfpScratch_of_between _ (by unfold offSavedR offQVal; omega) (by unfold offQVal offTmpE; omega))
      (by rw [check_dataBase_eq, hMB]; unfold scratchState offQVal; omega) with
      ⟨s5, hs5_pc, hs5_val, hs5_tw, hs5_reg, hs5_mem, hs5_ex⟩
    have hs4_L : readDigest s4 (scratchState + offQPairL) = L := by
      rw [readDigest_congr s4 s _ (fun k hk => by
        change s4.mem _ = s.getMem _
        rw [hs4_mem, show s1.mem _ = s1.getMem _ from rfl,
            hs1_mem _ (by right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offQPairL; omega)]
                          unfold scratchCompress scratchState offQPairL; omega)]), hLM]
    have hs4_R : readDigest s4 (scratchState + offQPairR) = R := by
      rw [readDigest_congr s4 s _ (fun k hk => by
        change s4.mem _ = s.getMem _
        rw [hs4_mem, show s1.mem _ = s1.getMem _ from rfl,
            hs1_mem _ (by right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offQPairR; omega)]
                          unfold scratchCompress scratchState offQPairR; omega)]), hRM]
    have hs4_r : readDigest s4 (scratchState + rOff) = rJ := by
      rw [readDigest_congr s4 s _ (fun k hk => by
        change s4.mem _ = s.getMem _
        rw [hs4_mem, show s1.mem _ = s1.getMem _ from rfl,
            hs1_mem _ (by right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offTmpA at *; omega)]
                          unfold scratchCompress scratchState; omega)]), hrM]
    have hs5_mem_s : ∀ w : Word,
        (∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + offQVal + 8 * k)) →
        ¬ BfFoldPairScratch w →
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        s5.getMem w = s.getMem w := fun w hqv hbf hC => by
      rw [hs5_mem w hqv hbf]
      change s4.mem w = s.getMem w
      rw [hs4_mem, show s1.mem w = s1.getMem w from rfl, hs1_mem w hC]
    refine ⟨s5, hs5_pc, ?_, ?_, hs5_tw, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs5_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide),
          hs4_reg .x25 (by decide), hs3_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide),
          hs2_reg .x25 (by decide) (by decide), hs1_x25]
    · rw [hs5_val, hs4_L, hs4_R, hs4_r]; rfl
    · intro rg ⟨h1, h5, h6, h7, h10, h11, h12, h13, h14, h15, h16, h17, h20, h22, h25, h28, h29, h30, h31⟩
      rw [hs5_reg rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
          hs4_reg rg h1, hs3_reg rg h10 h11 h12 h13 h20, hs2_reg rg h6 h7,
          hs1_reg rg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29]
    · intro w hC hS
      exact hs5_mem_s w (fun k hk he => by
        rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offQVal; omega)] at hS
        unfold offQVal at hS; omega)
        (by rcases hS with h | h; exact not_bfpScratch_of_lt_384 w h; exact not_bfpScratch_of_ge_1152 w h) hC
    · intro w hlo hhi
      exact hs5_mem_s w (fun k hk he => by
        rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offQVal; omega)] at hhi
        unfold offQVal at hhi; omega)
        (not_bfpScratch_of_between_512_768 w hlo hhi)
        (Or.inr (by unfold scratchCompress scratchState at *; omega))
    · intro off hlo hhi
      exact hs5_mem_s _ (fun k hk => word_ne_of_nat_ne _ _
        (by unfold scratchState; omega) (by unfold scratchState offQVal; omega) (by unfold offQVal; omega))
        (not_bfpScratch_saved_loop off hlo hhi)
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega))
    · have h13 := exec_comp_pure (submission.image .check) 12 foldSetupLen (12 + foldSetupLen)
        12 foldSetupLen (12 + foldSetupLen) s1 s2 s3 .unfinished hs2_ex hfold_ex rfl rfl
      have h14 := exec_comp_pure (submission.image .check) (12 + foldSetupLen) 1 (12 + foldSetupLen + 1)
        (12 + foldSetupLen) 1 (12 + foldSetupLen + 1) s1 s3 s4 .unfinished h13 hjalF rfl rfl
      have h15 := exec_comp_pure (submission.image .check) (12 + foldSetupLen + 1) bfFoldPairStepCount
        (12 + foldSetupLen + 1 + bfFoldPairStepCount)
        (12 + foldSetupLen + 1) bfFoldPairStepCount
        (12 + foldSetupLen + 1 + bfFoldPairStepCount) s1 s4 s5 .unfinished h14 hs5_ex rfl rfl
      exact sim_comp_sp impl (submission.image .check) (climbSteps qj (5 - j))
        (12 + foldSetupLen + 1 + bfFoldPairStepCount)
        (climbSteps qj (5 - j) + 12 + foldSetupLen + 1 + bfFoldPairStepCount)
        (climbCycles qj (5 - j))
        (12 + foldSetupLen + 1 + bfFoldPairStepCount)
        (climbCycles qj (5 - j) + 12 + foldSetupLen + 1 + bfFoldPairStepCount)
        (5 - j) s s1 s5 .unfinished hs1_sim h15 (by omega) (by omega)
  · intro hne
    have hcmpne : readDigest s1 (scratchCompress + 0) ≠ readDigest s1 (scratchState + rtOff) := by
      rw [Nat.add_zero, hs1_root, hs1_rt]; exact hne
    rcases hcmp_ne hcmpne with ⟨s2, cy, hcy, hs2_ex⟩
    refine ⟨s2, climbCycles qj (5 - j) + cy, by omega, ?_⟩
    exact sim_comp_sp impl (submission.image .check) (climbSteps qj (5 - j)) (15 + fuel)
      (climbSteps qj (5 - j) + 15 + fuel) (climbCycles qj (5 - j)) cy
      (climbCycles qj (5 - j) + cy) (5 - j) s s1 s2 .failure hs1_sim hs2_ex (by omega) rfl

/-! ## 4. Level 0 (`553..596`) and Levels 1..3 (`634..680`, `718..764`, `802..848`) -/

private def lvl0FoldSetup : List Instr :=
  [.ADDI .x10 .x3 0x420#12, .ADDI .x11 .x3 0x440#12, .ADDI .x12 .x3 0x40#12,
   .ADDI .x13 .x3 0x400#12, .LD .x20 .x3 0x338#12, .SLLI .x20 .x20 0x3#6]

private def lvl0CmpImms : Fin 4 → BitVec 13 :=
  ![0x51c#13, 0x510#13, 0x504#13, 0x4f8#13]

private theorem execute_level0 {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (q pPtr fuel : Nat) (L R rt r1 : Digest) (s : MachineState)
    (hq : q < 32) (hpA : pPtr % 8 = 0) (hpLo : scratchState + 1152 ≤ pPtr)
    (hpHi : pPtr + 160 ≤ MEMORY_BYTES)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 553))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hqM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q)
    (hLM : readDigest s (scratchState + offQPairL) = L)
    (hRM : readDigest s (scratchState + offQPairR) = R)
    (hrtM : readDigest s (scratchState + offRT) = rt)
    (hrM : readDigest s (scratchState + offR1) = r1)
    (htw : HasTwiddles (submission.image .check) s) :
    let sibs := (List.range 5).map fun d => readDigest s (pPtr + 32 * d)
    (climbPath compress (combine compress L R) q sibs = rt →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 597) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 160) ∧
        readDigest s' (scratchState + offQVal) = (bfFoldPair 0 q (digestToGF L) (digestToGF R) (digestToGF r1)).bits ∧
        HasTwiddles (submission.image .check) s' ∧
        (∀ rg : Reg, CheckM1QueriesPresReg rg → s'.getReg rg = s.getReg rg) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        (∀ w : Word, scratchState + 512 ≤ w.toNat → w.toNat < scratchState + 768 → s'.getMem w = s.getMem w) ∧
        (∀ off, 808 ≤ off → off ≤ 824 →
          s'.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getMem (BitVec.ofNat 64 (scratchState + off))) ∧
        simulateQ impl (execute (submission.image .check)
          (44 + climbSteps q 5 + bfFoldPairStepCount) s false) =
          pure ⟨.unfinished, s', 43 + COMPRESSION_CYCLES + climbCycles q 5 + bfFoldPairStepCount, 6⟩) ∧
    (climbPath compress (combine compress L R) q sibs ≠ rt →
      ∃ s' cy, cy ≤ 39 + COMPRESSION_CYCLES + climbCycles q 5 ∧
        simulateQ impl (execute (submission.image .check)
          (40 + climbSteps q 5 + fuel) s false) =
          pure ⟨.failure, s', cy, 6⟩) := by
  dsimp only
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 1. pairHash (553..574, 22 steps)
  rcases execute_pairHash impl compress hcomp 553 L R s
    (check_slice_of_chunk hasSlice_chunkM1Query0 26 (by decide) (by decide))
    hpc hx3 hx21 hLM hRM with ⟨s1, hs1_pc, hs1_cur, hs1_reg, hs1_mem, hs1_sim⟩
  have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
  have hs1_x21 : s1.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs1_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx21]
  have hs1_x25 : s1.getReg .x25 = BitVec.ofNat 64 pPtr := by
    rw [hs1_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx25]
  -- 2. 575..576: LD x20 x3 0x338; ADDI x29 x0 5
  have h575 := execute_linear_block (submission.image .check) 575
    [.LD .x20 .x3 0x338#12, .ADDI .x29 .x0 0x5#12] s1 false
    (check_slice_of_chunk hasSlice_chunkM1Query0 48 (by decide) (by decide)) hs1_pc
    (by intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl)
    (by intro k hk; simp only [List.length_cons, List.length_nil] at hk; interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
            hs1_x3, signExtend12_ofNat_lt 0x338 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x338 (by unfold scratchState; omega)
            (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = ([.LD .x20 .x3 0x338#12, .ADDI .x29 .x0 0x5#12] : List Instr).foldl execInstrBr s1 := ⟨_, rfl⟩
  rw [show ([.LD .x20 .x3 0x338#12, .ADDI .x29 .x0 0x5#12] : List Instr).length = 2 from rfl, ← hs2_def] at h575
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 577) := by
    simp only [hs2_def, List.foldl, execInstrBr, setPC_pc', hs1_pc, pc_add_four]
  have hs2_mem : s2.mem = s1.mem := by simp only [hs2_def, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs2_reg : ∀ rg : Reg, rg ≠ .x20 → rg ≠ .x29 → s2.getReg rg = s1.getReg rg := fun rg h20 h29 => by
    simp only [hs2_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h20, h29, not_false_eq_true]
  have hs1_qM : s1.mem (BitVec.ofNat 64 (scratchState + 0x338)) = BitVec.ofNat 64 q := by
    change s1.getMem _ = _; rw [hs1_mem _ (by
      right; rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega)]
    exact hqM
  have hs2_x20 : s2.getReg .x20 = BitVec.ofNat 64 q := by
    simp only [hs2_def, List.foldl, execInstrBr, MachineState.getMem, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs1_x3,
      signExtend12_ofNat_lt 0x338 (by omega), add_ofNat_eq, hs1_qM]
  have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 5 := by
    simp only [hs2_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true]; decide
  -- 3. 577: JAL x1 0xb48#21 -> 1299
  have hf577 := check_fetch_of_chunk hasSlice_chunkM1Query0 50 (.JAL .x1 0xb48#21) s2 (by decide) (by decide) hs2_pc
  have h577 := execute_step_base (submission.image .check) s2 false (.JAL .x1 0xb48#21) hf577 rfl rfl
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = execInstrBr s2 (.JAL .x1 0xb48#21) := ⟨_, rfl⟩
  rw [← hs3_def] at h577
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 1299) := by
    rw [hs3_def]; simp only [execInstrBr, setPC_pc', hs2_pc]; decide
  have hs3_x1 : s3.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 578) := by
    rw [hs3_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hs2_pc, pc_add_four]
  have hs3_mem : s3.mem = s1.mem := by rw [hs3_def]; simp only [execInstrBr, setPC_mem', setReg_mem', hs2_mem]
  have hs3_reg : ∀ rg : Reg, rg ≠ .x1 → s3.getReg rg = s2.getReg rg := fun rg h1 => by
    rw [hs3_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h1]
  have hs3_mem_s : ∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) → s3.getMem w = s.getMem w :=
    fun w hw => by change s3.mem w = s.getMem w; rw [hs3_mem, show s1.mem w = s1.getMem w from rfl, hs1_mem w hw]
  have hs3_qM : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q := by
    rw [hs3_mem_s _ (by right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedQ; omega)]
                        unfold scratchCompress scratchState offSavedQ; omega)]; exact hqM
  have hs3_sibs : ((List.range 5).map fun d => readDigest s3 (pPtr + 32 * d)) =
      ((List.range 5).map fun d => readDigest s (pPtr + 32 * d)) := by
    apply List.map_congr_left; intro d hd; rw [List.mem_range] at hd
    exact readDigest_congr s3 s _ (fun k hk => hs3_mem_s _ (by
      right; rw [word_toNat_ofNat_lt _ (by rw [hMB] at hpHi; omega)]
      unfold scratchCompress scratchState at *; omega))
  -- 4. Call execute_level_core
  have h13 := exec_comp_pure (submission.image .check) 2 1 3 2 1 3 s1 s2 s3 .unfinished h575 h577 rfl rfl
  have h03 := sim_comp_sp impl (submission.image .check) 22 3 25 (21 + COMPRESSION_CYCLES) 3
    (24 + COMPRESSION_CYCLES) 1 s s1 s3 .unfinished hs1_sim h13 rfl (by omega)
  rcases execute_level_core impl compress hcomp 0 q offRT offR1 578 6 596 pPtr fuel
    lvl0CmpImms lvl0FoldSetup 0x884#21 L R rt r1 s3
    (by omega) (by unfold bfCodeLen; exact hq)
    ⟨by unfold offRT; omega, by unfold offRT offTmpA; omega⟩
    ⟨by unfold offR1; omega, by unfold offR1 offTmpA; omega⟩
    hpA hpLo hpHi (by decide) (by decide)
    (check_slice_of_chunk hasSlice_chunkM1Query0 51 (by decide) (by decide))
    (fun k => by fin_cases k <;> decide)
    (check_slice_of_chunk hasSlice_chunkM1Query0 63 (by decide) (by decide))
    rfl
    (by intro ins h; simp only [lvl0FoldSetup, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun st hst_pc hst_x3 hst_qM => by
      have hqm' : st.mem (BitVec.ofNat 64 (scratchState + 0x338)) = BitVec.ofNat 64 q :=
        hst_qM.trans hs3_qM
      refine ⟨fun k hk => by
        simp only [lvl0FoldSetup, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · rfl
        · rfl
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            lvl0FoldSetup, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hst_x3,
            signExtend12_ofNat_lt 0x338 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x338 (by unfold scratchState; omega)
            (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [lvl0FoldSetup, List.foldl, execInstrBr, setPC_pc', hst_pc, pc_add_four]
      · simp only [lvl0FoldSetup, List.foldl, execInstrBr, setPC_mem', setReg_mem']
      · simp only [lvl0FoldSetup, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
          ne_eq, reduceCtorEq, not_false_eq_true, hst_x3]
      · simp only [lvl0FoldSetup, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
          getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hst_x3,
          signExtend12_ofNat_lt 0x420 (by omega), add_ofNat_eq]; rfl
      · simp only [lvl0FoldSetup, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
          getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hst_x3,
          signExtend12_ofNat_lt 0x440 (by omega), add_ofNat_eq]; rfl
      · simp only [lvl0FoldSetup, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
          getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hst_x3,
          signExtend12_ofNat_lt 0x40 (by omega), add_ofNat_eq]; rfl
      · simp only [lvl0FoldSetup, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
          getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hst_x3,
          signExtend12_ofNat_lt 0x400 (by omega), add_ofNat_eq]; rfl
      · simp only [lvl0FoldSetup, List.foldl, execInstrBr, MachineState.getMem,
          setPC_mem', setReg_mem', getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
          ne_eq, reduceCtorEq, not_false_eq_true, hst_x3,
          signExtend12_ofNat_lt 0x338 (by omega), add_ofNat_eq, hqm']
        rw [show (0x3#6 : BitVec 6) = BitVec.ofNat 6 3 from rfl, bv_shl_k q 3 (by omega)]
        exact congrArg (BitVec.ofNat 64) (by unfold bfCodeLen; omega)
      · intro rg h10 h11 h12 h13 h20
        simp only [lvl0FoldSetup, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
          ne_eq, h10, h11, h12, h13, h20, not_false_eq_true])
    (check_slice_of_chunk hasSlice_chunkM1Query0 69 (by decide) (by decide))
    (by decide) hs3_pc hs3_x1
    (by rw [hs3_reg .x3 (by decide), hs2_reg .x3 (by decide) (by decide), hs1_x3])
    (by rw [hs3_reg .x20 (by decide), hs2_x20])
    (by rw [hs3_reg .x21 (by decide), hs2_reg .x21 (by decide) (by decide), hs1_x21])
    (by rw [hs3_reg .x25 (by decide), hs2_reg .x25 (by decide) (by decide), hs1_x25])
    (by rw [hs3_reg .x29 (by decide), hs2_x29])
    (by rw [readDigest_congr s3 s1 _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem]), hs1_cur])
    (by rw [readDigest_congr s3 s _ (fun k hk => hs3_mem_s _ (by
          right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offQPairL; omega)]
          unfold scratchCompress scratchState offQPairL; omega)), hLM])
    (by rw [readDigest_congr s3 s _ (fun k hk => hs3_mem_s _ (by
          right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offQPairR; omega)]
          unfold scratchCompress scratchState offQPairR; omega)), hRM])
    (by rw [readDigest_congr s3 s _ (fun k hk => hs3_mem_s _ (by
          right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offRT; omega)]
          unfold scratchCompress scratchState offRT; omega)), hrtM])
    (by rw [readDigest_congr s3 s _ (fun k hk => hs3_mem_s _ (by
          right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offR1; omega)]
          unfold scratchCompress scratchState offR1; omega)), hrM])
    (hasTwiddles_of_mem_eq s s3 htw
      (by rw [hs3_reg .x2 (by decide), hs2_reg .x2 (by decide) (by decide),
              hs1_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
      (fun w hw => hs3_mem_s w (by right; unfold scratchCompress scratchState at *; omega))) with
    ⟨hok, hfail⟩
  rw [hs3_sibs] at hok hfail
  constructor
  · intro heq
    rcases hok heq with ⟨s4, hs4_pc, hs4_x25, hs4_val, hs4_tw, hs4_reg, hs4_mem, hs4_sd, hs4_sv, hs4_sim⟩
    refine ⟨s4, hs4_pc, hs4_x25, hs4_val, hs4_tw, ?_, ?_, ?_, ?_, ?_⟩
    · intro rg hrg
      rw [hs4_reg rg hrg]
      rcases hrg with ⟨h1, h5, h6, _, h10, h11, h12, h13, _, _, _, _, h20, _, _, _, h29, _, _⟩
      rw [hs3_reg rg h1, hs2_reg rg h20 h29, hs1_reg rg h5 h6 h10 h11 h12 h13]
    · intro w hC hS; rw [hs4_mem w hC hS, hs3_mem_s w hC]
    · intro w hlo hhi
      rw [hs4_sd w hlo hhi, hs3_mem_s w (by right; unfold scratchCompress scratchState at *; omega)]
    · intro off hlo hhi
      rw [hs4_sv off hlo hhi, hs3_mem_s _ (by
        right; rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega)]
    · exact sim_comp_ss impl (submission.image .check) 25
        (climbSteps q 5 + 12 + 6 + 1 + bfFoldPairStepCount)
        (44 + climbSteps q 5 + bfFoldPairStepCount)
        (24 + COMPRESSION_CYCLES)
        (climbCycles q 5 + 12 + 6 + 1 + bfFoldPairStepCount)
        (43 + COMPRESSION_CYCLES + climbCycles q 5 + bfFoldPairStepCount)
        1 5 6 s s3 s4 .unfinished h03 hs4_sim (by omega) (by omega) rfl
  · intro hne
    rcases hfail hne with ⟨s4, cy, hcy, hs4_sim⟩
    rw [Nat.sub_zero] at hcy
    refine ⟨s4, (24 + COMPRESSION_CYCLES) + cy, by omega, ?_⟩
    exact sim_comp_ss impl (submission.image .check) 25
      (climbSteps q 5 + 15 + fuel) (40 + climbSteps q 5 + fuel)
      (24 + COMPRESSION_CYCLES) cy ((24 + COMPRESSION_CYCLES) + cy)
      1 5 6 s s3 s4 .failure h03 hs4_sim (by omega) rfl rfl

private def lvlPosFoldSetup (rOffImm maskImm twBaseImm : BitVec 12) : List Instr :=
  [.ADDI .x10 .x3 0x420#12, .ADDI .x11 .x3 0x440#12, .ADDI .x12 .x3 rOffImm,
   .ADDI .x13 .x3 0x400#12, .LD .x20 .x3 0x338#12, .ANDI .x20 .x20 maskImm,
   .SLLI .x20 .x20 0x3#6, .ADDI .x20 .x20 twBaseImm]

private theorem execute_level_pos {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (j baseIdx rtOff rOff twBase maskVal q pPtr fuel : Nat)
    (cmpImms : Fin 4 → BitVec 13) (jalClimbImm jalFoldImm : BitVec 21)
    (L R rtJ rJ : Digest) (s : MachineState)
    (hj1 : 1 ≤ j) (hj4 : j < 4) (hq : q < 32)
    (hmaskLt : maskVal < 2048) (htwLt : twBase < 2048)
    (hmaskEq : (BitVec.ofNat 64 q &&& BitVec.ofNat 64 maskVal) = BitVec.ofNat 64 (q % bfCodeLen (j + 1)))
    (htwEq : twBase = 512 - 16 * bfCodeLen (j + 1))
    (hrtOff : rtOff % 8 = 0 ∧ rtOff + 32 ≤ offTmpA)
    (hrOff : rOff % 8 = 0 ∧ rOff + 32 ≤ offTmpA)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 1152 ≤ pPtr)
    (hpHi : pPtr + 32 * (5 - j) ≤ MEMORY_BYTES)
    (hbaseB : baseIdx < 900)
    (hslPair : HasSlice (submission.image .check) baseIdx pairHashInstrs)
    (hslPre : HasSlice (submission.image .check) (baseIdx + 22)
      [.LD .x20 .x3 0x338#12, .ANDI .x20 .x20 (BitVec.ofNat 12 maskVal), .ADDI .x29 .x0 (BitVec.ofNat 12 (5 - j))])
    (hslJalC : HasSlice (submission.image .check) (baseIdx + 25) [.JAL .x1 jalClimbImm])
    (hjalCTgt : BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 25)) + signExtend21 jalClimbImm =
      BitVec.ofNat 64 (0x1000 + 4 * 1299))
    (hslCmp : HasSlice (submission.image .check) (baseIdx + 26) (cmpDigestInstrs .x21 .x3 0 rtOff cmpImms))
    (hcmpImms : ∀ k : Fin 4,
      BitVec.ofNat 64 (0x1000 + 4 * ((baseIdx + 26) + 3 * k.val + 2)) + signExtend13 (cmpImms k) =
        BitVec.ofNat 64 (0x1000 + 4 * 907))
    (hslFold : HasSlice (submission.image .check) (baseIdx + 38)
      (lvlPosFoldSetup (BitVec.ofNat 12 rOff) (BitVec.ofNat 12 maskVal) (BitVec.ofNat 12 twBase)))
    (hslJalF : HasSlice (submission.image .check) (baseIdx + 46) [.JAL .x1 jalFoldImm])
    (hjalFTgt : BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 46)) + signExtend21 jalFoldImm =
      BitVec.ofNat 64 (0x1000 + 4 * (931 + 210)))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hqM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q)
    (hLM : readDigest s (scratchState + offQPairL) = L)
    (hRM : readDigest s (scratchState + offQPairR) = R)
    (hrtM : readDigest s (scratchState + rtOff) = rtJ)
    (hrM : readDigest s (scratchState + rOff) = rJ)
    (htw : HasTwiddles (submission.image .check) s) :
    let qj := q % bfCodeLen (j + 1)
    let sibs := (List.range (5 - j)).map fun d => readDigest s (pPtr + 32 * d)
    (climbPath compress (combine compress L R) qj sibs = rtJ →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 47)) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 32 * (5 - j)) ∧
        readDigest s' (scratchState + offQVal) = (bfFoldPair j qj (digestToGF L) (digestToGF R) (digestToGF rJ)).bits ∧
        HasTwiddles (submission.image .check) s' ∧
        (∀ rg : Reg, CheckM1QueriesPresReg rg → s'.getReg rg = s.getReg rg) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        (∀ w : Word, scratchState + 512 ≤ w.toNat → w.toNat < scratchState + 768 → s'.getMem w = s.getMem w) ∧
        (∀ off, 808 ≤ off → off ≤ 824 →
          s'.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getMem (BitVec.ofNat 64 (scratchState + off))) ∧
        simulateQ impl (execute (submission.image .check)
          (47 + climbSteps qj (5 - j) + bfFoldPairStepCount) s false) =
          pure ⟨.unfinished, s', 46 + COMPRESSION_CYCLES + climbCycles qj (5 - j) + bfFoldPairStepCount, 6 - j⟩) ∧
    (climbPath compress (combine compress L R) qj sibs ≠ rtJ →
      ∃ s' cy, cy ≤ 40 + COMPRESSION_CYCLES + climbCycles qj (5 - j) ∧
        simulateQ impl (execute (submission.image .check)
          (41 + climbSteps qj (5 - j) + fuel) s false) =
          pure ⟨.failure, s', cy, 6 - j⟩) := by
  dsimp only
  set qj := q % bfCodeLen (j + 1)
  have hqj_lt : qj < bfCodeLen (j + 1) := Nat.mod_lt q (by unfold bfCodeLen; interval_cases j <;> omega)
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 1. pairHash (22 steps)
  rcases execute_pairHash impl compress hcomp baseIdx L R s hslPair hpc hx3 hx21 hLM hRM with
    ⟨s1, hs1_pc, hs1_cur, hs1_reg, hs1_mem, hs1_sim⟩
  have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
  have hs1_x21 : s1.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs1_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx21]
  have hs1_x25 : s1.getReg .x25 = BitVec.ofNat 64 pPtr := by
    rw [hs1_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx25]
  -- 2. baseIdx+22..24: LD x20, ANDI x20, ADDI x29 (3 steps)
  let preI : List Instr := [.LD .x20 .x3 0x338#12, .ANDI .x20 .x20 (BitVec.ofNat 12 maskVal),
    .ADDI .x29 .x0 (BitVec.ofNat 12 (5 - j))]
  have hpre := execute_linear_block (submission.image .check) (baseIdx + 22) preI s1 false hslPre hs1_pc
    (by intro ins h; simp only [preI, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [preI, List.length_cons, List.length_nil] at hk; interval_cases k
        · simp only [preI, List.take, List.foldl, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
            hs1_x3, signExtend12_ofNat_lt 0x338 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x338 (by unfold scratchState; omega)
            (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = preI.foldl execInstrBr s1 := ⟨_, rfl⟩
  rw [show preI.length = 3 from rfl, ← hs2_def] at hpre
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 25)) := by
    simp only [hs2_def, preI, List.foldl, execInstrBr, setPC_pc', hs1_pc, pc_add_four]
  have hs2_mem : s2.mem = s1.mem := by simp only [hs2_def, preI, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs2_reg : ∀ rg : Reg, rg ≠ .x20 → rg ≠ .x29 → s2.getReg rg = s1.getReg rg := fun rg h20 h29 => by
    simp only [hs2_def, preI, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h20, h29, not_false_eq_true]
  have hs1_qM : s1.mem (BitVec.ofNat 64 (scratchState + 0x338)) = BitVec.ofNat 64 q := by
    change s1.getMem _ = _; rw [hs1_mem _ (by
      right; rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega)]
    exact hqM
  have hs2_x20 : s2.getReg .x20 = BitVec.ofNat 64 qj := by
    simp only [hs2_def, preI, List.foldl, execInstrBr, MachineState.getMem, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs1_x3,
      signExtend12_ofNat_lt 0x338 (by omega), signExtend12_ofNat_lt maskVal hmaskLt, add_ofNat_eq, hs1_qM]
    exact hmaskEq
  have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 (5 - j) := by
    simp only [hs2_def, preI, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true, signExtend12_ofNat_lt (5 - j) (by omega), BitVec.zero_add]
  -- 3. baseIdx+25: JAL x1 -> 1299
  have hf_jalC := fetch_of_hasSlice hslJalC s2 0 (Nat.zero_lt_succ 0) (by simpa [Nat.add_zero] using hs2_pc)
  have hjalC := execute_step_base (submission.image .check) s2 false (.JAL .x1 jalClimbImm) hf_jalC rfl rfl
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = execInstrBr s2 (.JAL .x1 jalClimbImm) := ⟨_, rfl⟩
  rw [← hs3_def] at hjalC
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 1299) := by
    rw [hs3_def]; simp only [execInstrBr, setPC_pc', hs2_pc, hjalCTgt]
  have hs3_x1 : s3.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 26)) := by
    rw [hs3_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hs2_pc, pc_add_four]
  have hs3_mem : s3.mem = s1.mem := by rw [hs3_def]; simp only [execInstrBr, setPC_mem', setReg_mem', hs2_mem]
  have hs3_reg : ∀ rg : Reg, rg ≠ .x1 → s3.getReg rg = s2.getReg rg := fun rg h1 => by
    rw [hs3_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h1]
  have hs3_mem_s : ∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) → s3.getMem w = s.getMem w :=
    fun w hw => by change s3.mem w = s.getMem w; rw [hs3_mem, show s1.mem w = s1.getMem w from rfl, hs1_mem w hw]
  have hs3_qM : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q := by
    rw [hs3_mem_s _ (by right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedQ; omega)]
                        unfold scratchCompress scratchState offSavedQ; omega)]; exact hqM
  have hs3_sibs : ((List.range (5 - j)).map fun d => readDigest s3 (pPtr + 32 * d)) =
      ((List.range (5 - j)).map fun d => readDigest s (pPtr + 32 * d)) := by
    apply List.map_congr_left; intro d hd; rw [List.mem_range] at hd
    exact readDigest_congr s3 s _ (fun k hk => hs3_mem_s _ (by
      right; rw [word_toNat_ofNat_lt _ (by rw [hMB] at hpHi; omega)]
      unfold scratchCompress scratchState at *; omega))
  -- 4. Call execute_level_core
  have h13 := exec_comp_pure (submission.image .check) 3 1 4 3 1 4 s1 s2 s3 .unfinished hpre hjalC rfl rfl
  have h03 := sim_comp_sp impl (submission.image .check) 22 4 26 (21 + COMPRESSION_CYCLES) 4
    (25 + COMPRESSION_CYCLES) 1 s s1 s3 .unfinished hs1_sim h13 rfl (by omega)
  have hrOffLt : rOff < 2048 := by unfold offTmpA at hrOff; omega
  rcases execute_level_core impl compress hcomp j qj rtOff rOff (baseIdx + 26) 8 (baseIdx + 46) pPtr fuel
    cmpImms (lvlPosFoldSetup (BitVec.ofNat 12 rOff) (BitVec.ofNat 12 maskVal) (BitVec.ofNat 12 twBase))
    jalFoldImm L R rtJ rJ s3 hj4 hqj_lt hrtOff hrOff hpA hpLo hpHi (by omega) (by omega)
    hslCmp hcmpImms (by simpa only [show baseIdx + 26 + 12 = baseIdx + 38 by omega] using hslFold) rfl
    (by intro ins h; simp only [lvlPosFoldSetup, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun st hst_pc hst_x3 hst_qM => by
      have hqm' : st.mem (BitVec.ofNat 64 (scratchState + 0x338)) = BitVec.ofNat 64 q :=
        hst_qM.trans hs3_qM
      refine ⟨fun k hk => by
        simp only [lvlPosFoldSetup, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · rfl
        · rfl
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            lvlPosFoldSetup, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hst_x3,
            signExtend12_ofNat_lt 0x338 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x338 (by unfold scratchState; omega)
            (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl
        · rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [lvlPosFoldSetup, List.foldl, execInstrBr, setPC_pc', hst_pc, pc_add_four]
      · simp only [lvlPosFoldSetup, List.foldl, execInstrBr, setPC_mem', setReg_mem']
      · simp only [lvlPosFoldSetup, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
          ne_eq, reduceCtorEq, not_false_eq_true, hst_x3]
      · simp only [lvlPosFoldSetup, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
          getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hst_x3,
          signExtend12_ofNat_lt 0x420 (by omega), add_ofNat_eq]; rfl
      · simp only [lvlPosFoldSetup, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
          getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hst_x3,
          signExtend12_ofNat_lt 0x440 (by omega), add_ofNat_eq]; rfl
      · simp only [lvlPosFoldSetup, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
          getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hst_x3,
          signExtend12_ofNat_lt rOff hrOffLt, add_ofNat_eq]
      · simp only [lvlPosFoldSetup, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
          getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hst_x3,
          signExtend12_ofNat_lt 0x400 (by omega), add_ofNat_eq]; rfl
      · simp only [lvlPosFoldSetup, List.foldl, execInstrBr, MachineState.getMem,
          setPC_mem', setReg_mem', getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
          ne_eq, reduceCtorEq, not_false_eq_true, hst_x3,
          signExtend12_ofNat_lt 0x338 (by omega), signExtend12_ofNat_lt maskVal hmaskLt,
          signExtend12_ofNat_lt twBase htwLt, add_ofNat_eq, hqm', hmaskEq]
        rw [show (0x3#6 : BitVec 6) = BitVec.ofNat 6 3 from rfl,
            bv_shl_k qj 3 (by unfold bfCodeLen at hqj_lt; interval_cases j <;> omega),
            add_ofNat_eq]
        exact congrArg (BitVec.ofNat 64) (by omega)
      · intro rg h10 h11 h12 h13 h20
        simp only [lvlPosFoldSetup, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
          ne_eq, h10, h11, h12, h13, h20, not_false_eq_true])
    hslJalF hjalFTgt hs3_pc hs3_x1
    (by rw [hs3_reg .x3 (by decide), hs2_reg .x3 (by decide) (by decide), hs1_x3])
    (by rw [hs3_reg .x20 (by decide), hs2_x20])
    (by rw [hs3_reg .x21 (by decide), hs2_reg .x21 (by decide) (by decide), hs1_x21])
    (by rw [hs3_reg .x25 (by decide), hs2_reg .x25 (by decide) (by decide), hs1_x25])
    (by rw [hs3_reg .x29 (by decide), hs2_x29])
    (by rw [readDigest_congr s3 s1 _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem]), hs1_cur])
    (by rw [readDigest_congr s3 s _ (fun k hk => hs3_mem_s _ (by
          right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offQPairL; omega)]
          unfold scratchCompress scratchState offQPairL; omega)), hLM])
    (by rw [readDigest_congr s3 s _ (fun k hk => hs3_mem_s _ (by
          right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offQPairR; omega)]
          unfold scratchCompress scratchState offQPairR; omega)), hRM])
    (by rw [readDigest_congr s3 s _ (fun k hk => hs3_mem_s _ (by
          right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offTmpA at *; omega)]
          unfold scratchCompress scratchState; omega)), hrtM])
    (by rw [readDigest_congr s3 s _ (fun k hk => hs3_mem_s _ (by
          right; rw [word_toNat_ofNat_lt _ (by unfold scratchState offTmpA at *; omega)]
          unfold scratchCompress scratchState; omega)), hrM])
    (hasTwiddles_of_mem_eq s s3 htw
      (by rw [hs3_reg .x2 (by decide), hs2_reg .x2 (by decide) (by decide),
              hs1_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
      (fun w hw => hs3_mem_s w (by right; unfold scratchCompress scratchState at *; omega))) with
    ⟨hok, hfail⟩
  rw [hs3_sibs] at hok hfail
  constructor
  · intro heq
    rcases hok heq with ⟨s4, hs4_pc, hs4_x25, hs4_val, hs4_tw, hs4_reg, hs4_mem, hs4_sd, hs4_sv, hs4_sim⟩
    refine ⟨s4, by rw [hs4_pc, show baseIdx + 46 + 1 = baseIdx + 47 by omega],
      hs4_x25, hs4_val, hs4_tw, ?_, ?_, ?_, ?_, ?_⟩
    · intro rg hrg
      rw [hs4_reg rg hrg]
      rcases hrg with ⟨h1, h5, h6, _, h10, h11, h12, h13, _, _, _, _, h20, _, _, _, h29, _, _⟩
      rw [hs3_reg rg h1, hs2_reg rg h20 h29, hs1_reg rg h5 h6 h10 h11 h12 h13]
    · intro w hC hS; rw [hs4_mem w hC hS, hs3_mem_s w hC]
    · intro w hlo hhi
      rw [hs4_sd w hlo hhi, hs3_mem_s w (by right; unfold scratchCompress scratchState at *; omega)]
    · intro off hlo hhi
      rw [hs4_sv off hlo hhi, hs3_mem_s _ (by
        right; rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega)]
    · exact sim_comp_ss impl (submission.image .check) 26
        (climbSteps qj (5 - j) + 12 + 8 + 1 + bfFoldPairStepCount)
        (47 + climbSteps qj (5 - j) + bfFoldPairStepCount)
        (25 + COMPRESSION_CYCLES)
        (climbCycles qj (5 - j) + 12 + 8 + 1 + bfFoldPairStepCount)
        (46 + COMPRESSION_CYCLES + climbCycles qj (5 - j) + bfFoldPairStepCount)
        1 (5 - j) (6 - j) s s3 s4 .unfinished h03 hs4_sim (by omega) (by omega) (by omega)
  · intro hne
    rcases hfail hne with ⟨s4, cy, hcy, hs4_sim⟩
    refine ⟨s4, (25 + COMPRESSION_CYCLES) + cy, by omega, ?_⟩
    exact sim_comp_ss impl (submission.image .check) 26
      (climbSteps qj (5 - j) + 15 + fuel) (41 + climbSteps qj (5 - j) + fuel)
      (25 + COMPRESSION_CYCLES) cy ((25 + COMPRESSION_CYCLES) + cy)
      1 (5 - j) (6 - j) s s3 s4 .failure h03 hs4_sim (by omega) rfl (by omega)

/-! ## 5. Query Header (`528..552`) & Loop Tail (`861..870`) -/

private def queryHdrSetupInstrs : List Instr :=
  [.LD .x6 .x3 0x328#12, .SLLI .x6 .x6 0x5#6, .ADDI .x6 .x6 0x200#12,
   .ADD .x10 .x3 .x6, .LD .x11 .x3 0x330#12]

private theorem execute_query_header (m sl pPtr : Nat) (seed : Digest) (s : MachineState)
    (hm : m < 7) (hsl : sl < 50)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 1152 ≤ pPtr) (hpHi : pPtr + 64 ≤ MEMORY_BYTES)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 528))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hmM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 m)
    (hslM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 sl)
    (hseed : readDigest s (scratchState + offSeeds + 32 * m) = seed) :
    let q := (extractSeedSlice seed ⟨sl, hsl⟩).val
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 553) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 64) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q ∧
      readDigest s' (scratchState + offQPairL) = readDigest s pPtr ∧
      readDigest s' (scratchState + offQPairR) = readDigest s (pPtr + 32) ∧
      (∀ rg : Reg, CheckM1QueriesPresReg rg → s'.getReg rg = s.getReg rg) ∧
      (∀ w : Word,
        w ≠ BitVec.ofNat 64 (scratchState + offSavedQ) →
        (w.toNat < scratchState + offQPairL ∨ scratchState + offQPairR + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .check) (25 + extractQuerySteps sl) s false =
        pure ⟨.unfinished, s', 25 + extractQuerySteps sl, 0⟩ := by
  dsimp only
  set q := (extractSeedSlice seed ⟨sl, hsl⟩).val
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hmM' : s.mem (BitVec.ofNat 64 (scratchState + 0x328)) = BitVec.ofNat 64 m := hmM
  have hslM' : s.mem (BitVec.ofNat 64 (scratchState + 0x330)) = BitVec.ofNat 64 sl := hslM
  -- 528..532: queryHdrSetupInstrs (5 steps)
  have h528 := execute_linear_block (submission.image .check) 528 queryHdrSetupInstrs s false
    (check_slice_of_chunk hasSlice_chunkM1Query0 1 (by decide) (by decide)) hpc
    (by intro ins h; simp only [queryHdrSetupInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [queryHdrSetupInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [queryHdrSetupInstrs, List.take, List.foldl, List.getElem_cons_zero,
            memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt 0x328 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x328 (by unfold scratchState; omega)
            (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl
        · rfl
        · simp only [queryHdrSetupInstrs, List.take, List.foldl, List.getElem_cons_succ,
            List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
            signExtend12_ofNat_lt 0x330 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x330 (by unfold scratchState; omega)
            (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega))
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = queryHdrSetupInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show queryHdrSetupInstrs.length = 5 from rfl, ← hs1_def] at h528
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 533) := by
    simp only [hs1_def, queryHdrSetupInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, queryHdrSetupInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ rg : Reg, rg ≠ .x6 → rg ≠ .x10 → rg ≠ .x11 → s1.getReg rg = s.getReg rg :=
    fun rg h6 h10 h11 => by
      simp only [hs1_def, queryHdrSetupInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h6, h10, h11, not_false_eq_true]
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 (scratchState + offSeeds + 32 * m) := by
    simp only [hs1_def, queryHdrSetupInstrs, List.foldl, execInstrBr, MachineState.getMem,
      setPC_mem', setReg_mem', getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x328 (by omega),
      signExtend12_ofNat_lt 0x200 (by omega), add_ofNat_eq, hmM']
    rw [show (0x5#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_k m 5 (by omega), add_ofNat_eq, add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by unfold offSeeds; omega)
  have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 sl := by
    simp only [hs1_def, queryHdrSetupInstrs, List.foldl, execInstrBr, MachineState.getMem,
      setPC_mem', setReg_mem', getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x330 (by omega),
      add_ofNat_eq, hslM']
  -- 533: JAL x1 0xbb4#21 -> 1282 (931 + 351 = extractQuerySub, ret 534)
  have hf533 := check_fetch_of_chunk hasSlice_chunkM1Query0 6 (.JAL .x1 0xbb4#21) s1 (by decide) (by decide) hs1_pc
  have h533 := execute_step_base (submission.image .check) s1 false (.JAL .x1 0xbb4#21) hf533 rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.JAL .x1 0xbb4#21) := ⟨_, rfl⟩
  rw [← hs2_def] at h533
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (931 + 351)) := by
    rw [hs2_def]; simp only [execInstrBr, setPC_pc', hs1_pc]; decide
  have hs2_x1 : s2.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 534) := by
    rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hs1_pc, pc_add_four]
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; simp only [execInstrBr, setPC_mem', setReg_mem', hs1_mem]
  have hs2_reg : ∀ rg : Reg, rg ≠ .x1 → s2.getReg rg = s1.getReg rg := fun rg h1 => by
    rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h1]
  -- extractQuerySub
  rcases execute_extractQuerySub (submission.image .check) 931 (scratchState + offSeeds + 32 * m) sl 534 s2 false
    check_hasVcrLibFull hsl
    (by unfold scratchState offSeeds; omega) (by rw [hMB]; unfold scratchState offSeeds; omega)
    hs2_pc hs2_x1 (by omega)
    (by rw [hs2_reg .x10 (by decide), hs1_x10])
    (by rw [hs2_reg .x11 (by decide), hs1_x11]) with
    ⟨s3, hs3_pc, hs3_x10, hs3_mem, hs3_reg, hs3_ex⟩
  have hs3_x10' : s3.getReg .x10 = BitVec.ofNat 64 q := by
    rw [hs3_x10, readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem]), hseed]
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs3_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs2_reg .x3 (by decide), hs1_reg .x3 (by decide) (by decide) (by decide), hx3]
  have hs3_x25 : s3.getReg .x25 = BitVec.ofNat 64 pPtr := by
    rw [hs3_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs2_reg .x25 (by decide), hs1_reg .x25 (by decide) (by decide) (by decide), hx25]
  -- 534: SD x3 x10 0x338
  have hf534 := check_fetch_of_chunk hasSlice_chunkM1Query0 7 (.SD .x3 .x10 0x338#12) s3 (by decide) (by decide) hs3_pc
  have hval534 : memoryArgumentsValid s3 (.SD .x3 .x10 0x338#12) = true := by
    simp only [memoryArgumentsValid, memAccess, hs3_x3, signExtend12_ofNat_lt 0x338 (by omega), add_ofNat_eq]
    exact memValid_ld_sd scratchState 0x338 (by unfold scratchState; omega)
      (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
  have h534 := execute_step_base (submission.image .check) s3 false (.SD .x3 .x10 0x338#12) hf534 rfl hval534
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = execInstrBr s3 (.SD .x3 .x10 0x338#12) := ⟨_, rfl⟩
  rw [← hs4_def] at h534
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 535) := by
    rw [hs4_def]; simp only [execInstrBr, setPC_pc', hs3_pc, pc_add_four]
  have hs4_reg : ∀ rg : Reg, s4.getReg rg = s3.getReg rg := fun rg => by
    rw [hs4_def]; simp only [execInstrBr, getReg_setPC', getReg_setMem']
  have hs4_qM : s4.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q := by
    rw [hs4_def]; change (execInstrBr s3 (.SD .x3 .x10 0x338#12)).getMem (BitVec.ofNat 64 (scratchState + 0x338)) = _
    simp only [execInstrBr, getMem_setPC', hs3_x3, signExtend12_ofNat_lt 0x338 (by omega), add_ofNat_eq,
      getMem_setMem_eq', hs3_x10']
  have hs4_mem : ∀ w : Word, w ≠ BitVec.ofNat 64 (scratchState + offSavedQ) → s4.getMem w = s.getMem w :=
    fun w hw => by
      have hw' : w ≠ BitVec.ofNat 64 (scratchState + 0x338) := hw
      rw [hs4_def]; simp only [execInstrBr, getMem_setPC', hs3_x3, signExtend12_ofNat_lt 0x338 (by omega),
        add_ofNat_eq, getMem_setMem_ne' _ _ hw']
      change s3.mem w = s.mem w; rw [hs3_mem, hs2_mem]
  -- 535..543: copy x25 -> 0x420 + ADDI x25 32
  rcases execute_copyDigest_post (submission.image .check) 535 .x25 .x3 0 0x420 pPtr scratchState s4
    (check_slice_of_chunk hasSlice_chunkM1Query0 8 (by decide) (by decide)) hs4_pc
    (by rw [hs4_reg, hs3_x25]) (by rw [hs4_reg, hs3_x3]) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by unfold scratchState; omega) (by omega) (by omega)
    (by omega) (by rw [hMB]; unfold scratchState; omega) (Or.inr (Or.inl (by unfold scratchState at *; omega))) with
    ⟨s5a, hs5a_pc, hs5a_L, hs5a_reg, hs5a_mem, hs5a_ex⟩
  have hf543 := check_fetch_of_chunk hasSlice_chunkM1Query0 16 (.ADDI .x25 .x25 0x20#12) s5a (by decide) (by decide) hs5a_pc
  have h543 := execute_step_base (submission.image .check) s5a false (.ADDI .x25 .x25 0x20#12) hf543 rfl rfl
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = execInstrBr s5a (.ADDI .x25 .x25 0x20#12) := ⟨_, rfl⟩
  rw [← hs5_def] at h543
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 544) := by
    rw [hs5_def]; simp only [execInstrBr, setPC_pc', hs5a_pc, pc_add_four]
  have hs5_mem : s5.mem = s5a.mem := by rw [hs5_def]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have hs5_reg : ∀ rg : Reg, rg ≠ .x25 → s5.getReg rg = s5a.getReg rg := fun rg h25 => by
    rw [hs5_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h25]
  have hs5_x25 : s5.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) := by
    rw [hs5_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hs5a_reg .x25 (by decide), hs4_reg, hs3_x25,
      signExtend12_ofNat_lt 0x20 (by omega), add_ofNat_eq]
  -- 544..552: copy x25 -> 0x440 + ADDI x25 32
  rcases execute_copyDigest_post (submission.image .check) 544 .x25 .x3 0 0x440 (pPtr + 32) scratchState s5
    (check_slice_of_chunk hasSlice_chunkM1Query0 17 (by decide) (by decide)) hs5_pc
    hs5_x25 (by rw [hs5_reg .x3 (by decide), hs5a_reg .x3 (by decide), hs4_reg, hs3_x3])
    (by decide) (by decide) (by omega) (by omega) (by omega) (by unfold scratchState; omega)
    (by omega) (by omega) (by omega) (by rw [hMB]; unfold scratchState; omega)
    (Or.inr (Or.inl (by unfold scratchState at *; omega))) with
    ⟨s6a, hs6a_pc, hs6a_R, hs6a_reg, hs6a_mem, hs6a_ex⟩
  have hf552 := check_fetch_of_chunk hasSlice_chunkM1Query0 25 (.ADDI .x25 .x25 0x20#12) s6a (by decide) (by decide) hs6a_pc
  have h552 := execute_step_base (submission.image .check) s6a false (.ADDI .x25 .x25 0x20#12) hf552 rfl rfl
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = execInstrBr s6a (.ADDI .x25 .x25 0x20#12) := ⟨_, rfl⟩
  rw [← hs6_def] at h552
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 553) := by
    rw [hs6_def]; simp only [execInstrBr, setPC_pc', hs6a_pc, pc_add_four]
  have hs6_mem : s6.mem = s6a.mem := by rw [hs6_def]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have hs6_reg : ∀ rg : Reg, rg ≠ .x25 → s6.getReg rg = s6a.getReg rg := fun rg h25 => by
    rw [hs6_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h25]
  refine ⟨s6, hs6_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs6_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hs6a_reg .x25 (by decide), hs5_x25,
      signExtend12_ofNat_lt 0x20 (by omega), add_ofNat_eq, show pPtr + 32 + 32 = pPtr + 64 by omega]
  · change s6.mem _ = _
    rw [hs6_mem, show s6a.mem _ = s6a.getMem _ from rfl,
        hs6a_mem _ (by left; rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedQ; omega)]; unfold offSavedQ; omega)]
    change s5.mem _ = _
    rw [hs5_mem, show s5a.mem _ = s5a.getMem _ from rfl,
        hs5a_mem _ (by left; rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedQ; omega)]; unfold offSavedQ; omega),
        hs4_qM]
  · change readDigest s6 (scratchState + 0x420) = _
    rw [readDigest_congr s6 s5a _ (fun k hk => by
      change s6.mem _ = s5a.getMem _
      rw [hs6_mem, show s6a.mem _ = s6a.getMem _ from rfl,
          hs6a_mem _ (by left; rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)]
      simp only [MachineState.getMem, hs5_mem]), hs5a_L,
      readDigest_congr s4 s _ (fun k hk => hs4_mem _ (word_ne_of_nat_ne _ _
        (by rw [hMB] at hpHi; omega) (by unfold scratchState offSavedQ; omega) (by unfold offSavedQ at *; omega))),
      Nat.add_zero]
  · change readDigest s6 (scratchState + 0x440) = _
    rw [readDigest_congr s6 s6a _ (fun _ _ => by simp only [MachineState.getMem, hs6_mem]), hs6a_R,
        readDigest_congr s5 s _ (fun k hk => by
          change s5.mem _ = s.getMem _
          rw [hs5_mem, show s5a.mem _ = s5a.getMem _ from rfl,
              hs5a_mem _ (by right; rw [word_toNat_ofNat_lt _ (by rw [hMB] at hpHi; omega)]; omega),
              hs4_mem _ (word_ne_of_nat_ne _ _ (by rw [hMB] at hpHi; omega)
                (by unfold scratchState offSavedQ; omega) (by unfold offSavedQ at *; omega))]),
        Nat.add_zero]
  · intro rg ⟨h1, _, h6, h7, h10, h11, h12, h13, h14, _, _, _, _, _, h25, _, _, _, _⟩
    rw [hs6_reg rg h25, hs6a_reg rg h6, hs5_reg rg h25, hs5a_reg rg h6, hs4_reg,
        hs3_reg rg h6 h7 h10 h12 h13 h14, hs2_reg rg h1, hs1_reg rg h6 h10 h11]
  · intro w hqNe hLR
    change s6.mem w = s.getMem w
    rw [hs6_mem, show s6a.mem w = s6a.getMem w from rfl,
        hs6a_mem w (by unfold offQPairL offQPairR at hLR; omega)]
    change s5.mem w = s.getMem w
    rw [hs5_mem, show s5a.mem w = s5a.getMem w from rfl,
        hs5a_mem w (by unfold offQPairL offQPairR at hLR; omega),
        hs4_mem w hqNe]
  · have h02 := exec_comp_pure (submission.image .check) 5 1 6 5 1 6 s s1 s2 .unfinished h528 h533 rfl rfl
    have h03 := exec_comp_pure (submission.image .check) 6 (extractQuerySteps sl) (6 + extractQuerySteps sl)
      6 (extractQuerySteps sl) (6 + extractQuerySteps sl) s s2 s3 .unfinished h02 hs3_ex rfl rfl
    have h04 := exec_comp_pure (submission.image .check) (6 + extractQuerySteps sl) 1 (7 + extractQuerySteps sl)
      (6 + extractQuerySteps sl) 1 (7 + extractQuerySteps sl) s s3 s4 .unfinished h03 h534 (by omega) (by omega)
    have h45 := exec_comp_pure (submission.image .check) 8 1 9 8 1 9 s4 s5a s5 .unfinished hs5a_ex h543 rfl rfl
    have h56 := exec_comp_pure (submission.image .check) 8 1 9 8 1 9 s5 s6a s6 .unfinished hs6a_ex h552 rfl rfl
    have h46 := exec_comp_pure (submission.image .check) 9 9 18 9 9 18 s4 s5 s6 .unfinished h45 h56 rfl rfl
    exact exec_comp_pure (submission.image .check) (7 + extractQuerySteps sl) 18 (25 + extractQuerySteps sl)
      (7 + extractQuerySteps sl) 18 (25 + extractQuerySteps sl) s s4 s6 .unfinished h04 h46 (by omega) (by omega)

private def queryTailSlInstrs : List Instr :=
  [.LD .x6 .x3 0x330#12, .ADDI .x6 .x6 0x1#12, .SD .x3 .x6 0x330#12, .ADDI .x7 .x0 0x32#12]

private def queryTailMInstrs : List Instr :=
  [.LD .x6 .x3 0x328#12, .ADDI .x6 .x6 0x1#12, .SD .x3 .x6 0x328#12, .ADDI .x7 .x0 0x7#12]

private theorem execute_query_tail (m sl : Nat) (s : MachineState)
    (hm : m < 7) (hsl : sl < 50)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 861))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hmM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 m)
    (hslM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 sl) :
    let steps := if sl + 1 < 50 then 5 else 10
    let nextPc := if sl + 1 < 50 then 528 else if m + 1 < 7 then 527 else 871
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * nextPc) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 (sl + 1) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) =
        BitVec.ofNat 64 (if sl + 1 < 50 then m else m + 1) ∧
      (∀ rg : Reg, rg ≠ .x6 → rg ≠ .x7 → s'.getReg rg = s.getReg rg) ∧
      (∀ w : Word,
        w ≠ BitVec.ofNat 64 (scratchState + offSavedSlice) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedSeedM) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .check) steps s false = pure ⟨.unfinished, s', steps, 0⟩ := by
  dsimp only
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hslM' : s.mem (BitVec.ofNat 64 (scratchState + 0x330)) = BitVec.ofNat 64 sl := hslM
  -- 861..864: queryTailSlInstrs (4 steps)
  have h861 := execute_linear_block (submission.image .check) 861 queryTailSlInstrs s false
    (check_slice_of_chunk hasSlice_chunkM1Query3 76 (by decide) (by decide)) hpc
    (by intro ins h; simp only [queryTailSlInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [queryTailSlInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [queryTailSlInstrs, List.take, List.foldl, List.getElem_cons_zero,
            memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt 0x330 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x330 (by unfold scratchState; omega)
            (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · simp only [queryTailSlInstrs, List.take, List.foldl, List.getElem_cons_succ,
            List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx3,
            signExtend12_ofNat_lt 0x330 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x330 (by unfold scratchState; omega)
            (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = queryTailSlInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show queryTailSlInstrs.length = 4 from rfl, ← hs1_def] at h861
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 865) := by
    simp only [hs1_def, queryTailSlInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_reg : ∀ rg : Reg, rg ≠ .x6 → rg ≠ .x7 → s1.getReg rg = s.getReg rg := fun rg h6 h7 => by
    simp only [hs1_def, queryTailSlInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', getReg_setMem', ne_eq, h6, h7, not_false_eq_true]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 (sl + 1) := by
    simp only [hs1_def, queryTailSlInstrs, List.foldl, execInstrBr, MachineState.getMem,
      getReg_setPC', getReg_setReg_eq', getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq,
      not_false_eq_true, hx3, signExtend12_ofNat_lt 0x330 (by omega), signExtend12_ofNat_lt 1 (by omega),
      add_ofNat_eq, hslM']
  have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 50 := by
    simp only [hs1_def, queryTailSlInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have hs1_mem : ∀ w : Word,
      s1.getMem w = if w = BitVec.ofNat 64 (scratchState + offSavedSlice) then BitVec.ofNat 64 (sl + 1) else s.getMem w :=
    fun w => by
      change s1.mem w = if w = BitVec.ofNat 64 (scratchState + 0x330) then BitVec.ofNat 64 (sl + 1) else s.mem w
      simp only [hs1_def, queryTailSlInstrs, List.foldl, execInstrBr, MachineState.getMem,
        setPC_mem', setReg_mem', getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hx3, signExtend12_ofNat_lt 0x330 (by omega),
        signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq, setMem_mem_eq, hslM']
  -- 865: BNE x6 x7 0x1abc#13 (-> 528)
  have hf865 := check_fetch_of_chunk hasSlice_chunkM1Query3 80 (.BNE .x6 .x7 0x1abc#13) s1 (by decide) (by decide) hs1_pc
  have h865 := execute_step_base (submission.image .check) s1 false (.BNE .x6 .x7 0x1abc#13) hf865 rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.BNE .x6 .x7 0x1abc#13) := ⟨_, rfl⟩
  rw [← hs2_def] at h865
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_def]; dsimp only [execInstrBr]; split <;> exact setPC_mem' _ _
  have hs2_reg : ∀ rg : Reg, s2.getReg rg = s1.getReg rg := fun rg => by
    rw [hs2_def]; dsimp only [execInstrBr]; split <;> exact getReg_setPC' _ _ _
  have h02 := exec_comp_pure (submission.image .check) 4 1 5 4 1 5 s s1 s2 .unfinished h861 h865 rfl rfl
  have hne_sm : (BitVec.ofNat 64 (scratchState + offSavedSeedM) : Word) ≠
      BitVec.ofNat 64 (scratchState + offSavedSlice) :=
    word_ne_of_nat_ne _ _ (by unfold scratchState offSavedSeedM; omega)
      (by unfold scratchState offSavedSlice; omega) (by unfold offSavedSeedM offSavedSlice; omega)
  by_cases hslLt : sl + 1 < 50
  · have hbr865 : BitVec.ofNat 64 (0x1000 + 4 * 865) + signExtend13 0x1abc#13 =
        BitVec.ofNat 64 (0x1000 + 4 * 528) := by decide
    have hne50 : (BitVec.ofNat 64 (sl + 1) != BitVec.ofNat 64 50) = true := by
      rw [bne_iff_ne]; exact word_ne_of_nat_ne _ _ (by omega) (by omega) (by omega)
    refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos hslLt, hs2_def]; simp only [execInstrBr, hs1_x6, hs1_x7, hne50, ↓reduceIte, setPC_pc', hs1_pc, hbr865]
    · change s2.mem _ = _; rw [hs2_mem, show s1.mem _ = s1.getMem _ from rfl, hs1_mem]; simp only [↓reduceIte]
    · rw [if_pos hslLt]; change s2.mem _ = _
      rw [hs2_mem, show s1.mem _ = s1.getMem _ from rfl, hs1_mem, if_neg hne_sm, hmM]
    · intro rg h6 h7; rw [hs2_reg, hs1_reg rg h6 h7]
    · intro w hwS _; change s2.mem w = s.getMem w
      rw [hs2_mem, show s1.mem w = s1.getMem w from rfl, hs1_mem, if_neg hwS]
    · rw [if_pos hslLt]; exact h02
  · have hsl50 : sl + 1 = 50 := by omega
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 866) := by
      rw [hs2_def]; simp only [execInstrBr, hs1_x6, hs1_x7, hsl50, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, setPC_pc', hs1_pc, pc_add_four]
    have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs2_reg, hs1_reg .x3 (by decide) (by decide), hx3]
    have hs2_mM : s2.mem (BitVec.ofNat 64 (scratchState + 0x328)) = BitVec.ofNat 64 m := by
      rw [hs2_mem, show s1.mem _ = s1.getMem _ from rfl, hs1_mem]
      change (if BitVec.ofNat 64 (scratchState + offSavedSeedM) = _ then _ else _) = _
      rw [if_neg hne_sm]; exact hmM
    -- 866..869: queryTailMInstrs (4 steps)
    have h866 := execute_linear_block (submission.image .check) 866 queryTailMInstrs s2 false
      (check_slice_of_chunk hasSlice_chunkM1Query3 81 (by decide) (by decide)) hs2_pc
      (by intro ins h; simp only [queryTailMInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [queryTailMInstrs, List.length_cons, List.length_nil] at hk
          interval_cases k
          · simp only [queryTailMInstrs, List.take, List.foldl, List.getElem_cons_zero,
              memoryArgumentsValid, memAccess, hs2_x3, signExtend12_ofNat_lt 0x328 (by omega), add_ofNat_eq]
            exact memValid_ld_sd scratchState 0x328 (by unfold scratchState; omega)
              (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
          · rfl
          · simp only [queryTailMInstrs, List.take, List.foldl, List.getElem_cons_succ,
              List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
              getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3,
              signExtend12_ofNat_lt 0x328 (by omega), add_ofNat_eq]
            exact memValid_ld_sd scratchState 0x328 (by unfold scratchState; omega)
              (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
          · rfl)
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = queryTailMInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
    rw [show queryTailMInstrs.length = 4 from rfl, ← hs3_def] at h866
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 870) := by
      simp only [hs3_def, queryTailMInstrs, List.foldl, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
    have hs3_reg : ∀ rg : Reg, rg ≠ .x6 → rg ≠ .x7 → s3.getReg rg = s2.getReg rg := fun rg h6 h7 => by
      simp only [hs3_def, queryTailMInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', getReg_setMem', ne_eq, h6, h7, not_false_eq_true]
    have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 (m + 1) := by
      simp only [hs3_def, queryTailMInstrs, List.foldl, execInstrBr, MachineState.getMem,
        getReg_setPC', getReg_setReg_eq', getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq,
        not_false_eq_true, hs2_x3, signExtend12_ofNat_lt 0x328 (by omega), signExtend12_ofNat_lt 1 (by omega),
        add_ofNat_eq, hs2_mM]
    have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 7 := by
      simp only [hs3_def, queryTailMInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
    have hs3_mem : ∀ w : Word,
        s3.getMem w = if w = BitVec.ofNat 64 (scratchState + offSavedSeedM) then BitVec.ofNat 64 (m + 1) else s2.getMem w :=
      fun w => by
        change s3.mem w = if w = BitVec.ofNat 64 (scratchState + 0x328) then BitVec.ofNat 64 (m + 1) else s2.mem w
        simp only [hs3_def, queryTailMInstrs, List.foldl, execInstrBr, MachineState.getMem,
          setPC_mem', setReg_mem', getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
          ne_eq, reduceCtorEq, not_false_eq_true, hs2_x3, signExtend12_ofNat_lt 0x328 (by omega),
          signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq, setMem_mem_eq, hs2_mM]
    -- 870: BNE x6 x7 0x1aa4#13 (-> 527)
    have hf870 := check_fetch_of_chunk hasSlice_chunkM1Query3 85 (.BNE .x6 .x7 0x1aa4#13) s3 (by decide) (by decide) hs3_pc
    have h870 := execute_step_base (submission.image .check) s3 false (.BNE .x6 .x7 0x1aa4#13) hf870 rfl rfl
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = execInstrBr s3 (.BNE .x6 .x7 0x1aa4#13) := ⟨_, rfl⟩
    rw [← hs4_def] at h870
    have hs4_mem : s4.mem = s3.mem := by rw [hs4_def]; dsimp only [execInstrBr]; split <;> exact setPC_mem' _ _
    have hs4_reg : ∀ rg : Reg, s4.getReg rg = s3.getReg rg := fun rg => by
      rw [hs4_def]; dsimp only [execInstrBr]; split <;> exact getReg_setPC' _ _ _
    have hbr870 : BitVec.ofNat 64 (0x1000 + 4 * 870) + signExtend13 0x1aa4#13 =
        BitVec.ofNat 64 (0x1000 + 4 * 527) := by decide
    have h24 := exec_comp_pure (submission.image .check) 4 1 5 4 1 5 s2 s3 s4 .unfinished h866 h870 rfl rfl
    have h04 := exec_comp_pure (submission.image .check) 5 5 10 5 5 10 s s2 s4 .unfinished h02 h24 rfl rfl
    refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg hslLt, hs4_def]; simp only [execInstrBr, hs3_x6, hs3_x7, hs3_pc]
      by_cases hmLt : m + 1 < 7
      · have hne7 : (BitVec.ofNat 64 (m + 1) != BitVec.ofNat 64 7) = true := by
          rw [bne_iff_ne]; exact word_ne_of_nat_ne _ _ (by omega) (by omega) (by omega)
        rw [if_pos hmLt, if_pos hne7]; simp only [setPC_pc', hbr870]
      · have hm7 : m + 1 = 7 := by omega
        rw [if_neg hmLt, hm7]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc', pc_add_four]
    · change s4.mem _ = _
      rw [hs4_mem, show s3.mem _ = s3.getMem _ from rfl, hs3_mem, if_neg (Ne.symm hne_sm)]
      change s2.mem _ = _
      rw [hs2_mem, show s1.mem _ = s1.getMem _ from rfl, hs1_mem]; simp only [↓reduceIte]
    · rw [if_neg hslLt]; change s4.mem _ = _
      rw [hs4_mem, show s3.mem _ = s3.getMem _ from rfl, hs3_mem]; simp only [↓reduceIte]
    · intro rg h6 h7; rw [hs4_reg, hs3_reg rg h6 h7, hs2_reg, hs1_reg rg h6 h7]
    · intro w hwS hwM
      change s4.mem w = s.getMem w
      rw [hs4_mem, show s3.mem w = s3.getMem w from rfl, hs3_mem, if_neg hwM]
      change s2.mem w = s.getMem w
      rw [hs2_mem, show s1.mem w = s1.getMem w from rfl, hs1_mem, if_neg hwS]
    · rw [if_neg hslLt]; exact h04

/-! ## 6. Single Query Verification (`528 → 528 / 527 / 871` or `.failure`) -/

private def finalCmpImms : Fin 4 → BitVec 13 :=
  ![0xe0#13, 0xd4#13, 0xc8#13, 0xbc#13]

private def lvl1CmpImms : Fin 4 → BitVec 13 := ![0x3d4#13, 0x3c8#13, 0x3bc#13, 0x3b0#13]
private def lvl2CmpImms : Fin 4 → BitVec 13 := ![0x284#13, 0x278#13, 0x26c#13, 0x260#13]
private def lvl3CmpImms : Fin 4 → BitVec 13 := ![0x134#13, 0x128#13, 0x11c#13, 0x110#13]

private theorem q_bit_eq_16 (q : Nat) (hq : q < 32) :
    ((BitVec.ofNat 64 q &&& BitVec.ofNat 64 16) != (0#64 : Word)) = decide (16 ≤ q) := by
  interval_cases q <;> decide

private theorem q_bit_eq_8 (q : Nat) (hq : q < 32) :
    ((BitVec.ofNat 64 q &&& BitVec.ofNat 64 8) != (0#64 : Word)) = decide (8 ≤ q % 16) := by
  interval_cases q <;> decide

private theorem q_bit_eq_4 (q : Nat) (hq : q < 32) :
    ((BitVec.ofNat 64 q &&& BitVec.ofNat 64 4) != (0#64 : Word)) = decide (4 ≤ q % 8) := by
  interval_cases q <;> decide

private theorem q_mask_15 (q : Nat) (hq : q < 32) :
    (BitVec.ofNat 64 q &&& BitVec.ofNat 64 15) = BitVec.ofNat 64 (q % bfCodeLen 2) := by
  unfold bfCodeLen; interval_cases q <;> decide

private theorem q_mask_7 (q : Nat) (hq : q < 32) :
    (BitVec.ofNat 64 q &&& BitVec.ofNat 64 7) = BitVec.ofNat 64 (q % bfCodeLen 3) := by
  unfold bfCodeLen; interval_cases q <;> decide

private theorem q_mask_3 (q : Nat) (hq : q < 32) :
    (BitVec.ofNat 64 q &&& BitVec.ofNat 64 3) = BitVec.ofNat 64 (q % bfCodeLen 4) := by
  unfold bfCodeLen; interval_cases q <;> decide

private def checkM1L01MaxSteps : Nat := 450 + 2 * bfFoldPairStepCount
private def checkM1L23MaxSteps : Nat := 310 + 2 * bfFoldPairStepCount
private def checkM1L01MaxCycles : Nat := 439 + 11 * COMPRESSION_CYCLES + 2 * bfFoldPairStepCount
private def checkM1L23MaxCycles : Nat := 303 + 7 * COMPRESSION_CYCLES + 2 * bfFoldPairStepCount

private theorem execute_one_query_L01 {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (mIdx sl pPtr fuel : Nat)
    (rt rt1 r1 r2 seed : Digest) (s : MachineState)
    (hm : mIdx < 7) (hsl : sl < 50)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 1152 ≤ pPtr)
    (hpHi : pPtr + bfQueryBytes ≤ MEMORY_BYTES)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 528))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hmM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 mIdx)
    (hslM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 sl)
    (hseed : readDigest s (scratchState + offSeeds + 32 * mIdx) = seed)
    (hrt : readDigest s (scratchState + offRT) = rt)
    (hrt1 : readDigest s (scratchState + offRT1) = rt1)
    (hr1 : readDigest s (scratchState + offR1) = r1)
    (hr2 : readDigest s (scratchState + offR2) = r2)
    (htw : HasTwiddles (submission.image .check) s) :
    let q := extractSeedSlice seed ⟨sl, hsl⟩
    let qp := readBaseFoldQueryProof s pPtr
    let v1 := gfToDigest (bfFoldPair 0 q.val (digestToGF qp.L0) (digestToGF qp.R0) (digestToGF r1))
    let p1 := placePair v1 qp.coset1 (decide (16 ≤ q.val))
    let v2 := gfToDigest (bfFoldPair 1 (q.val % 16) (digestToGF p1.1) (digestToGF p1.2) (digestToGF r2))
    let p2 := placePair v2 qp.coset2 (decide (8 ≤ q.val % 16))
    let ok01 := climbPath compress (combine compress qp.L0 qp.R0) q.val qp.sib0 = rt ∧
                climbPath compress (combine compress p1.1 p1.2) (q.val % 16) qp.sib1 = rt1
    (ok01 →
      ∃ s' steps cy,
        steps ≤ checkM1L01MaxSteps ∧
        cy ≤ checkM1L01MaxCycles ∧
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 718) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 416) ∧
        s'.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q.val ∧
        s'.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 mIdx ∧
        s'.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 sl ∧
        readDigest s' (scratchState + offQPairL) = p2.1 ∧
        readDigest s' (scratchState + offQPairR) = p2.2 ∧
        HasTwiddles (submission.image .check) s' ∧
        (∀ rg : Reg, CheckM1QueriesPresReg rg → s'.getReg rg = s.getReg rg) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        (∀ w : Word, scratchState + 512 ≤ w.toNat → w.toNat < scratchState + 768 → s'.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .check) steps s false) =
          pure ⟨.unfinished, s', cy, 11⟩) ∧
    (¬ ok01 →
      ∃ s' cy qc,
        cy ≤ checkM1L01MaxCycles ∧ qc ≤ 11 ∧
        simulateQ impl (execute (submission.image .check) (checkM1L01MaxSteps + fuel) s false) =
          pure ⟨.failure, s', cy, qc⟩) := by
  dsimp only
  set q := extractSeedSlice seed ⟨sl, hsl⟩
  set qp := readBaseFoldQueryProof s pPtr
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hqB : bfQueryBytes = 608 := rfl
  have hqLt : q.val < 32 := q.isLt
  -- Step 1: Query header (528..552)
  rcases execute_query_header mIdx sl pPtr seed s hm hsl hpA hpLo (by rw [hqB] at hpHi; omega)
    hpc hx3 hx25 hmM hslM hseed with
    ⟨s1, hs1_pc, hs1_x25, hs1_qM, hs1_L0, hs1_R0, hs1_reg, hs1_mem, hs1_ex⟩
  have hs1_pres_lo : ∀ off, off + 32 ≤ 384 → readDigest s1 (scratchState + off) = readDigest s (scratchState + off) :=
    fun off hoff => readDigest_congr s1 s _ (fun k hk => hs1_mem _
      (word_ne_of_nat_ne _ _ (by unfold scratchState; omega) (by unfold scratchState offSavedQ; omega) (by unfold offSavedQ; omega))
      (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold offQPairL; omega)))
  have hs1_pres_pf : ∀ off, off + 32 ≤ 608 → readDigest s1 (pPtr + off) = readDigest s (pPtr + off) :=
    fun off hoff => readDigest_congr s1 s _ (fun k hk => hs1_mem _
      (word_ne_of_nat_ne _ _ (by rw [hqB, hMB] at hpHi; omega) (by unfold scratchState offSavedQ; omega) (by unfold offSavedQ at *; omega))
      (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; unfold offQPairR; omega)))
  have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs1_reg .x3 (by unfold CheckM1QueriesPresReg; decide), hx3]
  have hs1_x21 : s1.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs1_reg .x21 (by unfold CheckM1QueriesPresReg; decide), hx21]
  have hs1_tw : HasTwiddles (submission.image .check) s1 :=
    hasTwiddles_of_mem_eq s s1 htw
      (hs1_reg .x2 (by unfold CheckM1QueriesPresReg; decide))
      (fun w hw => hs1_mem w
        (fun he => by rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedQ; omega)] at hw; unfold offSavedQ at hw; omega)
        (Or.inr (by unfold offQPairR; omega)))
  -- Step 2: Level 0 (553..596)
  rcases execute_level0 impl compress hcomp q.val (pPtr + 64) 0
    qp.L0 qp.R0 rt r1 s1 hqLt (by omega) (by omega) (by rw [hqB] at hpHi; omega)
    hs1_pc hs1_x3 hs1_x21 hs1_x25 hs1_qM hs1_L0 hs1_R0
    (by rw [hs1_pres_lo offRT (by unfold offRT; omega), hrt])
    (by rw [hs1_pres_lo offR1 (by unfold offR1; omega), hr1]) hs1_tw with ⟨hL0_ok, hL0_fail⟩
  have hs1_sib0 : ((List.range 5).map fun d => readDigest s1 (pPtr + 64 + 32 * d)) = qp.sib0 := by
    dsimp only [qp, readBaseFoldQueryProof]; apply List.map_congr_left; intro d hd; rw [List.mem_range] at hd
    rw [show pPtr + 64 + 32 * d = pPtr + (64 + 32 * d) by omega, hs1_pres_pf _ (by omega)]
  rw [hs1_sib0] at hL0_ok hL0_fail
  by_cases h0eq : climbPath compress (combine compress qp.L0 qp.R0) q.val qp.sib0 = rt
  · rcases hL0_ok h0eq with
      ⟨s2, hs2_pc, hs2_x25, hs2_v1, hs2_tw, hs2_reg, hs2_mem, hs2_sd, hs2_sv, hs2_sim⟩
    set v1 := gfToDigest (bfFoldPair 0 q.val (digestToGF qp.L0) (digestToGF qp.R0) (digestToGF r1))
    set p1 := placePair v1 qp.coset1 (decide (16 ≤ q.val))
    have h02_sim := sim_comp_ps impl (submission.image .check) (25 + extractQuerySteps sl)
      (44 + climbSteps q.val 5 + bfFoldPairStepCount)
      (69 + extractQuerySteps sl + climbSteps q.val 5 + bfFoldPairStepCount)
      (25 + extractQuerySteps sl) (43 + COMPRESSION_CYCLES + climbCycles q.val 5 + bfFoldPairStepCount)
      (68 + COMPRESSION_CYCLES + extractQuerySteps sl + climbCycles q.val 5 + bfFoldPairStepCount)
      6 s s1 s2 .unfinished hs1_ex hs2_sim (by omega) (by omega)
    have hs2_mem_s : ∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
        s2.getMem w = s.getMem w := fun w hC hS => by
      rw [hs2_mem w hC hS, hs1_mem w (fun he => by
        rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedQ; omega)] at hS; unfold offSavedQ at hS; omega)
        (by unfold offQPairL offQPairR; omega)]
    have hs2_pf : ∀ off, off + 32 ≤ 608 → readDigest s2 (pPtr + off) = readDigest s (pPtr + off) :=
      fun off hoff => readDigest_congr s2 s _ (fun k hk => hs2_mem_s _
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; unfold scratchCompress scratchState at *; omega))
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; omega)))
    have hs2_lo : ∀ off, off + 32 ≤ 384 → readDigest s2 (scratchState + off) = readDigest s (scratchState + off) :=
      fun off hoff => readDigest_congr s2 s _ (fun k hk => hs2_mem_s _
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega))
        (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)))
    have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs2_reg .x3 (by unfold CheckM1QueriesPresReg; decide), hs1_x3]
    have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 scratchCompress := by rw [hs2_reg .x21 (by unfold CheckM1QueriesPresReg; decide), hs1_x21]
    -- PlacePair 0->1 (597..633)
    rcases execute_placePair 597 16 q.val (pPtr + 224) (decide (16 ≤ q.val)) v1 qp.coset1 s2
      (by omega) hqLt (q_bit_eq_16 q.val hqLt) (by omega) (by omega) (by rw [hqB] at hpHi; omega)
      (check_slice_of_chunk hasSlice_chunkM1Query0 70 (by decide) (by decide))
      (check_slice_of_chunk hasSlice_chunkM1Query1 0 (by decide) (by decide))
      (by decide) (by decide) hs2_pc hs2_x3
      (by rw [hs2_x25, show pPtr + 64 + 160 = pPtr + 224 by omega])
      (by rw [hs2_sv offSavedQ (by unfold offSavedQ; omega) (by unfold offSavedQ; omega), hs1_qM])
      hs2_v1 (hs2_pf 224 (by omega)) with
      ⟨s3, hs3_pc, hs3_x25, hs3_L1, hs3_R1, hs3_reg, hs3_mem, hs3_ex⟩
    set pp0 := if decide (16 ≤ q.val) then 21 else 20
    have hpp0_le : pp0 ≤ 21 := by dsimp only [pp0]; split <;> omega
    have h03_sim := sim_comp_sp impl (submission.image .check)
      (69 + extractQuerySteps sl + climbSteps q.val 5 + bfFoldPairStepCount) pp0
      (69 + pp0 + extractQuerySteps sl + climbSteps q.val 5 + bfFoldPairStepCount)
      (68 + COMPRESSION_CYCLES + extractQuerySteps sl + climbCycles q.val 5 + bfFoldPairStepCount) pp0
      (68 + pp0 + COMPRESSION_CYCLES + extractQuerySteps sl + climbCycles q.val 5 + bfFoldPairStepCount)
      6 s s2 s3 .unfinished h02_sim hs3_ex (by omega) (by omega)
    have hs3_mem_s : ∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
        s3.getMem w = s.getMem w := fun w hC hS => by
      rw [hs3_mem w (by unfold offQPairL offQPairR; omega), hs2_mem_s w hC hS]
    have hs3_pf : ∀ off, off + 32 ≤ 608 → readDigest s3 (pPtr + off) = readDigest s (pPtr + off) :=
      fun off hoff => readDigest_congr s3 s _ (fun k hk => hs3_mem_s _
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; unfold scratchCompress scratchState at *; omega))
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; omega)))
    have hs3_lo : ∀ off, off + 32 ≤ 384 → readDigest s3 (scratchState + off) = readDigest s (scratchState + off) :=
      fun off hoff => readDigest_congr s3 s _ (fun k hk => hs3_mem_s _
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega))
        (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)))
    have hs3_sv : ∀ off, 808 ≤ off → off ≤ 824 →
        s3.getMem (BitVec.ofNat 64 (scratchState + off)) = s1.getMem (BitVec.ofNat 64 (scratchState + off)) :=
      fun off hlo hhi => by
        rw [hs3_mem _ (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold offQPairL; omega)),
            hs2_sv off hlo hhi]
    have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs3_reg .x3 (by decide) (by decide), hs2_x3]
    have hs3_x21 : s3.getReg .x21 = BitVec.ofNat 64 scratchCompress := by rw [hs3_reg .x21 (by decide) (by decide), hs2_x21]
    have hs3_tw : HasTwiddles (submission.image .check) s3 :=
      hasTwiddles_of_mem_eq s2 s3 hs2_tw
        (hs3_reg .x2 (by decide) (by decide))
        (fun w hw => hs3_mem w (Or.inr (by unfold offQPairR; omega)))
    -- Level 1 (634..680)
    rcases execute_level_pos impl compress hcomp 1 634 offRT1 offR2 0x100 15 q.val (pPtr + 256)
      0 lvl1CmpImms 0xa00#21 0x734#21 p1.1 p1.2 rt1 r2 s3
      (by omega) (by omega) hqLt (by omega) (by omega) (q_mask_15 q.val hqLt) (by unfold bfCodeLen; omega)
      ⟨by unfold offRT1; omega, by unfold offRT1 offTmpA; omega⟩
      ⟨by unfold offR2; omega, by unfold offR2 offTmpA; omega⟩
      (by omega) (by omega) (by rw [hqB] at hpHi; omega) (by decide)
      (check_slice_of_chunk hasSlice_chunkM1Query1 17 (by decide) (by decide))
      (check_slice_of_chunk hasSlice_chunkM1Query1 39 (by decide) (by decide))
      (check_slice_of_chunk hasSlice_chunkM1Query1 42 (by decide) (by decide)) (by decide)
      (check_slice_of_chunk hasSlice_chunkM1Query1 43 (by decide) (by decide))
      (fun k => by fin_cases k <;> decide)
      (check_slice_of_chunk hasSlice_chunkM1Query1 55 (by decide) (by decide))
      (check_slice_of_chunk hasSlice_chunkM1Query1 63 (by decide) (by decide)) (by decide)
      hs3_pc hs3_x3 hs3_x21 (by rw [hs3_x25, show pPtr + 224 + 32 = pPtr + 256 by omega])
      (by rw [hs3_sv offSavedQ (by unfold offSavedQ; omega) (by unfold offSavedQ; omega), hs1_qM])
      hs3_L1 hs3_R1
      (by rw [hs3_lo offRT1 (by unfold offRT1; omega), hrt1])
      (by rw [hs3_lo offR2 (by unfold offR2; omega), hr2]) hs3_tw with ⟨hL1_ok, hL1_fail⟩
    have hs3_sib1 : ((List.range 4).map fun d => readDigest s3 (pPtr + 256 + 32 * d)) = qp.sib1 := by
      dsimp only [qp, readBaseFoldQueryProof]; apply List.map_congr_left; intro d hd; rw [List.mem_range] at hd
      rw [show pPtr + 256 + 32 * d = pPtr + (256 + 32 * d) by omega, hs3_pf _ (by omega)]
    rw [show 5 - 1 = 4 from rfl, show bfCodeLen 2 = 16 from rfl, hs3_sib1] at hL1_ok hL1_fail
    by_cases h1eq : climbPath compress (combine compress p1.1 p1.2) (q.val % 16) qp.sib1 = rt1
    · constructor
      · intro _
        rcases hL1_ok h1eq with
          ⟨s4, hs4_pc, hs4_x25, hs4_v2, hs4_tw, hs4_reg, hs4_mem, hs4_sd, hs4_sv, hs4_sim⟩
        set v2 := gfToDigest (bfFoldPair 1 (q.val % 16) (digestToGF p1.1) (digestToGF p1.2) (digestToGF r2))
        set st04 := 116 + pp0 + extractQuerySteps sl + climbSteps q.val 5 + climbSteps (q.val % 16) 4 + 2 * bfFoldPairStepCount
        set cy04 := 114 + pp0 + 2 * COMPRESSION_CYCLES + extractQuerySteps sl + climbCycles q.val 5 + climbCycles (q.val % 16) 4 + 2 * bfFoldPairStepCount
        have h04_sim := sim_comp_ss impl (submission.image .check)
          (69 + pp0 + extractQuerySteps sl + climbSteps q.val 5 + bfFoldPairStepCount)
          (47 + climbSteps (q.val % 16) 4 + bfFoldPairStepCount) st04
          (68 + pp0 + COMPRESSION_CYCLES + extractQuerySteps sl + climbCycles q.val 5 + bfFoldPairStepCount)
          (46 + COMPRESSION_CYCLES + climbCycles (q.val % 16) 4 + bfFoldPairStepCount) cy04
          6 5 11 s s3 s4 .unfinished h03_sim hs4_sim (by omega) (by omega) rfl
        have hs4_mem_s : ∀ w : Word,
            (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
            (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
            s4.getMem w = s.getMem w := fun w hC hS => by rw [hs4_mem w hC hS, hs3_mem_s w hC hS]
        have hs4_pf : ∀ off, off + 32 ≤ 608 → readDigest s4 (pPtr + off) = readDigest s (pPtr + off) :=
          fun off hoff => readDigest_congr s4 s _ (fun k hk => hs4_mem_s _
            (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; unfold scratchCompress scratchState at *; omega))
            (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; omega)))
        have hs4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs4_reg .x3 (by unfold CheckM1QueriesPresReg; decide), hs3_x3]
        -- PlacePair 1->2 (681..717)
        rcases execute_placePair 681 8 q.val (pPtr + 384) (decide (8 ≤ q.val % 16)) v2 qp.coset2 s4
          (by omega) hqLt (q_bit_eq_8 q.val hqLt) (by omega) (by omega) (by rw [hqB] at hpHi; omega)
          (check_slice_of_chunk hasSlice_chunkM1Query1 64 (by decide) (by decide))
          (check_slice_of_chunk hasSlice_chunkM1Query2 0 (by decide) (by decide))
          (by decide) (by decide) hs4_pc hs4_x3
          (by rw [hs4_x25, show pPtr + 256 + 32 * 4 = pPtr + 384 by omega])
          (by rw [hs4_sv offSavedQ (by unfold offSavedQ; omega) (by unfold offSavedQ; omega),
                  hs3_sv offSavedQ (by unfold offSavedQ; omega) (by unfold offSavedQ; omega), hs1_qM])
          hs4_v2 (hs4_pf 384 (by omega)) with
          ⟨s5, hs5_pc, hs5_x25, hs5_L2, hs5_R2, hs5_reg, hs5_mem, hs5_ex⟩
        set pp1 := if decide (8 ≤ q.val % 16) then 21 else 20
        have hpp1_le : pp1 ≤ 21 := by dsimp only [pp1]; split <;> omega
        have h05_sim := sim_comp_sp impl (submission.image .check) st04 pp1 (st04 + pp1) cy04 pp1 (cy04 + pp1)
          11 s s4 s5 .unfinished h04_sim hs5_ex rfl rfl
        have hs5_sv : ∀ off, 808 ≤ off → off ≤ 824 →
            s5.getMem (BitVec.ofNat 64 (scratchState + off)) = s1.getMem (BitVec.ofNat 64 (scratchState + off)) :=
          fun off hlo hhi => by
            rw [hs5_mem _ (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold offQPairL; omega)),
                hs4_sv off hlo hhi, hs3_sv off hlo hhi]
        have hc0 := climbSteps_le q.val 5; have hc1 := climbSteps_le (q.val % 16) 4
        have hy0 := climbCycles_le q.val 5; have hy1 := climbCycles_le (q.val % 16) 4
        have heq := extractQuerySteps_le sl
        refine ⟨s5, st04 + pp1, cy04 + pp1,
          by dsimp only [st04, checkM1L01MaxSteps]; omega,
          by dsimp only [cy04, checkM1L01MaxCycles]; omega,
          hs5_pc, by rw [hs5_x25, show pPtr + 384 + 32 = pPtr + 416 by omega],
          by rw [hs5_sv offSavedQ (by unfold offSavedQ; omega) (by unfold offSavedQ; omega), hs1_qM],
          by rw [hs5_sv offSavedSeedM (by unfold offSavedSeedM; omega) (by unfold offSavedSeedM; omega),
                 hs1_mem _ (word_ne_of_nat_ne _ _ (by unfold scratchState offSavedSeedM; omega)
                   (by unfold scratchState offSavedQ; omega) (by unfold offSavedSeedM offSavedQ; omega))
                   (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedSeedM; omega)]; unfold offSavedSeedM offQPairL; omega)), hmM],
          by rw [hs5_sv offSavedSlice (by unfold offSavedSlice; omega) (by unfold offSavedSlice; omega),
                 hs1_mem _ (word_ne_of_nat_ne _ _ (by unfold scratchState offSavedSlice; omega)
                   (by unfold scratchState offSavedQ; omega) (by unfold offSavedSlice offSavedQ; omega))
                   (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedSlice; omega)]; unfold offSavedSlice offQPairL; omega)), hslM],
          hs5_L2, hs5_R2,
          hasTwiddles_of_mem_eq s4 s5 hs4_tw (hs5_reg .x2 (by decide) (by decide))
            (fun w hw => hs5_mem w (Or.inr (by unfold offQPairR; omega))),
          fun rg hrg => by
            have h6 : rg ≠ .x6 := hrg.2.2.1
            have h25 : rg ≠ .x25 := hrg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            rw [hs5_reg rg h6 h25, hs4_reg rg hrg, hs3_reg rg h6 h25, hs2_reg rg hrg, hs1_reg rg hrg],
          fun w hC hS => by rw [hs5_mem w (by unfold offQPairL offQPairR; omega), hs4_mem_s w hC hS],
          fun w hlo hhi => by
            rw [hs5_mem w (Or.inl (by unfold offQPairL; omega)), hs4_sd w hlo hhi,
                hs3_mem w (Or.inl (by unfold offQPairL; omega)), hs2_sd w hlo hhi,
                hs1_mem w (fun he => by rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedQ; omega)] at hhi; unfold offSavedQ at hhi; omega)
                  (Or.inl (by unfold offQPairL; omega))],
          h05_sim⟩
      · intro hnot; exact absurd ⟨h0eq, h1eq⟩ hnot
    · constructor
      · intro ⟨_, h1⟩; exact absurd h1 h1eq
      · intro _
        rcases hL1_fail h1eq with ⟨s4, cy, hcy, hs4_sim⟩
        have hsim := sim_comp_ss impl (submission.image .check)
          (69 + pp0 + extractQuerySteps sl + climbSteps q.val 5 + bfFoldPairStepCount)
          (41 + climbSteps (q.val % 16) 4 + 0)
          (110 + pp0 + extractQuerySteps sl + climbSteps q.val 5 + climbSteps (q.val % 16) 4 + bfFoldPairStepCount)
          (68 + pp0 + COMPRESSION_CYCLES + extractQuerySteps sl + climbCycles q.val 5 + bfFoldPairStepCount)
          cy (68 + pp0 + COMPRESSION_CYCLES + extractQuerySteps sl + climbCycles q.val 5 + bfFoldPairStepCount + cy)
          6 5 11 s s3 s4 .failure h03_sim hs4_sim (by omega) rfl rfl
        have hc0 := climbSteps_le q.val 5; have hc1 := climbSteps_le (q.val % 16) 4
        have hy0 := climbCycles_le q.val 5; have hy1 := climbCycles_le (q.val % 16) 4
        have heq := extractQuerySteps_le sl
        exact ⟨s4, 68 + pp0 + COMPRESSION_CYCLES + extractQuerySteps sl + climbCycles q.val 5 + bfFoldPairStepCount + cy, 11,
          by dsimp only [checkM1L01MaxCycles]; omega, by omega,
          sim_fail_pad impl (submission.image .check)
            (110 + pp0 + extractQuerySteps sl + climbSteps q.val 5 + climbSteps (q.val % 16) 4 + bfFoldPairStepCount)
            (checkM1L01MaxSteps + fuel) _ 11 s s4 hsim
            (by dsimp only [checkM1L01MaxSteps]; omega)⟩
  · constructor
    · intro ⟨h0, _⟩; exact absurd h0 h0eq
    · intro _
      rcases hL0_fail h0eq with ⟨s2, cy, hcy, hs2_sim⟩
      have hsim := sim_comp_ps impl (submission.image .check)
        (25 + extractQuerySteps sl) (40 + climbSteps q.val 5 + 0)
        (65 + extractQuerySteps sl + climbSteps q.val 5)
        (25 + extractQuerySteps sl) cy (25 + extractQuerySteps sl + cy) 6 s s1 s2 .failure
        hs1_ex hs2_sim (by omega) rfl
      have hc0 := climbSteps_le q.val 5
      have hy0 := climbCycles_le q.val 5
      have heq := extractQuerySteps_le sl
      exact ⟨s2, 25 + extractQuerySteps sl + cy, 6,
        by dsimp only [checkM1L01MaxCycles]; omega, by omega,
        sim_fail_pad impl (submission.image .check)
          (65 + extractQuerySteps sl + climbSteps q.val 5) (checkM1L01MaxSteps + fuel)
          (25 + extractQuerySteps sl + cy) 6 s s2 hsim
          (by dsimp only [checkM1L01MaxSteps]; omega)⟩

private theorem execute_one_query_L23 {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (mIdx sl qVal pPtr fuel : Nat)
    (rt2 rt3 zeta' r3 r4 L2 R2 : Digest) (qp : BaseFoldQueryProof) (s : MachineState)
    (hm : mIdx < 7) (hsl : sl < 50) (hqLt : qVal < 32)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 1152 ≤ pPtr)
    (hpHi : pPtr + bfQueryBytes ≤ MEMORY_BYTES)
    (hqp : qp = readBaseFoldQueryProof s pPtr)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 718))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 (pPtr + 416))
    (hqM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 qVal)
    (hmM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 mIdx)
    (hslM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 sl)
    (hL2 : readDigest s (scratchState + offQPairL) = L2)
    (hR2 : readDigest s (scratchState + offQPairR) = R2)
    (hrt2 : readDigest s (scratchState + offRT2) = rt2)
    (hrt3 : readDigest s (scratchState + offRT3) = rt3)
    (hzeta : readDigest s (scratchState + offZeta) = zeta')
    (hr3 : readDigest s (scratchState + offR3) = r3)
    (hr4 : readDigest s (scratchState + offR4) = r4)
    (htw : HasTwiddles (submission.image .check) s) :
    let v3 := gfToDigest (bfFoldPair 2 (qVal % 8) (digestToGF L2) (digestToGF R2) (digestToGF r3))
    let p3 := placePair v3 qp.coset3 (decide (4 ≤ qVal % 8))
    let v4 := gfToDigest (bfFoldPair 3 (qVal % 4) (digestToGF p3.1) (digestToGF p3.2) (digestToGF r4))
    let ok23 := climbPath compress (combine compress L2 R2) (qVal % 8) qp.sib2 = rt2 ∧
                climbPath compress (combine compress p3.1 p3.2) (qVal % 4) qp.sib3 = rt3 ∧
                v4 = zeta'
    let nextPc := if sl + 1 < 50 then 528 else if mIdx + 1 < 7 then 527 else 871
    (ok23 →
      ∃ s' steps cy,
        steps ≤ checkM1L23MaxSteps ∧
        cy ≤ checkM1L23MaxCycles ∧
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * nextPc) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (pPtr + bfQueryBytes) ∧
        s'.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 (sl + 1) ∧
        s'.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) =
          BitVec.ofNat 64 (if sl + 1 < 50 then mIdx else mIdx + 1) ∧
        HasTwiddles (submission.image .check) s' ∧
        (∀ rg : Reg, CheckM1QueriesPresReg rg → s'.getReg rg = s.getReg rg) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        (∀ w : Word, scratchState + 512 ≤ w.toNat → w.toNat < scratchState + 768 → s'.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .check) steps s false) =
          pure ⟨.unfinished, s', cy, 7⟩) ∧
    (¬ ok23 →
      ∃ s' cy qc,
        cy ≤ checkM1L23MaxCycles ∧ qc ≤ 7 ∧
        simulateQ impl (execute (submission.image .check) (checkM1L23MaxSteps + fuel) s false) =
          pure ⟨.failure, s', cy, qc⟩) := by
  dsimp only
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hqB : bfQueryBytes = 608 := rfl
  -- Level 2 (718..764)
  rcases execute_level_pos impl compress hcomp 2 718 offRT2 offR3 0x180 7 qVal (pPtr + 416)
    0 lvl2CmpImms 0x8b0#21 0x5e4#21 L2 R2 rt2 r3 s
    (by omega) (by omega) hqLt (by omega) (by omega) (q_mask_7 qVal hqLt) (by unfold bfCodeLen; omega)
    ⟨by unfold offRT2; omega, by unfold offRT2 offTmpA; omega⟩
    ⟨by unfold offR3; omega, by unfold offR3 offTmpA; omega⟩
    (by omega) (by omega) (by rw [hqB] at hpHi; omega) (by decide)
    (check_slice_of_chunk hasSlice_chunkM1Query2 17 (by decide) (by decide))
    (check_slice_of_chunk hasSlice_chunkM1Query2 39 (by decide) (by decide))
    (check_slice_of_chunk hasSlice_chunkM1Query2 42 (by decide) (by decide)) (by decide)
    (check_slice_of_chunk hasSlice_chunkM1Query2 43 (by decide) (by decide))
    (fun k => by fin_cases k <;> decide)
    (check_slice_of_chunk hasSlice_chunkM1Query2 55 (by decide) (by decide))
    (check_slice_of_chunk hasSlice_chunkM1Query2 63 (by decide) (by decide)) (by decide)
    hpc hx3 hx21 hx25 hqM hL2 hR2 hrt2 hr3 htw with ⟨hL2_ok, hL2_fail⟩
  have hs_sib2 : ((List.range 3).map fun d => readDigest s (pPtr + 416 + 32 * d)) = qp.sib2 := by
    rw [hqp]; rfl
  rw [show 5 - 2 = 3 from rfl, show bfCodeLen 3 = 8 from rfl, hs_sib2] at hL2_ok hL2_fail
  by_cases h2eq : climbPath compress (combine compress L2 R2) (qVal % 8) qp.sib2 = rt2
  · rcases hL2_ok h2eq with
      ⟨s6, hs6_pc, hs6_x25, hs6_v3, hs6_tw, hs6_reg, hs6_mem, hs6_sd, hs6_sv, hs6_sim⟩
    set v3 := gfToDigest (bfFoldPair 2 (qVal % 8) (digestToGF L2) (digestToGF R2) (digestToGF r3))
    set p3 := placePair v3 qp.coset3 (decide (4 ≤ qVal % 8))
    have hs6_pf : ∀ off, off + 32 ≤ 608 → readDigest s6 (pPtr + off) = readDigest s (pPtr + off) :=
      fun off hoff => readDigest_congr s6 s _ (fun k hk => hs6_mem _
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; unfold scratchCompress scratchState at *; omega))
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; omega)))
    have hs6_x3 : s6.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs6_reg .x3 (by unfold CheckM1QueriesPresReg; decide), hx3]
    have hs6_x21 : s6.getReg .x21 = BitVec.ofNat 64 scratchCompress := by rw [hs6_reg .x21 (by unfold CheckM1QueriesPresReg; decide), hx21]
    -- PlacePair 2->3 (765..801)
    rcases execute_placePair 765 4 qVal (pPtr + 512) (decide (4 ≤ qVal % 8)) v3 qp.coset3 s6
      (by omega) hqLt (q_bit_eq_4 qVal hqLt) (by omega) (by omega) (by rw [hqB] at hpHi; omega)
      (check_slice_of_chunk hasSlice_chunkM1Query2 64 (by decide) (by decide))
      (check_slice_of_chunk hasSlice_chunkM1Query3 0 (by decide) (by decide))
      (by decide) (by decide) hs6_pc hs6_x3
      (by rw [hs6_x25, show pPtr + 416 + 32 * 3 = pPtr + 512 by omega])
      (by rw [hs6_sv offSavedQ (by unfold offSavedQ; omega) (by unfold offSavedQ; omega), hqM])
      hs6_v3 (by rw [hs6_pf 512 (by omega), hqp]; rfl) with
      ⟨s7, hs7_pc, hs7_x25, hs7_L3, hs7_R3, hs7_reg, hs7_mem, hs7_ex⟩
    set pp2 := if decide (4 ≤ qVal % 8) then 21 else 20
    have hpp2_le : pp2 ≤ 21 := by dsimp only [pp2]; split <;> omega
    set st57 := 47 + pp2 + climbSteps (qVal % 8) 3 + bfFoldPairStepCount
    set cy57 := 46 + pp2 + COMPRESSION_CYCLES + climbCycles (qVal % 8) 3 + bfFoldPairStepCount
    have h57_sim := sim_comp_sp impl (submission.image .check)
      (47 + climbSteps (qVal % 8) 3 + bfFoldPairStepCount) pp2 st57
      (46 + COMPRESSION_CYCLES + climbCycles (qVal % 8) 3 + bfFoldPairStepCount) pp2 cy57
      4 s s6 s7 .unfinished hs6_sim hs7_ex (by omega) (by omega)
    have hs7_mem_s : ∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
        s7.getMem w = s.getMem w := fun w hC hS => by
      rw [hs7_mem w (by unfold offQPairL offQPairR; omega), hs6_mem w hC hS]
    have hs7_pf : ∀ off, off + 32 ≤ 608 → readDigest s7 (pPtr + off) = readDigest s (pPtr + off) :=
      fun off hoff => readDigest_congr s7 s _ (fun k hk => hs7_mem_s _
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; unfold scratchCompress scratchState at *; omega))
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; omega)))
    have hs7_lo : ∀ off, off + 32 ≤ 384 → readDigest s7 (scratchState + off) = readDigest s (scratchState + off) :=
      fun off hoff => readDigest_congr s7 s _ (fun k hk => hs7_mem_s _
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega))
        (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)))
    have hs7_sv : ∀ off, 808 ≤ off → off ≤ 824 →
        s7.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getMem (BitVec.ofNat 64 (scratchState + off)) :=
      fun off hlo hhi => by
        rw [hs7_mem _ (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold offQPairL; omega)),
            hs6_sv off hlo hhi]
    have hs7_x3 : s7.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs7_reg .x3 (by decide) (by decide), hs6_x3]
    have hs7_x21 : s7.getReg .x21 = BitVec.ofNat 64 scratchCompress := by rw [hs7_reg .x21 (by decide) (by decide), hs6_x21]
    have hs7_tw : HasTwiddles (submission.image .check) s7 :=
      hasTwiddles_of_mem_eq s6 s7 hs6_tw
        (hs7_reg .x2 (by decide) (by decide))
        (fun w hw => hs7_mem w (Or.inr (by unfold offQPairR; omega)))
    -- Level 3 (802..848)
    rcases execute_level_pos impl compress hcomp 3 802 offRT3 offR4 0x1c0 3 qVal (pPtr + 544)
      0 lvl3CmpImms 0x760#21 0x494#21 p3.1 p3.2 rt3 r4 s7
      (by omega) (by omega) hqLt (by omega) (by omega) (q_mask_3 qVal hqLt) (by unfold bfCodeLen; omega)
      ⟨by unfold offRT3; omega, by unfold offRT3 offTmpA; omega⟩
      ⟨by unfold offR4; omega, by unfold offR4 offTmpA; omega⟩
      (by omega) (by omega) (by rw [hqB] at hpHi; omega) (by decide)
      (check_slice_of_chunk hasSlice_chunkM1Query3 17 (by decide) (by decide))
      (check_slice_of_chunk hasSlice_chunkM1Query3 39 (by decide) (by decide))
      (check_slice_of_chunk hasSlice_chunkM1Query3 42 (by decide) (by decide)) (by decide)
      (check_slice_of_chunk hasSlice_chunkM1Query3 43 (by decide) (by decide))
      (fun k => by fin_cases k <;> decide)
      (check_slice_of_chunk hasSlice_chunkM1Query3 55 (by decide) (by decide))
      (check_slice_of_chunk hasSlice_chunkM1Query3 63 (by decide) (by decide)) (by decide)
      hs7_pc hs7_x3 hs7_x21 (by rw [hs7_x25, show pPtr + 512 + 32 = pPtr + 544 by omega])
      (by rw [hs7_sv offSavedQ (by unfold offSavedQ; omega) (by unfold offSavedQ; omega), hqM])
      hs7_L3 hs7_R3
      (by rw [hs7_lo offRT3 (by unfold offRT3; omega), hrt3])
      (by rw [hs7_lo offR4 (by unfold offR4; omega), hr4]) hs7_tw with ⟨hL3_ok, hL3_fail⟩
    have hs7_sib3 : ((List.range 2).map fun d => readDigest s7 (pPtr + 544 + 32 * d)) = qp.sib3 := by
      rw [hqp]; dsimp only [readBaseFoldQueryProof]; apply List.map_congr_left; intro d hd; rw [List.mem_range] at hd
      rw [show pPtr + 544 + 32 * d = pPtr + (544 + 32 * d) by omega, hs7_pf _ (by omega)]
    rw [show 5 - 3 = 2 from rfl, show bfCodeLen 4 = 4 from rfl, hs7_sib3] at hL3_ok hL3_fail
    by_cases h3eq : climbPath compress (combine compress p3.1 p3.2) (qVal % 4) qp.sib3 = rt3
    · rcases hL3_ok h3eq with
        ⟨s8, hs8_pc, hs8_x25, hs8_v4, hs8_tw, hs8_reg, hs8_mem, hs8_sd, hs8_sv, hs8_sim⟩
      set st58 := st57 + 47 + climbSteps (qVal % 4) 2 + bfFoldPairStepCount
      set cy58 := cy57 + 46 + COMPRESSION_CYCLES + climbCycles (qVal % 4) 2 + bfFoldPairStepCount
      have h58_sim := sim_comp_ss impl (submission.image .check) st57
        (47 + climbSteps (qVal % 4) 2 + bfFoldPairStepCount) st58
        cy57 (46 + COMPRESSION_CYCLES + climbCycles (qVal % 4) 2 + bfFoldPairStepCount) cy58
        4 3 7 s s7 s8 .unfinished h57_sim hs8_sim (by omega) (by omega) rfl
      have hs8_x3 : s8.getReg .x3 = BitVec.ofNat 64 scratchState := by
        rw [hs8_reg .x3 (by unfold CheckM1QueriesPresReg; decide), hs7_x3]
      have hs8_mem_s : ∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
          s8.getMem w = s.getMem w := fun w hC hS => by rw [hs8_mem w hC hS, hs7_mem_s w hC hS]
      have hs8_zeta : readDigest s8 (scratchState + 0x160) = zeta' := by
        rw [readDigest_congr s8 s _ (fun k hk => hs8_mem_s _
          (Or.inr (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega))
          (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)))]; exact hzeta
      -- Final check (849..860)
      rcases execute_check_cmpDigest 849 .x3 .x3 0x400 0x160 scratchState scratchState finalCmpImms s8 0
        (check_slice_of_chunk hasSlice_chunkM1Query3 64 (by decide) (by decide))
        hs8_pc hs8_x3 hs8_x3 (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
        (by omega) (by omega) (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
        (fun k => by fin_cases k <;> decide) with ⟨hfc_eq, hfc_ne⟩
      have hst58_le : st58 + 22 ≤ checkM1L23MaxSteps := by
        have hc2 := climbSteps_le (qVal % 8) 3; have hc3 := climbSteps_le (qVal % 4) 2
        dsimp only [st58, st57, checkM1L23MaxSteps]; omega
      have hcy58_le : cy58 + 22 ≤ checkM1L23MaxCycles := by
        have hy2 := climbCycles_le (qVal % 8) 3; have hy3 := climbCycles_le (qVal % 4) 2
        dsimp only [cy58, cy57, checkM1L23MaxCycles]; omega
      constructor
      · intro ⟨_, _, h4eq⟩
        rcases hfc_eq (by change readDigest s8 (scratchState + offQVal) = _; rw [hs8_v4, hs8_zeta]; exact h4eq) with
          ⟨s9, hs9_pc, hs9_mem, hs9_reg, hs9_ex⟩
        have hs9_sv : ∀ off, 808 ≤ off → off ≤ 824 →
            s9.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getMem (BitVec.ofNat 64 (scratchState + off)) :=
          fun off hlo hhi => by
            change s9.mem _ = s.getMem _
            rw [hs9_mem, show s8.mem _ = s8.getMem _ from rfl, hs8_sv off hlo hhi, hs7_sv off hlo hhi]
        -- Loop tail (861..870)
        rcases execute_query_tail mIdx sl s9 hm hsl hs9_pc
          (by rw [hs9_reg .x3 (by decide) (by decide), hs8_x3])
          (by rw [hs9_sv offSavedSeedM (by unfold offSavedSeedM; omega) (by unfold offSavedSeedM; omega), hmM])
          (by rw [hs9_sv offSavedSlice (by unfold offSavedSlice; omega) (by unfold offSavedSlice; omega), hslM]) with
          ⟨s10, hs10_pc, hs10_slM, hs10_mM, hs10_reg, hs10_mem, hs10_ex⟩
        set tSt := if sl + 1 < 50 then 5 else 10
        have htSt_le : tSt ≤ 10 := by dsimp only [tSt]; split <;> omega
        have h810 := exec_comp_pure (submission.image .check) 12 tSt (12 + tSt) 12 tSt (12 + tSt)
          s8 s9 s10 .unfinished hs9_ex hs10_ex rfl rfl
        have h510 := sim_comp_sp impl (submission.image .check) st58 (12 + tSt) (st58 + 12 + tSt)
          cy58 (12 + tSt) (cy58 + 12 + tSt) 7 s s8 s10 .unfinished h58_sim h810 (by omega) (by omega)
        refine ⟨s10, st58 + 12 + tSt, cy58 + 12 + tSt, by omega, by omega,
          hs10_pc, ?_, hs10_slM, hs10_mM, ?_, ?_, ?_, ?_, h510⟩
        · rw [hs10_reg .x25 (by decide) (by decide), hs9_reg .x25 (by decide) (by decide), hs8_x25]
          exact congrArg (BitVec.ofNat 64) (by rw [hqB])
        · exact hasTwiddles_of_mem_eq s8 s10 hs8_tw
            (by rw [hs10_reg .x2 (by decide) (by decide), hs9_reg .x2 (by decide) (by decide)])
            (fun w hw => by
              rw [hs10_mem w (fun he => by rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedSlice; omega)] at hw; unfold offSavedSlice at hw; omega)
                (fun he => by rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedSeedM; omega)] at hw; unfold offSavedSeedM at hw; omega)]
              simp only [MachineState.getMem, hs9_mem])
        · intro rg hrg
          have h6 : rg ≠ .x6 := hrg.2.2.1
          have h7 : rg ≠ .x7 := hrg.2.2.2.1
          have h25 : rg ≠ .x25 := hrg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [hs10_reg rg h6 h7, hs9_reg rg h6 h7, hs8_reg rg hrg, hs7_reg rg h6 h25, hs6_reg rg hrg]
        · intro w hC hS
          rw [hs10_mem w (fun he => by rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedSlice; omega)] at hS; unfold offSavedSlice at hS; omega)
            (fun he => by rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedSeedM; omega)] at hS; unfold offSavedSeedM at hS; omega)]
          change s9.mem w = s.getMem w
          rw [hs9_mem, show s8.mem w = s8.getMem w from rfl, hs8_mem_s w hC hS]
        · intro w hlo hhi
          rw [hs10_mem w (fun he => by rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedSlice; omega)] at hhi; unfold offSavedSlice at hhi; omega)
            (fun he => by rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedSeedM; omega)] at hhi; unfold offSavedSeedM at hhi; omega)]
          change s9.mem w = s.getMem w
          rw [hs9_mem, show s8.mem w = s8.getMem w from rfl, hs8_sd w hlo hhi,
              hs7_mem w (Or.inl (by unfold offQPairL; omega)), hs6_sd w hlo hhi]
      · intro hnot
        have h4ne : gfToDigest (bfFoldPair 3 (qVal % 4) (digestToGF p3.1) (digestToGF p3.2) (digestToGF r4)) ≠ zeta' :=
          fun h4 => hnot ⟨h2eq, h3eq, h4⟩
        rcases hfc_ne (by change readDigest s8 (scratchState + offQVal) ≠ _; rw [hs8_v4, hs8_zeta]; exact h4ne) with
          ⟨s9, cy, hcy, hs9_ex⟩
        have hsim := sim_comp_sp impl (submission.image .check) st58 (15 + 0)
          (st58 + 15) cy58 cy (cy58 + cy) 7 s s8 s9 .failure h58_sim hs9_ex (by omega) rfl
        exact ⟨s9, cy58 + cy, 7, by omega, by omega,
          sim_fail_pad impl (submission.image .check) (st58 + 15) (checkM1L23MaxSteps + fuel)
            (cy58 + cy) 7 s s9 hsim (by omega)⟩
    · constructor
      · intro ⟨_, h3, _⟩; exact absurd h3 h3eq
      · intro _
        rcases hL3_fail h3eq with ⟨s8, cy, hcy, hs8_sim⟩
        have hsim := sim_comp_ss impl (submission.image .check) st57
          (41 + climbSteps (qVal % 4) 2 + 0) (st57 + 41 + climbSteps (qVal % 4) 2)
          cy57 cy (cy57 + cy) 4 3 7 s s7 s8 .failure h57_sim hs8_sim (by omega) rfl rfl
        have hc2 := climbSteps_le (qVal % 8) 3; have hc3 := climbSteps_le (qVal % 4) 2
        have hy2 := climbCycles_le (qVal % 8) 3; have hy3 := climbCycles_le (qVal % 4) 2
        exact ⟨s8, cy57 + cy, 7,
          by dsimp only [cy57, checkM1L23MaxCycles]; omega, by omega,
          sim_fail_pad impl (submission.image .check) (st57 + 41 + climbSteps (qVal % 4) 2)
            (checkM1L23MaxSteps + fuel) (cy57 + cy) 7 s s8 hsim
            (by dsimp only [st57, checkM1L23MaxSteps]; omega)⟩
  · constructor
    · intro ⟨h2, _, _⟩; exact absurd h2 h2eq
    · intro _
      rcases hL2_fail h2eq with ⟨s6, cy, hcy, hs6_sim⟩
      have hc2 := climbSteps_le (qVal % 8) 3
      have hy2 := climbCycles_le (qVal % 8) 3
      exact ⟨s6, cy, 4,
        by dsimp only [checkM1L23MaxCycles]; omega, by omega,
        sim_fail_pad impl (submission.image .check) (41 + climbSteps (qVal % 8) 3 + 0)
          (checkM1L23MaxSteps + fuel) cy 4 s s6 hs6_sim
          (by dsimp only [checkM1L23MaxSteps]; omega)⟩

private theorem execute_one_query {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (mIdx sl pPtr fuel : Nat)
    (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 seed : Digest) (s : MachineState)
    (hm : mIdx < 7) (hsl : sl < 50)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 1152 ≤ pPtr)
    (hpHi : pPtr + bfQueryBytes ≤ MEMORY_BYTES)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 528))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hmM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 mIdx)
    (hslM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 sl)
    (hseed : readDigest s (scratchState + offSeeds + 32 * mIdx) = seed)
    (hrt : readDigest s (scratchState + offRT) = rt)
    (hrt1 : readDigest s (scratchState + offRT1) = rt1)
    (hrt2 : readDigest s (scratchState + offRT2) = rt2)
    (hrt3 : readDigest s (scratchState + offRT3) = rt3)
    (hzeta : readDigest s (scratchState + offZeta) = zeta')
    (hr1 : readDigest s (scratchState + offR1) = r1)
    (hr2 : readDigest s (scratchState + offR2) = r2)
    (hr3 : readDigest s (scratchState + offR3) = r3)
    (hr4 : readDigest s (scratchState + offR4) = r4)
    (htw : HasTwiddles (submission.image .check) s) :
    let q := extractSeedSlice seed ⟨sl, hsl⟩
    let qp := readBaseFoldQueryProof s pPtr
    let nextPc := if sl + 1 < 50 then 528 else if mIdx + 1 < 7 then 527 else 871
    (verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 q qp →
      ∃ s' steps cy,
        steps ≤ checkM1OneQueryMaxSteps ∧
        cy ≤ checkM1OneQueryMaxCycles ∧
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * nextPc) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (pPtr + bfQueryBytes) ∧
        s'.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 (sl + 1) ∧
        s'.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) =
          BitVec.ofNat 64 (if sl + 1 < 50 then mIdx else mIdx + 1) ∧
        HasTwiddles (submission.image .check) s' ∧
        (∀ rg : Reg, CheckM1QueriesPresReg rg → s'.getReg rg = s.getReg rg) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        (∀ w : Word, scratchState + 512 ≤ w.toNat → w.toNat < scratchState + 768 → s'.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .check) steps s false) =
          pure ⟨.unfinished, s', cy, 18⟩) ∧
    (¬ verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 q qp →
      ∃ s' cy qc,
        cy ≤ checkM1OneQueryMaxCycles ∧ qc ≤ 18 ∧
        simulateQ impl (execute (submission.image .check) (checkM1OneQueryMaxSteps + fuel) s false) =
          pure ⟨.failure, s', cy, qc⟩) := by
  dsimp only
  set q := extractSeedSlice seed ⟨sl, hsl⟩
  set qp := readBaseFoldQueryProof s pPtr
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hqB : bfQueryBytes = 608 := rfl
  have hstAdd : checkM1L01MaxSteps + checkM1L23MaxSteps = checkM1OneQueryMaxSteps := by
    unfold checkM1L01MaxSteps checkM1L23MaxSteps checkM1OneQueryMaxSteps; omega
  have hcyAdd : checkM1L01MaxCycles + checkM1L23MaxCycles = checkM1OneQueryMaxCycles := by
    unfold checkM1L01MaxCycles checkM1L23MaxCycles checkM1OneQueryMaxCycles; omega
  set v1 := gfToDigest (bfFoldPair 0 q.val (digestToGF qp.L0) (digestToGF qp.R0) (digestToGF r1))
  set p1 := placePair v1 qp.coset1 (decide (16 ≤ q.val))
  set v2 := gfToDigest (bfFoldPair 1 (q.val % 16) (digestToGF p1.1) (digestToGF p1.2) (digestToGF r2))
  set p2 := placePair v2 qp.coset2 (decide (8 ≤ q.val % 16))
  set v3 := gfToDigest (bfFoldPair 2 (q.val % 8) (digestToGF p2.1) (digestToGF p2.2) (digestToGF r3))
  set p3 := placePair v3 qp.coset3 (decide (4 ≤ q.val % 8))
  set v4 := gfToDigest (bfFoldPair 3 (q.val % 4) (digestToGF p3.1) (digestToGF p3.2) (digestToGF r4))
  have hvq_iff : verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 q qp ↔
      ((climbPath compress (combine compress qp.L0 qp.R0) q.val qp.sib0 = rt ∧
        climbPath compress (combine compress p1.1 p1.2) (q.val % 16) qp.sib1 = rt1) ∧
       (climbPath compress (combine compress p2.1 p2.2) (q.val % 8) qp.sib2 = rt2 ∧
        climbPath compress (combine compress p3.1 p3.2) (q.val % 4) qp.sib3 = rt3 ∧
        v4 = zeta')) := by
    unfold verifyQuery
    have hl0 : qp.sib0.length = 5 := by simp [qp, readBaseFoldQueryProof]
    have hl1 : qp.sib1.length = 4 := by simp [qp, readBaseFoldQueryProof]
    have hl2 : qp.sib2.length = 3 := by simp [qp, readBaseFoldQueryProof]
    have hl3 : qp.sib3.length = 2 := by simp [qp, readBaseFoldQueryProof]
    simp only [hl0, hl1, hl2, hl3, true_and]
    exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b⟩, ⟨c, d, e⟩⟩, fun ⟨⟨a, b⟩, ⟨c, d, e⟩⟩ => ⟨a, b, c, d, e⟩⟩
  rcases execute_one_query_L01 impl compress hcomp mIdx sl pPtr 0 rt rt1 r1 r2 seed s
    hm hsl hpA hpLo hpHi hpc hx3 hx21 hx25 hmM hslM hseed hrt hrt1 hr1 hr2 htw with ⟨h01_ok, h01_fail⟩
  by_cases h01 : climbPath compress (combine compress qp.L0 qp.R0) q.val qp.sib0 = rt ∧
                 climbPath compress (combine compress p1.1 p1.2) (q.val % 16) qp.sib1 = rt1
  · rcases h01_ok h01 with
      ⟨s5, st1, cy1, hst1, hcy1, hs5_pc, hs5_x25, hs5_qM, hs5_mM, hs5_slM, hs5_L2, hs5_R2,
       hs5_tw, hs5_reg, hs5_mem, hs5_sd, hs5_sim⟩
    have hs5_lo : ∀ off, off + 32 ≤ 384 → readDigest s5 (scratchState + off) = readDigest s (scratchState + off) :=
      fun off hoff => readDigest_congr s5 s _ (fun k hk => hs5_mem _
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega))
        (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)))
    have hs5_qp : qp = readBaseFoldQueryProof s5 pPtr :=
      (readBaseFoldQueryProof_congr s5 s pPtr (fun off hoff => readDigest_congr s5 s _ (fun k hk => hs5_mem _
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; unfold scratchCompress scratchState at *; omega))
        (Or.inr (by rw [word_toNat_ofNat_lt _ (by rw [hqB, hMB] at hpHi; omega)]; omega))))).symm
    rcases execute_one_query_L23 impl compress hcomp mIdx sl q.val pPtr 0 rt2 rt3 zeta' r3 r4 p2.1 p2.2 qp s5
      hm hsl q.isLt hpA hpLo hpHi hs5_qp hs5_pc
      (by rw [hs5_reg .x3 (by unfold CheckM1QueriesPresReg; decide), hx3])
      (by rw [hs5_reg .x21 (by unfold CheckM1QueriesPresReg; decide), hx21])
      hs5_x25 hs5_qM hs5_mM hs5_slM hs5_L2 hs5_R2
      (by rw [hs5_lo offRT2 (by unfold offRT2; omega), hrt2])
      (by rw [hs5_lo offRT3 (by unfold offRT3; omega), hrt3])
      (by rw [hs5_lo offZeta (by unfold offZeta; omega), hzeta])
      (by rw [hs5_lo offR3 (by unfold offR3; omega), hr3])
      (by rw [hs5_lo offR4 (by unfold offR4; omega), hr4]) hs5_tw with ⟨h23_ok, h23_fail⟩
    constructor
    · intro hvq
      rcases h23_ok (hvq_iff.mp hvq).2 with
        ⟨s10, st2, cy2, hst2, hcy2, hs10_pc, hs10_x25, hs10_slM, hs10_mM, hs10_tw, hs10_reg, hs10_mem, hs10_sd, hs10_sim⟩
      exact ⟨s10, st1 + st2, cy1 + cy2, by omega, by omega, hs10_pc, hs10_x25, hs10_slM, hs10_mM, hs10_tw,
        fun rg hrg => by rw [hs10_reg rg hrg, hs5_reg rg hrg],
        fun w hC hS => by rw [hs10_mem w hC hS, hs5_mem w hC hS],
        fun w hlo hhi => by rw [hs10_sd w hlo hhi, hs5_sd w hlo hhi],
        sim_comp_ss impl (submission.image .check) st1 st2 (st1 + st2) cy1 cy2 (cy1 + cy2) 11 7 18
          s s5 s10 .unfinished hs5_sim hs10_sim rfl rfl rfl⟩
    · intro hnot
      have hnot23 : ¬ (climbPath compress (combine compress p2.1 p2.2) (q.val % 8) qp.sib2 = rt2 ∧
                       climbPath compress (combine compress p3.1 p3.2) (q.val % 4) qp.sib3 = rt3 ∧
                       v4 = zeta') := fun h23 => hnot (hvq_iff.mpr ⟨h01, h23⟩)
      rcases h23_fail hnot23 with ⟨s10, cy2, qc2, hcy2, hqc2, hs10_sim⟩
      have hsim := sim_comp_ss impl (submission.image .check) st1 (checkM1L23MaxSteps + 0)
        (st1 + checkM1L23MaxSteps) cy1 cy2 (cy1 + cy2) 11 qc2 (11 + qc2)
        s s5 s10 .failure hs5_sim hs10_sim (by omega) rfl rfl
      exact ⟨s10, cy1 + cy2, 11 + qc2, by omega, by omega,
        sim_fail_pad impl (submission.image .check) (st1 + checkM1L23MaxSteps)
          (checkM1OneQueryMaxSteps + fuel) (cy1 + cy2) (11 + qc2) s s10 hsim (by omega)⟩
  · constructor
    · intro hvq; exact absurd (hvq_iff.mp hvq).1 h01
    · intro _
      rcases h01_fail h01 with ⟨s5, cy1, qc1, hcy1, hqc1, hs5_sim⟩
      have hle_st : checkM1L01MaxSteps + 0 ≤ checkM1OneQueryMaxSteps + fuel := by
        rw [← hstAdd, Nat.add_zero]
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      exact ⟨s5, cy1, qc1, by omega, by omega,
        sim_fail_pad impl (submission.image .check) (checkM1L01MaxSteps + 0)
          (checkM1OneQueryMaxSteps + fuel) cy1 qc1 s s5 hs5_sim hle_st⟩

/-! ## 7. Inner Loop (`sl = 0..49`), Outer Loop (`m = 0..6`), & Top-Level `execute_check_m1_queries` -/

private theorem execute_slice_loop {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (mIdx : Nat) (hm : mIdx < 7)
    (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 seed : Digest) :
    ∀ (rem : Nat) (hrem : rem < 50) (pPtr fuel : Nat) (s : MachineState),
      pPtr % 8 = 0 → scratchState + 1152 ≤ pPtr →
      pPtr + bfQueryBytes * (rem + 1) ≤ MEMORY_BYTES →
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 528) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x21 = BitVec.ofNat 64 scratchCompress →
      s.getReg .x25 = BitVec.ofNat 64 pPtr →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 mIdx →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 (49 - rem) →
      readDigest s (scratchState + offSeeds + 32 * mIdx) = seed →
      readDigest s (scratchState + offRT) = rt →
      readDigest s (scratchState + offRT1) = rt1 →
      readDigest s (scratchState + offRT2) = rt2 →
      readDigest s (scratchState + offRT3) = rt3 →
      readDigest s (scratchState + offZeta) = zeta' →
      readDigest s (scratchState + offR1) = r1 →
      readDigest s (scratchState + offR2) = r2 →
      readDigest s (scratchState + offR3) = r3 →
      readDigest s (scratchState + offR4) = r4 →
      HasTwiddles (submission.image .check) s →
      ((∀ k (hk : k < rem + 1),
          verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
            (extractSeedSlice seed ⟨49 - rem + k, by unfold vcrSlicesPerSeed; omega⟩)
            (readBaseFoldQueryProof s (pPtr + bfQueryBytes * k))) →
        ∃ s' steps cy,
          steps ≤ (rem + 1) * checkM1OneQueryMaxSteps ∧
          cy ≤ (rem + 1) * checkM1OneQueryMaxCycles ∧
          s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if mIdx + 1 < 7 then 527 else 871)) ∧
          s'.getReg .x25 = BitVec.ofNat 64 (pPtr + bfQueryBytes * (rem + 1)) ∧
          s'.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 (mIdx + 1) ∧
          HasTwiddles (submission.image .check) s' ∧
          (∀ rg : Reg, CheckM1QueriesPresReg rg → s'.getReg rg = s.getReg rg) ∧
          (∀ w : Word,
            (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
            (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
            s'.getMem w = s.getMem w) ∧
          (∀ w : Word, scratchState + 512 ≤ w.toNat → w.toNat < scratchState + 768 → s'.getMem w = s.getMem w) ∧
          simulateQ impl (execute (submission.image .check) steps s false) =
            pure ⟨.unfinished, s', cy, 18 * (rem + 1)⟩) ∧
      ((¬ ∀ k (hk : k < rem + 1),
          verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
            (extractSeedSlice seed ⟨49 - rem + k, by unfold vcrSlicesPerSeed; omega⟩)
            (readBaseFoldQueryProof s (pPtr + bfQueryBytes * k))) →
        ∃ s' cy qc,
          cy ≤ (rem + 1) * checkM1OneQueryMaxCycles ∧ qc ≤ 18 * (rem + 1) ∧
          simulateQ impl (execute (submission.image .check) ((rem + 1) * checkM1OneQueryMaxSteps + fuel) s false) =
            pure ⟨.failure, s', cy, qc⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro _ pPtr fuel s hpA hpLo hpHi hpc hx3 hx21 hx25 hmM hslM hseed hrt hrt1 hrt2 hrt3 hzeta
      hr1 hr2 hr3 hr4 htw
    rcases execute_one_query impl compress hcomp mIdx 49 pPtr fuel rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 seed s
      hm (by omega) hpA hpLo (by simpa only [Nat.zero_add, Nat.mul_one] using hpHi)
      hpc hx3 hx21 hx25 hmM hslM hseed hrt hrt1 hrt2 hrt3 hzeta hr1 hr2 hr3 hr4 htw with ⟨hok, hfail⟩
    simp only [show ¬ (49 + 1 < 50) by omega, ↓reduceIte] at hok
    constructor
    · intro hall
      have h0 := hall 0 (by omega)
      simp only [Nat.sub_zero, Nat.add_zero, Nat.mul_zero] at h0
      rcases hok h0 with ⟨s', steps, cy, hst, hcy, hpc', hx25', _, hmM', htw', hreg', hmem', hsd', hsim'⟩
      exact ⟨s', steps, cy, by omega, by omega, hpc', by simpa only [Nat.zero_add, Nat.mul_one] using hx25',
        hmM', htw', hreg', hmem', hsd', hsim'⟩
    · intro hnot
      have h0 : ¬ verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
          (extractSeedSlice seed ⟨49, by unfold vcrSlicesPerSeed; omega⟩) (readBaseFoldQueryProof s pPtr) := fun h =>
        hnot (fun k hk => by
          have hk0 : k = 0 := by omega
          subst hk0; simpa only [Nat.sub_zero, Nat.add_zero, Nat.mul_zero] using h)
      rcases hfail h0 with ⟨s', cy, qc, hcy, hqc, hsim'⟩
      exact ⟨s', cy, qc, by omega, by omega, by simpa only [Nat.zero_add, Nat.one_mul] using hsim'⟩
  | succ rem' ih =>
    intro hrem pPtr fuel s hpA hpLo hpHi hpc hx3 hx21 hx25 hmM hslM hseed hrt hrt1 hrt2 hrt3 hzeta
      hr1 hr2 hr3 hr4 htw
    have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
    have hqB : bfQueryBytes = 608 := rfl
    set sl := 49 - (rem' + 1)
    have hslLt : sl + 1 < 50 := by omega
    have hslNxt : sl + 1 = 49 - rem' := by omega
    have hpHi1 : pPtr + bfQueryBytes ≤ MEMORY_BYTES := by
      have : bfQueryBytes ≤ bfQueryBytes * (rem' + 1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rcases execute_one_query impl compress hcomp mIdx sl pPtr 0 rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 seed s
      hm (by omega) hpA hpLo hpHi1
      hpc hx3 hx21 hx25 hmM hslM hseed hrt hrt1 hrt2 hrt3 hzeta hr1 hr2 hr3 hr4 htw with ⟨hok1, hfail1⟩
    simp only [hslLt, ↓reduceIte] at hok1
    by_cases hcur : verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
        (extractSeedSlice seed ⟨sl, by unfold vcrSlicesPerSeed; omega⟩) (readBaseFoldQueryProof s pPtr)
    · rcases hok1 hcur with
        ⟨s1, st1, cy1, hst1, hcy1, hs1_pc, hs1_x25, hs1_slM, hs1_mM, hs1_tw, hs1_reg, hs1_mem, hs1_sd, hs1_sim⟩
      rw [hslNxt] at hs1_slM
      have hs1_lo : ∀ off, off + 32 ≤ 384 → readDigest s1 (scratchState + off) = readDigest s (scratchState + off) :=
        fun off hoff => readDigest_congr s1 s _ (fun k hk => hs1_mem _
          (Or.inr (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega))
          (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)))
      have hs1_seed : readDigest s1 (scratchState + offSeeds + 32 * mIdx) = seed := by
        rw [readDigest_congr s1 s _ (fun k hk => hs1_sd _
          (by rw [word_toNat_ofNat_lt _ (by unfold scratchState offSeeds; omega)]; unfold offSeeds; omega)
          (by rw [word_toNat_ofNat_lt _ (by unfold scratchState offSeeds; omega)]; unfold offSeeds; omega)), hseed]
      have hs1_qp : ∀ k < rem' + 1,
          readBaseFoldQueryProof s1 (pPtr + bfQueryBytes + bfQueryBytes * k) =
          readBaseFoldQueryProof s (pPtr + bfQueryBytes * (k + 1)) := fun k hk => by
        rw [show pPtr + bfQueryBytes + bfQueryBytes * k = pPtr + bfQueryBytes * (k + 1) by ring]
        exact readBaseFoldQueryProof_congr s1 s _ (fun off hoff => readDigest_congr s1 s _ (fun j hj => by
          have hlt : pPtr + bfQueryBytes * (k + 1) + 32 * off + 8 * j < 2 ^ 64 := by
            have hle : bfQueryBytes * (k + 1) + 32 * off + 8 * j ≤ bfQueryBytes * (rem' + 1 + 1) := by
              rw [hqB]; have : k + 1 ≤ rem' + 1 := by omega
              calc 608 * (k + 1) + 32 * off + 8 * j ≤ 608 * (k + 1) + 608 := by omega
                _ = 608 * (k + 2) := by ring
                _ ≤ 608 * (rem' + 1 + 1) := Nat.mul_le_mul_left 608 (by omega)
            rw [hMB] at hpHi; omega
          exact hs1_mem _
            (Or.inr (by rw [word_toNat_ofNat_lt _ hlt]; unfold scratchCompress scratchState at *; omega))
            (Or.inr (by rw [word_toNat_ofNat_lt _ hlt]; omega))))
      rcases ih (by omega) (pPtr + bfQueryBytes) 0 s1
        (by rw [hqB]; omega) (by omega)
        (by rw [show pPtr + bfQueryBytes + bfQueryBytes * (rem' + 1) = pPtr + bfQueryBytes * (rem' + 1 + 1) by ring]; exact hpHi)
        hs1_pc
        (by rw [hs1_reg .x3 (by unfold CheckM1QueriesPresReg; decide), hx3])
        (by rw [hs1_reg .x21 (by unfold CheckM1QueriesPresReg; decide), hx21])
        hs1_x25 hs1_mM hs1_slM hs1_seed
        (by rw [hs1_lo offRT (by unfold offRT; omega), hrt])
        (by rw [hs1_lo offRT1 (by unfold offRT1; omega), hrt1])
        (by rw [hs1_lo offRT2 (by unfold offRT2; omega), hrt2])
        (by rw [hs1_lo offRT3 (by unfold offRT3; omega), hrt3])
        (by rw [hs1_lo offZeta (by unfold offZeta; omega), hzeta])
        (by rw [hs1_lo offR1 (by unfold offR1; omega), hr1])
        (by rw [hs1_lo offR2 (by unfold offR2; omega), hr2])
        (by rw [hs1_lo offR3 (by unfold offR3; omega), hr3])
        (by rw [hs1_lo offR4 (by unfold offR4; omega), hr4]) hs1_tw with ⟨ih_ok, ih_fail⟩
      constructor
      · intro hall
        have hrest : ∀ k (hk : k < rem' + 1),
            verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
              (extractSeedSlice seed ⟨49 - rem' + k, by unfold vcrSlicesPerSeed; omega⟩)
              (readBaseFoldQueryProof s1 (pPtr + bfQueryBytes + bfQueryBytes * k)) := fun k hk => by
          rw [hs1_qp k hk]
          have h := hall (k + 1) (by omega)
          have hfin : (⟨49 - (rem' + 1) + (k + 1), by unfold vcrSlicesPerSeed; omega⟩ : Fin vcrSlicesPerSeed) =
              ⟨49 - rem' + k, by unfold vcrSlicesPerSeed; omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hfin] at h
        rcases ih_ok hrest with ⟨s2, st2, cy2, hst2, hcy2, hs2_pc, hs2_x25, hs2_mM, hs2_tw, hs2_reg, hs2_mem, hs2_sd, hs2_sim⟩
        refine ⟨s2, st1 + st2, cy1 + cy2,
          by rw [show (rem' + 1 + 1) * checkM1OneQueryMaxSteps = checkM1OneQueryMaxSteps + (rem' + 1) * checkM1OneQueryMaxSteps by ring]; omega,
          by rw [show (rem' + 1 + 1) * checkM1OneQueryMaxCycles = checkM1OneQueryMaxCycles + (rem' + 1) * checkM1OneQueryMaxCycles by ring]; omega,
          hs2_pc, by rw [hs2_x25, show pPtr + bfQueryBytes + bfQueryBytes * (rem' + 1) = pPtr + bfQueryBytes * (rem' + 1 + 1) by ring],
          hs2_mM, hs2_tw,
          fun rg hrg => by rw [hs2_reg rg hrg, hs1_reg rg hrg],
          fun w hC hS => by rw [hs2_mem w hC hS, hs1_mem w hC hS],
          fun w hlo hhi => by rw [hs2_sd w hlo hhi, hs1_sd w hlo hhi],
          sim_comp_ss impl (submission.image .check) st1 st2 (st1 + st2) cy1 cy2 (cy1 + cy2)
            18 (18 * (rem' + 1)) (18 * (rem' + 1 + 1)) s s1 s2 .unfinished hs1_sim hs2_sim rfl rfl (by ring)⟩
      · intro hnot
        have hnot_rest : ¬ ∀ k (hk : k < rem' + 1),
            verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
              (extractSeedSlice seed ⟨49 - rem' + k, by unfold vcrSlicesPerSeed; omega⟩)
              (readBaseFoldQueryProof s1 (pPtr + bfQueryBytes + bfQueryBytes * k)) := fun hrest =>
          hnot (fun k hk => by
            cases k with
            | zero => simpa only [Nat.add_zero, Nat.mul_zero] using hcur
            | succ k' =>
              have hr := hrest k' (by omega)
              rw [hs1_qp k' (by omega)] at hr
              have hfin : (⟨49 - rem' + k', by unfold vcrSlicesPerSeed; omega⟩ : Fin vcrSlicesPerSeed) =
                  ⟨49 - (rem' + 1) + (k' + 1), by unfold vcrSlicesPerSeed; omega⟩ := Fin.ext (by dsimp; omega)
              rwa [hfin] at hr)
        rcases ih_fail hnot_rest with ⟨s2, cy2, qc2, hcy2, hqc2, hs2_sim⟩
        have hsim := sim_comp_ss impl (submission.image .check) st1 ((rem' + 1) * checkM1OneQueryMaxSteps + 0)
          (st1 + (rem' + 1) * checkM1OneQueryMaxSteps) cy1 cy2 (cy1 + cy2) 18 qc2 (18 + qc2)
          s s1 s2 .failure hs1_sim hs2_sim (by omega) rfl rfl
        exact ⟨s2, cy1 + cy2, 18 + qc2,
          by rw [show (rem' + 1 + 1) * checkM1OneQueryMaxCycles = checkM1OneQueryMaxCycles + (rem' + 1) * checkM1OneQueryMaxCycles by ring]; omega,
          by omega,
          sim_fail_pad impl (submission.image .check)
            (st1 + (rem' + 1) * checkM1OneQueryMaxSteps)
            ((rem' + 1 + 1) * checkM1OneQueryMaxSteps + fuel) (cy1 + cy2) (18 + qc2) s s2 hsim
            (by rw [show (rem' + 1 + 1) * checkM1OneQueryMaxSteps = checkM1OneQueryMaxSteps + (rem' + 1) * checkM1OneQueryMaxSteps by ring]; omega)⟩
    · constructor
      · intro hall; exact absurd (by simpa only [Nat.add_zero, Nat.mul_zero] using hall 0 (by omega)) hcur
      · intro _
        rcases hfail1 hcur with ⟨s1, cy1, qc1, hcy1, hqc1, hs1_sim⟩
        have hle_st : checkM1OneQueryMaxSteps + 0 ≤ (rem' + 1 + 1) * checkM1OneQueryMaxSteps + fuel := by
          rw [Nat.add_zero]
          exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
        exact ⟨s1, cy1, qc1,
          Nat.le_trans hcy1 (Nat.le_mul_of_pos_left _ (by omega)),
          by omega,
          sim_fail_pad impl (submission.image .check) (checkM1OneQueryMaxSteps + 0)
            ((rem' + 1 + 1) * checkM1OneQueryMaxSteps + fuel) cy1 qc1 s s1 hs1_sim hle_st⟩

private theorem execute_step527 (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 527))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState) :
    ∃ s0,
      s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 528) ∧
      (∀ rg : Reg, s0.getReg rg = s.getReg rg) ∧
      (∀ w : Word, w ≠ BitVec.ofNat 64 (scratchState + offSavedSlice) → s0.getMem w = s.getMem w) ∧
      s0.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 0 ∧
      execute (submission.image .check) 1 s false = pure ⟨.unfinished, s0, 1, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hf527 := check_fetch_of_chunk hasSlice_chunkM1Query0 0 (.SD .x3 .x0 0x330#12) s (by decide) (by decide) hpc
  have hval527 : memoryArgumentsValid s (.SD .x3 .x0 0x330#12) = true := by
    simp only [memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt 0x330 (by omega), add_ofNat_eq]
    exact memValid_ld_sd scratchState 0x330 (by unfold scratchState; omega)
      (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
  have h527 := execute_step_base (submission.image .check) s false (.SD .x3 .x0 0x330#12) hf527 rfl hval527
  refine ⟨execInstrBr s (.SD .x3 .x0 0x330#12), ?_, ?_, ?_, ?_, h527⟩
  · simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  · intro rg; simp only [execInstrBr, getReg_setPC', getReg_setMem']
  · intro w hw
    have hw' : w ≠ BitVec.ofNat 64 (scratchState + 0x330) := hw
    simp only [execInstrBr, getMem_setPC', hx3, signExtend12_ofNat_lt 0x330 (by omega), add_ofNat_eq]
    exact getMem_setMem_ne' _ _ hw'
  · change (execInstrBr s (.SD .x3 .x0 0x330#12)).getMem (BitVec.ofNat 64 (scratchState + 0x330)) = _
    simp only [execInstrBr, getMem_setPC', hx3, signExtend12_ofNat_lt 0x330 (by omega), add_ofNat_eq,
      getMem_setMem_eq', getReg_x0']

private theorem execute_seed_loop {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 : Digest) (seeds : Fin vcrNumSeeds → Digest) :
    ∀ (rem : Nat) (hrem : rem < 7) (pPtr fuel : Nat) (s : MachineState),
      pPtr % 8 = 0 → scratchState + 1152 ≤ pPtr →
      pPtr + bfQueryBytes * (50 * (rem + 1)) ≤ MEMORY_BYTES →
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 527) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x21 = BitVec.ofNat 64 scratchCompress →
      s.getReg .x25 = BitVec.ofNat 64 pPtr →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 (6 - rem) →
      (∀ i (hi : i < 7), readDigest s (scratchState + offSeeds + 32 * i) = seeds ⟨i, hi⟩) →
      readDigest s (scratchState + offRT) = rt →
      readDigest s (scratchState + offRT1) = rt1 →
      readDigest s (scratchState + offRT2) = rt2 →
      readDigest s (scratchState + offRT3) = rt3 →
      readDigest s (scratchState + offZeta) = zeta' →
      readDigest s (scratchState + offR1) = r1 →
      readDigest s (scratchState + offR2) = r2 →
      readDigest s (scratchState + offR3) = r3 →
      readDigest s (scratchState + offR4) = r4 →
      HasTwiddles (submission.image .check) s →
      ((∀ t (ht : t < 50 * (rem + 1)),
          verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
            (extractQueryIndex seeds ⟨50 * (6 - rem) + t, by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩)
            (readBaseFoldQueryProof s (pPtr + bfQueryBytes * t))) →
        ∃ s' steps cy,
          steps ≤ (rem + 1) * (1 + 50 * checkM1OneQueryMaxSteps) ∧
          cy ≤ (rem + 1) * (1 + 50 * checkM1OneQueryMaxCycles) ∧
          s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 871) ∧
          s'.getReg .x25 = BitVec.ofNat 64 (pPtr + bfQueryBytes * (50 * (rem + 1))) ∧
          HasTwiddles (submission.image .check) s' ∧
          (∀ rg : Reg, CheckM1QueriesPresReg rg → s'.getReg rg = s.getReg rg) ∧
          (∀ w : Word,
            (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
            (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
            s'.getMem w = s.getMem w) ∧
          simulateQ impl (execute (submission.image .check) steps s false) =
            pure ⟨.unfinished, s', cy, 900 * (rem + 1)⟩) ∧
      ((¬ ∀ t (ht : t < 50 * (rem + 1)),
          verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
            (extractQueryIndex seeds ⟨50 * (6 - rem) + t, by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩)
            (readBaseFoldQueryProof s (pPtr + bfQueryBytes * t))) →
        ∃ s' cy qc,
          cy ≤ (rem + 1) * (1 + 50 * checkM1OneQueryMaxCycles) ∧ qc ≤ 900 * (rem + 1) ∧
          simulateQ impl (execute (submission.image .check)
            ((rem + 1) * (1 + 50 * checkM1OneQueryMaxSteps) + fuel) s false) =
            pure ⟨.failure, s', cy, qc⟩) := by
  have hextract_eq : ∀ (mIdx sl : Nat) (hm : mIdx < 7) (hsl : sl < 50),
      extractQueryIndex seeds ⟨50 * mIdx + sl, by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩ =
        extractSeedSlice (seeds ⟨mIdx, hm⟩) ⟨sl, hsl⟩ := fun mIdx sl hm hsl => by
    unfold extractQueryIndex extractSeedSlice
    have hdiv : (50 * mIdx + sl) / 50 = mIdx := by omega
    have hmod : (50 * mIdx + sl) % 50 = sl := by omega
    simp only [vcrSlicesPerSeed, hdiv, hmod]
  intro rem
  induction rem with
  | zero =>
    intro _ pPtr fuel s hpA hpLo hpHi hpc hx3 hx21 hx25 hmM hseeds hrt hrt1 hrt2 hrt3 hzeta
      hr1 hr2 hr3 hr4 htw
    have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
    rcases execute_step527 s hpc hx3 with ⟨s0, hs0_pc, hs0_reg, hs0_mem, hs0_slM, h527⟩
    have hs0_lo : ∀ off, off + 32 ≤ 768 → readDigest s0 (scratchState + off) = readDigest s (scratchState + off) :=
      fun off hoff => readDigest_congr s0 s _ (fun k hk => hs0_mem _ (word_ne_of_nat_ne _ _
        (by unfold scratchState; omega) (by unfold scratchState offSavedSlice; omega) (by unfold offSavedSlice; omega)))
    have hs0_qp : ∀ k < 50, readBaseFoldQueryProof s0 (pPtr + bfQueryBytes * k) =
        readBaseFoldQueryProof s (pPtr + bfQueryBytes * k) := fun k hk =>
      readBaseFoldQueryProof_congr s0 s _ (fun off hoff => readDigest_congr s0 s _ (fun j hj => by
        have hlt : pPtr + bfQueryBytes * k + 32 * off + 8 * j < 2 ^ 64 := by
          have : bfQueryBytes * k + 32 * off + 8 * j ≤ bfQueryBytes * 50 := by
            have hqB : bfQueryBytes = 608 := rfl; rw [hqB]; omega
          rw [hMB] at hpHi; omega
        exact hs0_mem _ (word_ne_of_nat_ne _ _ hlt (by unfold scratchState offSavedSlice; omega)
          (by unfold offSavedSlice at *; omega))))
    rcases execute_slice_loop impl compress hcomp 6 (by omega) rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
      (seeds ⟨6, by unfold vcrNumSeeds; omega⟩) 49 (by omega) pPtr fuel s0 hpA hpLo
      (by simpa only [Nat.zero_add, Nat.mul_one] using hpHi)
      hs0_pc (by rw [hs0_reg, hx3]) (by rw [hs0_reg, hx21]) (by rw [hs0_reg, hx25])
      (by rw [hs0_mem _ (word_ne_of_nat_ne _ _ (by unfold scratchState offSavedSeedM; omega)
                (by unfold scratchState offSavedSlice; omega) (by unfold offSavedSeedM offSavedSlice; omega)), hmM])
      hs0_slM
      (by rw [show scratchState + offSeeds + 32 * 6 = scratchState + (offSeeds + 32 * 6) by omega,
              hs0_lo (offSeeds + 32 * 6) (by unfold offSeeds; omega), ← Nat.add_assoc]; exact hseeds 6 (by omega))
      (by rw [hs0_lo offRT (by unfold offRT; omega), hrt])
      (by rw [hs0_lo offRT1 (by unfold offRT1; omega), hrt1])
      (by rw [hs0_lo offRT2 (by unfold offRT2; omega), hrt2])
      (by rw [hs0_lo offRT3 (by unfold offRT3; omega), hrt3])
      (by rw [hs0_lo offZeta (by unfold offZeta; omega), hzeta])
      (by rw [hs0_lo offR1 (by unfold offR1; omega), hr1])
      (by rw [hs0_lo offR2 (by unfold offR2; omega), hr2])
      (by rw [hs0_lo offR3 (by unfold offR3; omega), hr3])
      (by rw [hs0_lo offR4 (by unfold offR4; omega), hr4])
      (hasTwiddles_of_mem_eq s s0 htw (hs0_reg .x2) (fun w hw => hs0_mem w (fun he => by
        rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedSlice; omega)] at hw
        unfold offSavedSlice at hw; omega))) with ⟨hok, hfail⟩
    simp only [show ¬ (6 + 1 < 7) by omega, ↓reduceIte] at hok
    constructor
    · intro hall
      have h0 : ∀ k (hk : k < 50),
          verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
            (extractSeedSlice (seeds ⟨6, by unfold vcrNumSeeds; omega⟩) ⟨49 - 49 + k, by unfold vcrSlicesPerSeed; omega⟩)
            (readBaseFoldQueryProof s0 (pPtr + bfQueryBytes * k)) := fun k hk => by
        rw [hs0_qp k hk]
        have h := hall k hk
        have hfinQ : (⟨50 * (6 - 0) + k, by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩ : Fin vcrNumQueries) =
            ⟨50 * 6 + k, by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩ := Fin.ext rfl
        have hfinS : (⟨k, by unfold vcrSlicesPerSeed; omega⟩ : Fin vcrSlicesPerSeed) =
            ⟨49 - 49 + k, by unfold vcrSlicesPerSeed; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfinQ, hextract_eq 6 k (by omega) hk, hfinS] at h
        exact h
      rcases hok h0 with ⟨s1, st1, cy1, hst1, hcy1, hs1_pc, hs1_x25, _, hs1_tw, hs1_reg, hs1_mem, _, hs1_sim⟩
      refine ⟨s1, 1 + st1, 1 + cy1, by omega, by omega, hs1_pc,
        by simpa only [Nat.zero_add, Nat.mul_one] using hs1_x25, hs1_tw,
        fun rg hrg => by rw [hs1_reg rg hrg, hs0_reg],
        fun w hC hS => by
          rw [hs1_mem w hC hS, hs0_mem w (fun he => by
            rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedSlice; omega)] at hS
            unfold offSavedSlice at hS; omega)],
        sim_comp_ps impl (submission.image .check) 1 st1 (1 + st1) 1 cy1 (1 + cy1) 900 s s0 s1 .unfinished
          h527 hs1_sim rfl rfl⟩
    · intro hnot
      have h0 : ¬ ∀ k (hk : k < 50),
          verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
            (extractSeedSlice (seeds ⟨6, by unfold vcrNumSeeds; omega⟩) ⟨49 - 49 + k, by unfold vcrSlicesPerSeed; omega⟩)
            (readBaseFoldQueryProof s0 (pPtr + bfQueryBytes * k)) := fun h =>
        hnot (fun k hk => by
          have hk' := h k hk; rw [hs0_qp k hk] at hk'
          have hfinQ : (⟨50 * (6 - 0) + k, by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩ : Fin vcrNumQueries) =
              ⟨50 * 6 + k, by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩ := Fin.ext rfl
          have hfinS : (⟨49 - 49 + k, by unfold vcrSlicesPerSeed; omega⟩ : Fin vcrSlicesPerSeed) =
              ⟨k, by unfold vcrSlicesPerSeed; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfinQ, hextract_eq 6 k (by omega) hk]
          rwa [hfinS] at hk')
      rcases hfail h0 with ⟨s1, cy1, qc1, hcy1, hqc1, hs1_sim⟩
      exact ⟨s1, 1 + cy1, qc1, by omega, by omega,
        sim_comp_ps impl (submission.image .check) 1 (50 * checkM1OneQueryMaxSteps + fuel)
          (1 * (1 + 50 * checkM1OneQueryMaxSteps) + fuel) 1 cy1 (1 + cy1) qc1 s s0 s1 .failure
          h527 hs1_sim (by omega) rfl⟩
  | succ rem' ih =>
    intro hrem pPtr fuel s hpA hpLo hpHi hpc hx3 hx21 hx25 hmM hseeds hrt hrt1 hrt2 hrt3 hzeta
      hr1 hr2 hr3 hr4 htw
    have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
    have hqB : bfQueryBytes = 608 := rfl
    set mIdx := 6 - (rem' + 1)
    have hmLt : mIdx + 1 < 7 := by omega
    have hmNxt : mIdx + 1 = 6 - rem' := by omega
    have hpHi50 : pPtr + bfQueryBytes * 50 ≤ MEMORY_BYTES := by
      have : bfQueryBytes * 50 ≤ bfQueryBytes * (50 * (rem' + 1 + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    rcases execute_step527 s hpc hx3 with ⟨s0, hs0_pc, hs0_reg, hs0_mem, hs0_slM, h527⟩
    have hs0_lo : ∀ off, off + 32 ≤ 768 → readDigest s0 (scratchState + off) = readDigest s (scratchState + off) :=
      fun off hoff => readDigest_congr s0 s _ (fun k hk => hs0_mem _ (word_ne_of_nat_ne _ _
        (by unfold scratchState; omega) (by unfold scratchState offSavedSlice; omega) (by unfold offSavedSlice; omega)))
    have hs0_qp : ∀ k < 50, readBaseFoldQueryProof s0 (pPtr + bfQueryBytes * k) =
        readBaseFoldQueryProof s (pPtr + bfQueryBytes * k) := fun k hk =>
      readBaseFoldQueryProof_congr s0 s _ (fun off hoff => readDigest_congr s0 s _ (fun j hj => by
        have hlt : pPtr + bfQueryBytes * k + 32 * off + 8 * j < 2 ^ 64 := by
          have : bfQueryBytes * k + 32 * off + 8 * j ≤ bfQueryBytes * 50 := by
            rw [hqB]; omega
          rw [hMB] at hpHi50; omega
        exact hs0_mem _ (word_ne_of_nat_ne _ _ hlt (by unfold scratchState offSavedSlice; omega)
          (by unfold offSavedSlice at *; omega))))
    have hm7 : mIdx < 7 := by omega
    have hs0_seed : readDigest s0 (scratchState + offSeeds + 32 * mIdx) = seeds ⟨mIdx, hm7⟩ := by
      rw [show scratchState + offSeeds + 32 * mIdx = scratchState + (offSeeds + 32 * mIdx) by omega,
          hs0_lo (offSeeds + 32 * mIdx) (by unfold offSeeds; omega), ← Nat.add_assoc]
      exact hseeds mIdx hm7
    have hs0_mM : s0.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 mIdx := by
      rw [hs0_mem _ (word_ne_of_nat_ne _ _ (by unfold scratchState offSavedSeedM; omega)
            (by unfold scratchState offSavedSlice; omega) (by unfold offSavedSeedM offSavedSlice; omega)), hmM]
    have hs0_tw : HasTwiddles (submission.image .check) s0 :=
      hasTwiddles_of_mem_eq s s0 htw (hs0_reg .x2) (fun w hw => hs0_mem w (fun he => by
        rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedSlice; omega)] at hw
        unfold offSavedSlice at hw; omega))
    rcases execute_slice_loop impl compress hcomp mIdx hm7 rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
      (seeds ⟨mIdx, hm7⟩) 49 (by omega) pPtr 0 s0 hpA hpLo hpHi50
      hs0_pc (by rw [hs0_reg, hx3]) (by rw [hs0_reg, hx21]) (by rw [hs0_reg, hx25])
      hs0_mM hs0_slM hs0_seed
      (by rw [hs0_lo offRT (by unfold offRT; omega), hrt])
      (by rw [hs0_lo offRT1 (by unfold offRT1; omega), hrt1])
      (by rw [hs0_lo offRT2 (by unfold offRT2; omega), hrt2])
      (by rw [hs0_lo offRT3 (by unfold offRT3; omega), hrt3])
      (by rw [hs0_lo offZeta (by unfold offZeta; omega), hzeta])
      (by rw [hs0_lo offR1 (by unfold offR1; omega), hr1])
      (by rw [hs0_lo offR2 (by unfold offR2; omega), hr2])
      (by rw [hs0_lo offR3 (by unfold offR3; omega), hr3])
      (by rw [hs0_lo offR4 (by unfold offR4; omega), hr4])
      hs0_tw with ⟨hok1, hfail1⟩
    simp only [hmLt, ↓reduceIte] at hok1
    by_cases hcur : ∀ k (hk : k < 50),
        verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
          (extractSeedSlice (seeds ⟨mIdx, hm7⟩) ⟨49 - 49 + k, by unfold vcrSlicesPerSeed; omega⟩)
          (readBaseFoldQueryProof s0 (pPtr + bfQueryBytes * k))
    · rcases hok1 hcur with ⟨s1, st1, cy1, hst1, hcy1, hs1_pc, hs1_x25, hs1_mM, hs1_tw, hs1_reg, hs1_mem, hs1_sd, hs1_sim⟩
      have h01_sim := sim_comp_ps impl (submission.image .check) 1 st1 (1 + st1) 1 cy1 (1 + cy1) 900
        s s0 s1 .unfinished h527 hs1_sim rfl rfl
      rw [hmNxt] at hs1_mM
      have hs1_mem_s : ∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
          s1.getMem w = s.getMem w := fun w hC hS => by
        rw [hs1_mem w hC hS, hs0_mem w (fun he => by
          rw [he, word_toNat_ofNat_lt _ (by unfold scratchState offSavedSlice; omega)] at hS
          unfold offSavedSlice at hS; omega)]
      have hs1_lo : ∀ off, off + 32 ≤ 384 → readDigest s1 (scratchState + off) = readDigest s (scratchState + off) :=
        fun off hoff => readDigest_congr s1 s _ (fun k hk => hs1_mem_s _
          (Or.inr (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; unfold scratchCompress scratchState; omega))
          (Or.inl (by rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)))
      have hs1_seeds : ∀ i (hi : i < 7), readDigest s1 (scratchState + offSeeds + 32 * i) = seeds ⟨i, hi⟩ :=
        fun i hi => by
          rw [readDigest_congr s1 s _ (fun k hk => by
            rw [hs1_sd _ (by rw [word_toNat_ofNat_lt _ (by unfold scratchState offSeeds; omega)]; unfold offSeeds; omega)
                         (by rw [word_toNat_ofNat_lt _ (by unfold scratchState offSeeds; omega)]; unfold offSeeds; omega)]
            exact hs0_mem _ (word_ne_of_nat_ne _ _ (by unfold scratchState offSeeds; omega)
              (by unfold scratchState offSavedSlice; omega) (by unfold offSeeds offSavedSlice; omega))),
            hseeds i hi]
      have hs1_qp : ∀ t < 50 * (rem' + 1),
          readBaseFoldQueryProof s1 (pPtr + bfQueryBytes * 50 + bfQueryBytes * t) =
          readBaseFoldQueryProof s (pPtr + bfQueryBytes * (50 + t)) := fun t ht => by
        rw [show pPtr + bfQueryBytes * 50 + bfQueryBytes * t = pPtr + bfQueryBytes * (50 + t) by ring]
        exact readBaseFoldQueryProof_congr s1 s _ (fun off hoff => readDigest_congr s1 s _ (fun j hj => by
          have hlt : pPtr + bfQueryBytes * (50 + t) + 32 * off + 8 * j < 2 ^ 64 := by
            have : bfQueryBytes * (50 + t) + 32 * off + 8 * j ≤ bfQueryBytes * (50 * (rem' + 1 + 1)) := by
              rw [hqB]; have : 50 + t + 1 ≤ 50 * (rem' + 1 + 1) := by omega
              calc 608 * (50 + t) + 32 * off + 8 * j ≤ 608 * (50 + t) + 608 := by omega
                _ = 608 * (50 + t + 1) := by ring
                _ ≤ 608 * (50 * (rem' + 1 + 1)) := Nat.mul_le_mul_left 608 this
            rw [hMB] at hpHi; omega
          exact hs1_mem_s _
            (Or.inr (by rw [word_toNat_ofNat_lt _ hlt]; unfold scratchCompress scratchState at *; omega))
            (Or.inr (by rw [word_toNat_ofNat_lt _ hlt]; omega))))
      rcases ih (by omega) (pPtr + bfQueryBytes * 50) 0 s1
        (by rw [hqB]; omega) (by omega)
        (by rw [show pPtr + bfQueryBytes * 50 + bfQueryBytes * (50 * (rem' + 1)) =
                pPtr + bfQueryBytes * (50 * (rem' + 1 + 1)) by ring]; exact hpHi)
        hs1_pc
        (by rw [hs1_reg .x3 (by unfold CheckM1QueriesPresReg; decide), hs0_reg, hx3])
        (by rw [hs1_reg .x21 (by unfold CheckM1QueriesPresReg; decide), hs0_reg, hx21])
        hs1_x25 hs1_mM hs1_seeds
        (by rw [hs1_lo offRT (by unfold offRT; omega), hrt])
        (by rw [hs1_lo offRT1 (by unfold offRT1; omega), hrt1])
        (by rw [hs1_lo offRT2 (by unfold offRT2; omega), hrt2])
        (by rw [hs1_lo offRT3 (by unfold offRT3; omega), hrt3])
        (by rw [hs1_lo offZeta (by unfold offZeta; omega), hzeta])
        (by rw [hs1_lo offR1 (by unfold offR1; omega), hr1])
        (by rw [hs1_lo offR2 (by unfold offR2; omega), hr2])
        (by rw [hs1_lo offR3 (by unfold offR3; omega), hr3])
        (by rw [hs1_lo offR4 (by unfold offR4; omega), hr4]) hs1_tw with ⟨ih_ok, ih_fail⟩
      constructor
      · intro hall
        have hrest : ∀ t (ht : t < 50 * (rem' + 1)),
            verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
              (extractQueryIndex seeds ⟨50 * (6 - rem') + t, by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩)
              (readBaseFoldQueryProof s1 (pPtr + bfQueryBytes * 50 + bfQueryBytes * t)) := fun t ht => by
          rw [hs1_qp t ht]
          have h := hall (50 + t) (by omega)
          have hfinQ : (⟨50 * (6 - (rem' + 1)) + (50 + t), by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩ : Fin vcrNumQueries) =
              ⟨50 * (6 - rem') + t, by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hfinQ] at h
        rcases ih_ok hrest with ⟨s2, st2, cy2, hst2, hcy2, hs2_pc, hs2_x25, hs2_tw, hs2_reg, hs2_mem, hs2_sim⟩
        refine ⟨s2, (1 + st1) + st2, (1 + cy1) + cy2,
          by rw [show (rem' + 1 + 1) * (1 + 50 * checkM1OneQueryMaxSteps) =
                 (1 + 50 * checkM1OneQueryMaxSteps) + (rem' + 1) * (1 + 50 * checkM1OneQueryMaxSteps) by ring]; omega,
          by rw [show (rem' + 1 + 1) * (1 + 50 * checkM1OneQueryMaxCycles) =
                 (1 + 50 * checkM1OneQueryMaxCycles) + (rem' + 1) * (1 + 50 * checkM1OneQueryMaxCycles) by ring]; omega,
          hs2_pc,
          by rw [hs2_x25, show pPtr + bfQueryBytes * 50 + bfQueryBytes * (50 * (rem' + 1)) =
                 pPtr + bfQueryBytes * (50 * (rem' + 1 + 1)) by ring],
          hs2_tw,
          fun rg hrg => by rw [hs2_reg rg hrg, hs1_reg rg hrg, hs0_reg],
          fun w hC hS => by rw [hs2_mem w hC hS, hs1_mem_s w hC hS],
          sim_comp_ss impl (submission.image .check) (1 + st1) st2 ((1 + st1) + st2)
            (1 + cy1) cy2 ((1 + cy1) + cy2) 900 (900 * (rem' + 1)) (900 * (rem' + 1 + 1))
            s s1 s2 .unfinished h01_sim hs2_sim rfl rfl (by ring)⟩
      · intro hnot
        have hnot_rest : ¬ ∀ t (ht : t < 50 * (rem' + 1)),
            verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
              (extractQueryIndex seeds ⟨50 * (6 - rem') + t, by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩)
              (readBaseFoldQueryProof s1 (pPtr + bfQueryBytes * 50 + bfQueryBytes * t)) := fun hrest =>
          hnot (fun t ht => by
            by_cases ht50 : t < 50
            · have hc := hcur t ht50; rw [hs0_qp t ht50] at hc
              have hfinS : (⟨49 - 49 + t, by unfold vcrSlicesPerSeed; omega⟩ : Fin vcrSlicesPerSeed) =
                  ⟨t, by unfold vcrSlicesPerSeed; omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfinS] at hc
              rwa [hextract_eq mIdx t (by omega) ht50]
            · have hr := hrest (t - 50) (by omega)
              rw [hs1_qp (t - 50) (by omega), show 50 + (t - 50) = t by omega] at hr
              have hfinQ : (⟨50 * (6 - rem') + (t - 50), by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩ : Fin vcrNumQueries) =
                  ⟨50 * (6 - (rem' + 1)) + t, by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩ := Fin.ext (by dsimp; omega)
              rwa [hfinQ] at hr)
        rcases ih_fail hnot_rest with ⟨s2, cy2, qc2, hcy2, hqc2, hs2_sim⟩
        have hsim := sim_comp_ss impl (submission.image .check) (1 + st1)
          ((rem' + 1) * (1 + 50 * checkM1OneQueryMaxSteps) + 0)
          ((1 + st1) + (rem' + 1) * (1 + 50 * checkM1OneQueryMaxSteps))
          (1 + cy1) cy2 ((1 + cy1) + cy2) 900 qc2 (900 + qc2)
          s s1 s2 .failure h01_sim hs2_sim (by omega) rfl rfl
        exact ⟨s2, (1 + cy1) + cy2, 900 + qc2,
          by rw [show (rem' + 1 + 1) * (1 + 50 * checkM1OneQueryMaxCycles) =
                 (1 + 50 * checkM1OneQueryMaxCycles) + (rem' + 1) * (1 + 50 * checkM1OneQueryMaxCycles) by ring]; omega,
          by omega,
          sim_fail_pad impl (submission.image .check)
            ((1 + st1) + (rem' + 1) * (1 + 50 * checkM1OneQueryMaxSteps))
            ((rem' + 1 + 1) * (1 + 50 * checkM1OneQueryMaxSteps) + fuel)
            ((1 + cy1) + cy2) (900 + qc2) s s2 hsim
            (by rw [show (rem' + 1 + 1) * (1 + 50 * checkM1OneQueryMaxSteps) =
                    (1 + 50 * checkM1OneQueryMaxSteps) + (rem' + 1) * (1 + 50 * checkM1OneQueryMaxSteps) by ring]; omega)⟩
    · constructor
      · intro hall
        exact absurd (fun k hk => by
          rw [hs0_qp k hk]
          have h := hall k (by omega)
          have hfinS : (⟨k, by unfold vcrSlicesPerSeed; omega⟩ : Fin vcrSlicesPerSeed) =
              ⟨49 - 49 + k, by unfold vcrSlicesPerSeed; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hextract_eq mIdx k (by omega) hk, hfinS] at h
          exact h) hcur
      · intro _
        rcases hfail1 hcur with ⟨s1, cy1, qc1, hcy1, hqc1, hs1_sim⟩
        have hsim := sim_comp_ps impl (submission.image .check) 1 (50 * checkM1OneQueryMaxSteps + 0)
          (1 + 50 * checkM1OneQueryMaxSteps) 1 cy1 (1 + cy1) qc1 s s0 s1 .failure
          h527 hs1_sim (by omega) rfl
        have hle_st : 1 + 50 * checkM1OneQueryMaxSteps ≤
            (rem' + 1 + 1) * (1 + 50 * checkM1OneQueryMaxSteps) + fuel :=
          Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
        exact ⟨s1, 1 + cy1, qc1,
          Nat.le_trans (by omega : 1 + cy1 ≤ 1 + 50 * checkM1OneQueryMaxCycles)
            (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
          by omega,
          sim_fail_pad impl (submission.image .check)
            (1 + 50 * checkM1OneQueryMaxSteps)
            ((rem' + 1 + 1) * (1 + 50 * checkM1OneQueryMaxSteps) + fuel) (1 + cy1) qc1 s s1 hsim
            hle_st⟩

/-- Top-level execution spec for Mode 1 BaseFold query verification (`idx 527 → 871` or `.failure`). -/
theorem execute_check_m1_queries {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (qBase fuel : Nat)
    (hqA : qBase % 8 = 0) (hqLo : scratchState + 1152 ≤ qBase)
    (hqHi : qBase + bfQueryBytes * vcrNumQueries ≤ MEMORY_BYTES)
    (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 : Digest) (seeds : Fin vcrNumSeeds → Digest)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 527))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 qBase)
    (hmM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 0)
    (hseeds : ∀ i (hi : i < 7), readDigest s (scratchState + offSeeds + 32 * i) = seeds ⟨i, hi⟩)
    (hrt : readDigest s (scratchState + offRT) = rt)
    (hrt1 : readDigest s (scratchState + offRT1) = rt1)
    (hrt2 : readDigest s (scratchState + offRT2) = rt2)
    (hrt3 : readDigest s (scratchState + offRT3) = rt3)
    (hzeta : readDigest s (scratchState + offZeta) = zeta')
    (hr1 : readDigest s (scratchState + offR1) = r1)
    (hr2 : readDigest s (scratchState + offR2) = r2)
    (hr3 : readDigest s (scratchState + offR3) = r3)
    (hr4 : readDigest s (scratchState + offR4) = r4)
    (htw : HasTwiddles (submission.image .check) s) :
    ((∀ t : Fin vcrNumQueries,
        verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
          (extractQueryIndex seeds t)
          (readBaseFoldQueryProof s (qBase + bfQueryBytes * t.val))) →
      ∃ s' steps cy,
        steps ≤ checkM1QueriesMaxSteps ∧
        cy ≤ checkM1QueriesMaxCycles ∧
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 871) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (qBase + bfQueryBytes * vcrNumQueries) ∧
        (∀ rg : Reg, CheckM1QueriesPresReg rg → s'.getReg rg = s.getReg rg) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + 384 ∨ scratchState + 1152 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .check) steps s false) =
          pure ⟨.unfinished, s', cy, 6300⟩) ∧
    ((¬ ∀ t : Fin vcrNumQueries,
        verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
          (extractQueryIndex seeds t)
          (readBaseFoldQueryProof s (qBase + bfQueryBytes * t.val))) →
      ∃ s' cy qc,
        cy ≤ checkM1QueriesMaxCycles ∧ qc ≤ 6300 ∧
        simulateQ impl (execute (submission.image .check) (checkM1QueriesMaxSteps + fuel) s false) =
          pure ⟨.failure, s', cy, qc⟩) := by
  have hq350 : vcrNumQueries = 50 * (6 + 1) := rfl
  rcases execute_seed_loop impl compress hcomp rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 seeds 6 (by omega)
    qBase fuel s hqA hqLo (by rwa [← hq350]) hpc hx3 hx21 hx25
    (by simpa only [Nat.sub_self] using hmM) hseeds hrt hrt1 hrt2 hrt3 hzeta hr1 hr2 hr3 hr4 htw with
    ⟨hok, hfail⟩
  have hstepsEq : (6 + 1) * (1 + 50 * checkM1OneQueryMaxSteps) = checkM1QueriesMaxSteps := by
    unfold checkM1QueriesMaxSteps; ring
  have hcyclesEq : (6 + 1) * (1 + 50 * checkM1OneQueryMaxCycles) = checkM1QueriesMaxCycles := by
    unfold checkM1QueriesMaxCycles; ring
  constructor
  · intro hall
    rcases hok (fun t ht => by
      simpa only [Nat.sub_self, Nat.mul_zero, Nat.zero_add] using hall ⟨t, ht⟩) with
      ⟨s', steps, cy, hst, hcy, hpc', hx25', _, hreg', hmem', hsim'⟩
    exact ⟨s', steps, cy, by omega, by omega, hpc', by rwa [← hq350] at hx25', hreg', hmem', hsim'⟩
  · intro hnot
    have hnot' : ¬ ∀ t (ht : t < 50 * (6 + 1)),
        verifyQuery compress rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
          (extractQueryIndex seeds ⟨50 * (6 - 6) + t, by unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega⟩)
          (readBaseFoldQueryProof s (qBase + bfQueryBytes * t)) := fun h =>
      hnot (fun ⟨t, ht⟩ => by simpa only [Nat.sub_self, Nat.mul_zero, Nat.zero_add] using h t ht)
    rcases hfail hnot' with ⟨s', cy, qc, hcy, hqc, hsim'⟩
    rw [hstepsEq] at hsim'
    exact ⟨s', cy, qc, by omega, by omega, hsim'⟩

end CommitGolfCandidate.CheckMode1Queries


