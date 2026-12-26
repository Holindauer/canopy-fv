import CommitGolfCandidate.OpeningSetup
import CommitGolfCandidate.OpeningRounds
import CommitGolfCandidate.OpeningSeeds
import CommitGolfCandidate.OpeningQueries
import CommitGolfCandidate.OpeningDispatchBottom
import CommitGolfCandidate.Counting
import CommitGolfCandidate.InputMemory

/-!
# Top-Level RV64IM Execution Refinement of `submission.image .opening`

Composes `OpeningDispatchBottom`, `OpeningSetup`, `OpeningRounds`, `OpeningSeeds`, and
`OpeningQueries` into a single complete specification of `submission.run .opening` across
all three branches:
- **Empty (`|Q| = 0`):** `33` cycles, `0` oracle calls, `0`-byte proof.
- **Mode 0 (`1 ≤ |Q| < 128`):** `247 + 320 * |Q|` cycles, `0` oracle calls,
  `512 + 672 * |Q|`-byte proof (`16` cap roots + `|Q|` bottom records).
- **Mode 1 (`128 ≤ |Q|`):** `133 + t ≤ 149` oracle calls (`t = |touchedCaps Q| ≤ 16`),
  `32 * t + 213184 + 672 * |Q|`-byte proof matching `proveUpperMode1` + `|Q|` bottom records.

Also proves the generic `detImpl` bridges connecting `simulateQ (detImpl oracle)` on
`execute ... false` to both `oracle.run (execute ... true)` and `oracle.eval (simulateQ checkHandler ...)`.
-/

namespace CommitGolfCandidate.OpeningExec

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate
open CommitGolfCandidate.CanopySumcheck
open CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.Rv64Slice
open CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.ImageSlices
open CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.OpeningSetup
open CommitGolfCandidate.OpeningSetupMask
open CommitGolfCandidate.OpeningSetupCaps
open CommitGolfCandidate.OpeningSetupEncode
open CommitGolfCandidate.OpeningSetupFS
open CommitGolfCandidate.OpeningSetupWeight
open CommitGolfCandidate.OpeningRoundHelpers
open CommitGolfCandidate.OpeningRoundFoldLoop
open CommitGolfCandidate.OpeningRoundTreeAdv
open CommitGolfCandidate.OpeningRounds
open CommitGolfCandidate.OpeningSeeds
open CommitGolfCandidate.OpeningQueryLevels
open CommitGolfCandidate.OpeningQueries
open CommitGolfCandidate.OpeningDispatchBottom

/-! ## 1. Generic Deterministic Simulation Bridges (`detImpl` ↔ `Oracle.run` / `Oracle.eval`) -/

/-- Deterministic `Id` implementation of `World` using `oracle`'s public functions. -/
def detImpl (oracle : Oracle) : QueryImpl World Id
  | .inl n => (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
  | .inr (.inl x) => oracle.compression x
  | .inr (.inr (.inl x)) => oracle.permutation x
  | .inr (.inr (.inr y)) => oracle.permutation.symm y

private theorem detImpl_inr (oracle : Oracle) (q : PublicSpec.Domain) :
    detImpl oracle (.inr q) = oracle.answer (m := Id) q := by
  rcases q with x | x
  · rfl
  · rcases x with x | y <;> rfl

/-- For `allowCoins = false`, `oracle.run (execute ... false)` is deterministic and its
charged public query cost equals `res.oracleCalls`. -/
theorem execute_false_run_eq_det (oracle : Oracle) (image : Image) :
    ∀ (steps : Nat) (state : MachineState),
      let res := (simulateQ (detImpl oracle) (execute image steps state false) : Execution)
      oracle.run (execute image steps state false) = pure (res, res.oracleCalls) := by
  intro steps
  induction steps with
  | zero =>
    intro state
    simp only [execute, simulateQ_pure, oracle_run_pure]; rfl
  | succ k ih =>
    intro state
    dsimp only [execute]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    split
    · simp only [simulateQ_pure, oracle_run_pure]; rfl
    · split
      · split
        · simp only [simulateQ_pure, oracle_run_pure]; rfl
        · rename_i input _
          rw [oracle_run_public_bind]
          simp only [bind_pure_comp, oracle_run_map, ih, map_pure]
          have hdet : (simulateQ (detImpl oracle) (do
              let answer ← liftM (World.query (.inr input))
              (fun result => result.charge (oracleCycles input) 1) <$>
                execute image k (writeOracleAnswer state (state.getReg .x12) input answer) false) : Execution) =
            (simulateQ (detImpl oracle) (execute image k (writeOracleAnswer state (state.getReg .x12) input (oracle.answer (m := Id) input)) false) : Execution).charge (oracleCycles input) 1 := by
            rw [simulateQ_bind]
            have hq : simulateQ (detImpl oracle) (liftM (World.query (.inr input)) : OracleComp World _) = oracle.answer (m := Id) input :=
              detImpl_inr oracle input
            rw [hq]
            change (simulateQ (detImpl oracle) ((fun result => result.charge (oracleCycles input) 1) <$>
                execute image k (writeOracleAnswer state (state.getReg .x12) input (oracle.answer (m := Id) input)) false) : Execution) = _
            rw [map_eq_bind_pure_comp, simulateQ_bind]; rfl
          rw [hdet]; simp only [Execution.charge]
      · split
        · simp only [simulateQ_pure, oracle_run_pure]; rfl
        · simp only [simulateQ_pure, oracle_run_pure]; rfl
    · rename_i ins _ _
      split
      · simp only [simulateQ_pure, oracle_run_pure]; rfl
      · rename_i next _
        simp only [bind_pure_comp, oracle_run_map, ih next, map_pure]
        have hdet : (simulateQ (detImpl oracle) ((fun result => result.charge (instructionCycles ins) 0) <$>
            execute image k next false) : Execution) =
          (simulateQ (detImpl oracle) (execute image k next false) : Execution).charge (instructionCycles ins) 0 := by
          rw [map_eq_bind_pure_comp, simulateQ_bind]; rfl
        rw [hdet]; simp only [Execution.charge, Nat.zero_add]

private theorem execute_succ_non_ecall (image : Image) (k : Nat) (state : MachineState)
    (allowCoins : Bool) (ins : Instruction) (hf : fetch image state = some ins)
    (hne : ins ≠ Instruction.base Instr.ECALL) :
    execute image (k + 1) state allowCoins =
      match ordinaryStep state ins with
      | none => pure { exit := .failure, state := state, cycles := 1, oracleCalls := 0 }
      | some next => do
          let result ← execute image k next allowCoins
          return result.charge (instructionCycles ins) 0 := by
  dsimp only [execute]; rw [hf]
  split
  · contradiction
  · rename_i h; injection h with h; exact absurd h hne
  · rename_i _ _ h; injection h with h; subst h; rfl

/-- Whenever `execute image steps state false` does not fail under `detImpl oracle`,
running with `allowCoins = true` produces the identical `oracle.run` distribution. -/
theorem execute_true_run_eq_false (oracle : Oracle) (image : Image) :
    ∀ (steps : Nat) (state : MachineState),
      (simulateQ (detImpl oracle) (execute image steps state false) : Execution).exit ≠ .failure →
      oracle.run (execute image steps state true) = oracle.run (execute image steps state false) := by
  intro steps
  induction steps with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro state hnf
    cases hf : fetch image state with
    | none =>
      dsimp only [execute]; rw [hf]
    | some ins =>
      by_cases hecall : ins = Instruction.base Instr.ECALL
      · subst hecall
        dsimp only [execute] at hnf ⊢
        rw [hf] at hnf ⊢
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, Bool.true_and] at hnf ⊢
        split
        · rename_i hx5; simp only [hx5, ↓reduceIte] at hnf
          split
          · rename_i hoi; simp only [hoi, simulateQ_pure] at hnf; exact absurd rfl hnf
          · rename_i input hoi; simp only [hoi] at hnf
            rw [oracle_run_public_bind, oracle_run_public_bind]
            simp only [bind_pure_comp, oracle_run_map]
            have hnf' : (simulateQ (detImpl oracle) (execute image k (writeOracleAnswer state (state.getReg .x12) input (oracle.answer (m := Id) input)) false) : Execution).exit ≠ .failure := by
              rw [simulateQ_bind] at hnf
              have hq : simulateQ (detImpl oracle) (liftM (World.query (.inr input)) : OracleComp World _) = oracle.answer (m := Id) input :=
                detImpl_inr oracle input
              rw [hq] at hnf
              change ((simulateQ (detImpl oracle) (do
                  let result ← execute image k (writeOracleAnswer state (state.getReg .x12) input (oracle.answer (m := Id) input)) false
                  pure (result.charge (oracleCycles input) 1)) : Execution)).exit ≠ .failure at hnf
              rw [simulateQ_bind] at hnf; exact hnf
            rw [ih _ hnf']
        · rename_i hx5; simp only [hx5, ↓reduceIte] at hnf
          split
          · rfl
          · rename_i hx51; simp only [hx51, ↓reduceIte, simulateQ_pure] at hnf; exact absurd rfl hnf
      · rw [execute_succ_non_ecall image k state true ins hf hecall,
            execute_succ_non_ecall image k state false ins hf hecall]
        rw [execute_succ_non_ecall image k state false ins hf hecall] at hnf
        split
        · rfl
        · rename_i next hs; simp only [hs] at hnf
          simp only [bind_pure_comp, oracle_run_map]
          have hnf' : (simulateQ (detImpl oracle) (execute image k next false) : Execution).exit ≠ .failure := by
            rw [simulateQ_bind] at hnf; exact hnf
          rw [ih next hnf']

private theorem oracle_eval_pure (oracle : Oracle) {α : Type} (v : α) :
    oracle.eval (pure v : OracleComp PublicSpec α) = (v, 0) := by
  simp [Oracle.eval]; rfl

private theorem oracle_eval_bind (oracle : Oracle) {α β : Type}
    (c : OracleComp PublicSpec α) (f : α → OracleComp PublicSpec β) :
    oracle.eval (c >>= f) =
      let (v, n1) := oracle.eval c
      let (r, n2) := oracle.eval (f v)
      (r, n1 + n2) := by
  simp only [Oracle.eval, simulateQ_bind, WriterT.run_bind]; rfl

private theorem oracle_eval_query (oracle : Oracle) (q : PublicSpec.Domain) :
    oracle.eval (liftM (PublicSpec.query q) : OracleComp PublicSpec (PublicSpec.Range q)) =
      (oracle.answer (m := Id) q, 1) := by
  rcases q with x | x
  · simp [Oracle.eval, Oracle.answer, QueryImpl.withAddCost, QueryImpl.withCost]; rfl
  · rcases x with x | y <;>
      simp [Oracle.eval, Oracle.answer, QueryImpl.withAddCost, QueryImpl.withCost] <;> rfl

/-- For `allowCoins = false`, `oracle.eval (simulateQ checkHandler (execute ... false))`
equals `(res, res.oracleCalls)` where `res = simulateQ (detImpl oracle) ...`. -/
theorem execute_false_eval_eq_det (oracle : Oracle) (image : Image) :
    ∀ (steps : Nat) (state : MachineState),
      let res := (simulateQ (detImpl oracle) (execute image steps state false) : Execution)
      oracle.eval (simulateQ checkHandler (execute image steps state false)) = (res, res.oracleCalls) := by
  intro steps
  induction steps with
  | zero =>
    intro state
    simp only [execute, simulateQ_pure, oracle_eval_pure]; rfl
  | succ k ih =>
    intro state
    dsimp only [execute]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    split
    · simp only [simulateQ_pure, oracle_eval_pure]; rfl
    · split
      · split
        · simp only [simulateQ_pure, oracle_eval_pure]; rfl
        · rename_i input _
          rw [simulateQ_bind]
          change oracle.eval ((liftM (PublicSpec.query input) : OracleComp PublicSpec _) >>=
            fun answer => simulateQ checkHandler (execute image k (writeOracleAnswer state (state.getReg .x12) input answer) false >>= fun r => pure (r.charge _ 1))) = _
          rw [oracle_eval_bind, oracle_eval_query]
          dsimp only
          rw [simulateQ_bind, oracle_eval_bind, ih]
          dsimp only
          simp only [simulateQ_pure, oracle_eval_pure, Nat.add_zero]
          have hdet : (simulateQ (detImpl oracle) (do
              let answer ← liftM (World.query (.inr input))
              let result ← execute image k (writeOracleAnswer state (state.getReg .x12) input answer) false
              return result.charge (oracleCycles input) 1) : Execution) =
            (simulateQ (detImpl oracle) (execute image k (writeOracleAnswer state (state.getReg .x12) input (oracle.answer (m := Id) input)) false) : Execution).charge (oracleCycles input) 1 := by
            rw [simulateQ_bind]
            change (simulateQ (detImpl oracle) (execute image k (writeOracleAnswer state (state.getReg .x12) input (detImpl oracle (.inr input))) false >>= fun r => pure (r.charge _ 1)) : Execution) = _
            rw [detImpl_inr, simulateQ_bind]; rfl
          rw [hdet]; simp only [Execution.charge]
      · split
        · simp only [simulateQ_pure, oracle_eval_pure]; rfl
        · simp only [simulateQ_pure, oracle_eval_pure]; rfl
    · rename_i ins _ _
      split
      · simp only [simulateQ_pure, oracle_eval_pure]; rfl
      · rename_i next _
        rw [simulateQ_bind, oracle_eval_bind, ih next]
        dsimp only
        simp only [simulateQ_pure, oracle_eval_pure, Nat.add_zero]
        have hdet : (simulateQ (detImpl oracle) (do
            let result ← execute image k next false
            return result.charge (instructionCycles ins) 0) : Execution) =
          (simulateQ (detImpl oracle) (execute image k next false) : Execution).charge (instructionCycles ins) 0 := by
          rw [simulateQ_bind]; rfl
        rw [hdet]; simp only [Execution.charge, Nat.zero_add]

private theorem sim_execute_compose {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (image : Image) (n1 n2 : Nat)
    (s s1 : MachineState) (c1 o1 : Nat)
    (h1 : simulateQ impl (execute image n1 s false) = pure ⟨.unfinished, s1, c1, o1⟩) :
    simulateQ impl (execute image (n1 + n2) s false) =
      (fun r => r.charge c1 o1) <$> simulateQ impl (execute image n2 s1 false) := by
  rw [execute_add, simulateQ_bind, h1, pure_bind]
  simp only [resume, ↓reduceIte, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure, Function.comp_def]

private theorem mode1_compose_det (oracle : Oracle) (image : Image)
    (total n1 n2 n3 n4 n5 n6 n7 : Nat) (s0 s1 s2 s3 s4 s5 s6 sf : MachineState)
    (c1 c2 c3 c4 c5 c6 c7 o3 o4 o5 : Nat)
    (htot : total = n1 + (n2 + (n3 + (n4 + (n5 + (n6 + n7))))))
    (h1 : execute image n1 s0 false = pure ⟨.unfinished, s1, c1, 0⟩)
    (h2 : execute image n2 s1 false = pure ⟨.unfinished, s2, c2, 0⟩)
    (h3 : simulateQ (detImpl oracle) (execute image n3 s2 false) = (⟨.unfinished, s3, c3, o3⟩ : Execution))
    (h4 : simulateQ (detImpl oracle) (execute image n4 s3 false) = (⟨.unfinished, s4, c4, o4⟩ : Execution))
    (h5 : simulateQ (detImpl oracle) (execute image n5 s4 false) = (⟨.unfinished, s5, c5, o5⟩ : Execution))
    (h6 : execute image n6 s5 false = pure ⟨.unfinished, s6, c6, 0⟩)
    (h7 : execute image n7 s6 false = pure ⟨.success, sf, c7, 0⟩) :
    (simulateQ (detImpl oracle) (execute image total s0 false) : Execution) =
      ⟨.success, sf, c1 + (c2 + (c3 + (c4 + (c5 + (c6 + c7))))), o3 + (o4 + o5)⟩ := by
  have h67 : (simulateQ (detImpl oracle) (execute image (n6 + n7) s5 false) : Execution) =
      ⟨.success, sf, c6 + c7, 0⟩ := by
    rw [execute_compose_pure h6, h7]; simp only [pure_bind, simulateQ_pure, Execution.charge, Nat.add_zero]; rfl
  rw [htot, execute_compose_pure h1, execute_compose_pure h2]
  simp only [simulateQ_bind, simulateQ_pure]
  rw [sim_execute_compose (detImpl oracle) image n3 _ s2 s3 c3 o3 h3,
      sim_execute_compose (detImpl oracle) image n4 _ s3 s4 c4 o4 h4,
      sim_execute_compose (detImpl oracle) image n5 _ s4 s5 c5 o5 h5, h67]
  change (⟨.success, sf, c1 + (c2 + (c3 + (c4 + (c5 + (c6 + c7))))),
    0 + (0 + (o3 + (o4 + (o5 + 0))))⟩ : Execution) = _
  simp only [Nat.zero_add, Nat.add_zero]

private theorem toNat_ofNat64 (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-! ## 2. Exact Layout Constants & Initial State Lemmas (`depth = 24`) -/

private theorem len_val : LENGTH = 16777216 := rfl
private theorem mem_bytes_val : MEMORY_BYTES = 68719476736 := rfl
private theorem open_trap_val : openTrapdoorAddr = 4295032864 := rfl
private theorem open_salt_val : openSaltAddr = 5368774688 := rfl
private theorem open_idx_val : openIndicesAddr = 5905645600 := rfl
private theorem open_proof_val : openProofAddr = 10334830624 := rfl
private theorem trap_size_val : submission.sizes.trapdoor = 1610612736 := by decide
private theorem proof_size_val : submission.sizes.proof = 11274502848 := by decide
private theorem open_steps_val : submission.steps .opening = 13425967104 := by decide
private theorem scratch_state_val : scratchState = 10240 := rfl
private theorem scratch_w0_val : scratchW0 = 1024 := rfl
private theorem scratch_comp_val : scratchCompress = 256 := rfl
private theorem saved_pb_val : scratchState + offSavedProofBase = 11032 := rfl
private theorem seeds_end_val : scratchState + offSeeds + 224 = 10976 := rfl

private theorem open_init_regs (trapdoor : BitVec (8 * submission.sizes.trapdoor)) (positions : Positions) :
    let s := submission.initialState .opening (trapdoor, positions)
    s.pc = BitVec.ofNat 64 0x1000 ∧
    s.getReg .x2 = BitVec.ofNat 64 (dataBase (submission.image .opening)) ∧
    s.getReg .x12 = BitVec.ofNat 64 openTrapdoorAddr ∧
    s.getReg .x13 = BitVec.ofNat 64 openIndicesAddr ∧
    s.getReg .x15 = BitVec.ofNat 64 openProofAddr ∧
    s.getReg .x16 = BitVec.ofNat 64 positions.card := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp [Submission.initialState, inputCount, MachineState.getReg, MachineState.setReg]

private theorem open_init_twiddles (trapdoor : BitVec (8 * submission.sizes.trapdoor)) (positions : Positions) :
    HasTwiddles (submission.image .opening) (submission.initialState .opening (trapdoor, positions)) :=
  hasTwiddles_initialState .opening (trapdoor, positions) trivial

private theorem open_init_scratchW0_zero (trapdoor : BitVec (8 * submission.sizes.trapdoor)) (positions : Positions)
    (cap : Nat) (hc : cap < 16) :
    readDigest (submission.initialState .opening (trapdoor, positions)) (scratchW0 + 32 * cap) = (0 : GF256).bits := by
  have hdb : dataBase (submission.image .opening) = MEMORY_BYTES - 480 := dataBase_submission .opening
  have hdiv : (8 * submission.sizes.trapdoor + 7) / 8 = submission.sizes.trapdoor := by omega
  rw [← readBuffer_32_eq_readDigest _ _ (by rw [scratch_w0_val]; omega)]
  have hzero : ∀ j < 32,
      (submission.initialState .opening (trapdoor, positions)).getByte
        (BitVec.ofNat 64 (scratchW0 + 32 * cap + j)) = 0 := by
    intro j hj
    have hlt64 : scratchW0 + 32 * cap + j < 2 ^ 64 := by rw [scratch_w0_val]; omega
    rw [initial_input_byte submission .opening (trapdoor, positions) _ hlt64]
    unfold inputByte
    have hout1 : ¬(submission.layout.trapdoor ≤ scratchW0 + 32 * cap + j ∧
        scratchW0 + 32 * cap + j < submission.layout.trapdoor + submission.sizes.trapdoor) := by
      rw [open_layout_eq.1, open_trap_val, scratch_w0_val]; omega
    have hout2 : ¬(submission.layout.indices ≤ scratchW0 + 32 * cap + j ∧
        scratchW0 + 32 * cap + j < submission.layout.indices + 8 * (positions.sort (· ≤ ·)).length) := by
      rw [open_layout_eq.2.2.1, open_idx_val, scratch_w0_val]; omega
    have hout3 : ¬(dataBase (submission.image .opening) ≤ scratchW0 + 32 * cap + j) := by
      rw [hdb, mem_bytes_val, scratch_w0_val]; omega
    have hfind : ((submission.inputBuffers .opening (trapdoor, positions)).find? fun b =>
        decide (b.address ≤ scratchW0 + 32 * cap + j ∧ scratchW0 + 32 * cap + j < b.address + b.length)) = none := by
      simp only [Submission.inputBuffers, List.find?_cons, List.find?_nil, fixedBuffer, positionsBuffer,
        hdiv, decide_eq_false hout1, decide_eq_false hout2]
    rw [hfind]; simp only [hout3, ↓reduceIte]
  unfold readBuffer
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have hsum : (∑ j ∈ Finset.range 32,
      ((submission.initialState .opening (trapdoor, positions)).getByte
        (BitVec.ofNat 64 (scratchW0 + 32 * cap + j))).toNat * 2 ^ (8 * j)) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hzero j (Finset.mem_range.mp hj)]; simp
  rw [hsum]; simp only [Nat.zero_mod, GF256.zero_eq]; simp

private theorem open_init_index (trapdoor : BitVec (8 * submission.sizes.trapdoor)) (positions : Positions)
    (k : Nat) (hk : k < positions.card) :
    (submission.initialState .opening (trapdoor, positions)).getMem (BitVec.ofNat 64 (openIndicesAddr + 8 * k)) =
      BitVec.ofNat 64 ((positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val := by
  have hcard : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have hdiv : (8 * submission.sizes.trapdoor + 7) / 8 = submission.sizes.trapdoor := by omega
  have hidxLt : ((positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val < LENGTH :=
    ((positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).isLt
  have hbd : ((positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val < 2 ^ 64 :=
    Nat.lt_trans hidxLt (by rw [len_val]; omega)
  have hlt64 : openIndicesAddr + 8 * k < 2 ^ 64 := by rw [open_idx_val]; rw [len_val] at hcard; omega
  rw [initial_input_word submission .opening (trapdoor, positions) _ hlt64]
  have hbytes : ∀ j < 8,
      inputByte submission .opening (trapdoor, positions) (openIndicesAddr + 8 * k + j) =
      (BitVec.ofNat 64 ((positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val).extractLsb' (8 * j) 8 := by
    intro j hj
    unfold inputByte
    have hout1 : ¬(submission.layout.trapdoor ≤ openIndicesAddr + 8 * k + j ∧
        openIndicesAddr + 8 * k + j < submission.layout.trapdoor + submission.sizes.trapdoor) := by
      rw [open_layout_eq.1, open_trap_val, trap_size_val, open_idx_val]; omega
    have hin2 : openIndicesAddr ≤ openIndicesAddr + 8 * k + j ∧
        openIndicesAddr + 8 * k + j < openIndicesAddr + 8 * (positions.sort (· ≤ ·)).length := by
      rw [Finset.length_sort]; omega
    have hfind : ((submission.inputBuffers .opening (trapdoor, positions)).find? fun b =>
        decide (b.address ≤ openIndicesAddr + 8 * k + j ∧ openIndicesAddr + 8 * k + j < b.address + b.length)) =
        some (positionsBuffer openIndicesAddr positions) := by
      simp only [Submission.inputBuffers, List.find?_cons, fixedBuffer, positionsBuffer,
        hdiv, open_layout_eq.2.2.1, decide_eq_false hout1, decide_eq_true hin2]
    rw [hfind]; simp only [positionsBuffer]
    have hq : (openIndicesAddr + 8 * k + j - openIndicesAddr) / 8 = k := by omega
    have hr : (openIndicesAddr + 8 * k + j - openIndicesAddr) % 8 = j := by omega
    rw [hq, hr, List.getElem?_eq_getElem (by rw [Finset.length_sort]; exact hk)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt hbd]
  have hsum : (∑ j ∈ Finset.range 8,
      (inputByte submission .opening (trapdoor, positions) (openIndicesAddr + 8 * k + j)).toNat * 2 ^ (8 * j)) =
      ((positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val := by
    set v := ((positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val
    have heq : ∀ j ∈ Finset.range 8,
        (inputByte submission .opening (trapdoor, positions) (openIndicesAddr + 8 * k + j)).toNat * 2 ^ (8 * j) =
        (v / 2 ^ (8 * j) % 256) * 2 ^ (8 * j) := by
      intro j hj
      rw [hbytes j (Finset.mem_range.mp hj)]
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt hbd]
    rw [Finset.sum_congr rfl heq]
    have hbase : ∀ n, (∑ i ∈ Finset.range n, (v / 2 ^ (8 * i) % 256) * 2 ^ (8 * i)) = v % 2 ^ (8 * n) := by
      intro n; induction n with
      | zero => simp [Nat.mod_one]
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, Nat.mul_succ, Nat.pow_add, Nat.mod_mul,
            show 2 ^ 8 = 256 by decide, Nat.mul_comm (2 ^ (8 * m))]
    rw [hbase 8, Nat.mod_eq_of_lt hbd]
  rw [hsum]

private theorem open_init_trapdoor_digest (trapdoor : BitVec (8 * submission.sizes.trapdoor))
    (positions : Positions) (u : Nat) (hu : u < 3 * LENGTH) :
    readDigest (submission.initialState .opening (trapdoor, positions)) (openTrapdoorAddr + 32 * u) =
      trapdoor.extractLsb' (256 * u) 256 := by
  have hdiv : (8 * submission.sizes.trapdoor + 7) / 8 = submission.sizes.trapdoor := by omega
  rw [← readBuffer_32_eq_readDigest _ _ (by rw [open_trap_val]; omega)]
  have hbytes : ∀ j < 32,
      (submission.initialState .opening (trapdoor, positions)).getByte
        (BitVec.ofNat 64 (openTrapdoorAddr + 32 * u + j)) =
      trapdoor.extractLsb' (8 * (32 * u + j)) 8 := by
    intro j hj
    have hlt64 : openTrapdoorAddr + 32 * u + j < 2 ^ 64 := by rw [open_trap_val]; rw [len_val] at hu; omega
    rw [initial_input_byte submission .opening (trapdoor, positions) _ hlt64]
    unfold inputByte
    have hin : openTrapdoorAddr ≤ openTrapdoorAddr + 32 * u + j ∧
        openTrapdoorAddr + 32 * u + j < openTrapdoorAddr + submission.sizes.trapdoor := by
      rw [trap_size_val]; rw [len_val] at hu; omega
    have hfind : ((submission.inputBuffers .opening (trapdoor, positions)).find? fun b =>
        decide (b.address ≤ openTrapdoorAddr + 32 * u + j ∧ openTrapdoorAddr + 32 * u + j < b.address + b.length)) =
        some (fixedBuffer openTrapdoorAddr trapdoor) := by
      simp only [Submission.inputBuffers, List.find?_cons, fixedBuffer,
        hdiv, open_layout_eq.1, decide_eq_true hin]
    rw [hfind]; simp only [fixedBuffer]
    have hsub : openTrapdoorAddr + 32 * u + j - openTrapdoorAddr = 32 * u + j := by omega
    rw [hsub]
  simpa only [show 8 * (32 * u) = 256 * u by ring] using
    read_serialized_slice (submission.initialState .opening (trapdoor, positions))
      trapdoor (openTrapdoorAddr + 32 * u) (32 * u) 32 hbytes

/-! ## 3. Exact Resource Counts & Step Budget Verification -/

def openMode0Cycles (qLen : Nat) : Nat :=
  openPrologueSteps + openMode0HeaderSteps + openBottomHaltSteps qLen

def openMode1Steps (qLen t : Nat) : Nat :=
  openPrologueSteps + 3 + om1SetupSteps qLen t + om1AllRoundsSteps + om1SeedsSteps +
    om1QueriesSteps + openBottomHaltSteps qLen

def openMode1Cycles (qLen t : Nat) : Nat :=
  openPrologueSteps + 3 + om1SetupCycles qLen t + om1AllRoundsCycles + om1SeedsCycles +
    om1QueriesSteps + openBottomHaltSteps qLen

def openMode1Calls (t : Nat) : Nat :=
  om1SetupCalls t + om1AllRoundsCalls + 7

theorem openMode1Calls_eq (t : Nat) : openMode1Calls t = 136 + t := by
  have hc : om1AllRoundsCalls = 65 := by decide
  unfold openMode1Calls om1SetupCalls; omega

theorem openEmptyTotalSteps_le : openEmptyTotalSteps ≤ submission.steps .opening := by
  rw [open_steps_val]; unfold openEmptyTotalSteps; omega

theorem openMode0Cycles_le (qLen : Nat) (hq : qLen < canopyModeThreshold) :
    openMode0Cycles qLen ≤ submission.steps .opening := by
  rw [open_steps_val]
  unfold openMode0Cycles openPrologueSteps openMode0HeaderSteps openBottomHaltSteps openBottomPosSteps canopyModeThreshold at *
  omega

theorem openMode1Steps_le (qLen t : Nat) (hq : qLen ≤ LENGTH) (ht : t ≤ 16) :
    openMode1Steps qLen t ≤ submission.steps .opening := by
  have hfixed : openPrologueSteps + 3 + om1AllRoundsSteps + om1SeedsSteps + om1QueriesSteps + 5 ≤ 2000000 := by decide
  have hsetup : om1SetupSteps qLen t ≤ 9 * qLen + 2000000 := by
    unfold om1SetupSteps
    have h1 : om1MaskSteps qLen = 9 * qLen + 3 := by unfold om1MaskSteps; omega
    have h2 : om1CapsSteps t ≤ om1CapsSteps 16 := by unfold om1CapsSteps; omega
    have h4 : om1FsSteps t ≤ om1FsSteps 16 := by unfold om1FsSteps; omega
    have h5 : om1W0InitSteps t ≤ om1W0InitSteps 16 := by
      unfold om1W0InitSteps; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
    have hmax : 3 + om1CapsSteps 16 + om1EncodeTreeSteps + om1FsSteps 16 + om1W0InitSteps 16 ≤ 2000000 := by decide
    omega
  rw [open_steps_val]; rw [len_val] at hq
  unfold openMode1Steps openBottomHaltSteps openBottomPosSteps
  omega

/-! ## 4. Top-Level `opening` Execution Theorems -/

/-- Digest slot `u < 3 * LENGTH` stored in a serialized trapdoor. -/
def trapdoorSlot (trapdoor : BitVec (8 * submission.sizes.trapdoor)) (u : Nat) : Digest :=
  trapdoor.extractLsb' (256 * u) 256

private theorem submission_run_opening (s : Submission) (input : Input s.sizes .opening) :
    s.run .opening input =
      execute (s.image .opening) (s.steps .opening) (s.initialState .opening input) true := rfl

private theorem run_of_det (oracle : Oracle)
    (trapdoor : BitVec (8 * submission.sizes.trapdoor)) (positions : Positions)
    (sf : MachineState) (cy ca : Nat)
    (hdet : (simulateQ (detImpl oracle)
      (execute (submission.image .opening) (submission.steps .opening)
        (submission.initialState .opening (trapdoor, positions)) false) : Execution) =
      ⟨.success, sf, cy, ca⟩) :
    oracle.run (submission.run .opening (trapdoor, positions)) = pure (⟨.success, sf, cy, ca⟩, ca) := by
  rw [submission_run_opening submission (trapdoor, positions),
      execute_true_run_eq_false oracle (submission.image .opening) (submission.steps .opening) _
        (by rw [hdet]; simp),
      execute_false_run_eq_det oracle (submission.image .opening) (submission.steps .opening) _, hdet]

private theorem execute_opening_mode0 (oracle : Oracle)
    (trapdoor : BitVec (8 * submission.sizes.trapdoor)) (positions : Positions)
    (hqPos : 0 < positions.card) (hqM0 : positions.card < canopyModeThreshold) :
    let t := (touchedCaps positions).length
    let heap : Nat → Digest := trapdoorSlot trapdoor
    let salts : Nat → Digest := fun i => trapdoorSlot trapdoor (2 * LENGTH + i)
    let sortedPos := positions.sort (· ≤ ·)
    ∃ sf,
      (simulateQ (detImpl oracle)
        (execute (submission.image .opening) (submission.steps .opening)
          (submission.initialState .opening (trapdoor, positions)) false) : Execution) =
        ⟨.success, sf, openMode0Cycles positions.card, 0⟩ ∧
      sf.getReg .x11 = BitVec.ofNat 64 (expectedProofBytes positions.card t) ∧
      readUpperMode0 sf openProofAddr = (fun v => heap (16 + v.val)) ∧
      (∀ k (hk : k < positions.card),
        let pos := (sortedPos[k]'(by rw [Finset.length_sort]; exact hk)).val
        readBottomRecord sf (openProofAddr + mode0HeaderBytes + bottomRecordBytes * k) =
          (salts pos, (List.range vcrBottomDepth).map fun l => heap (((LENGTH + pos) / 2 ^ l) ^^^ 1))) := by
  intro t heap salts sortedPos
  have hq0 : positions.card ≠ 0 := by omega
  have hcard : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have hsortLen : sortedPos.length = positions.card := Finset.length_sort _
  have ht_le : t ≤ 16 := by
    change (touchedCaps positions).length ≤ 16
    rw [← capsOf_touchedPred]; exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
  set s0 := submission.initialState .opening (trapdoor, positions)
  have ⟨h0_pc, _, h0_x12, h0_x13, h0_x15, h0_x16⟩ := open_init_regs trapdoor positions
  have h0_idx := open_init_index trapdoor positions
  have h0_heap : ∀ u, u < 2 * LENGTH → readDigest s0 (openTrapdoorAddr + 32 * u) = heap u :=
    fun u hu => open_init_trapdoor_digest trapdoor positions u (by omega)
  have h0_salt : ∀ i, i < LENGTH → readDigest s0 (openSaltAddr + 32 * i) = salts i := fun i hi => by
    have haddr : openSaltAddr + 32 * i = openTrapdoorAddr + 32 * (2 * LENGTH + i) := by
      rw [← open_layout_eq.2.1]; ring
    rw [haddr]; exact open_init_trapdoor_digest trapdoor positions (2 * LENGTH + i) (by omega)
  rcases execute_open_prologue positions s0 h0_pc h0_x12 h0_x13 h0_x15 h0_x16 with
    ⟨s1, h1_pc, h1_x3, h1_x9, h1_x18, h1_x19, h1_x21, h1_x24, h1_x25, h1_x27, h1_pb, _, h1_mem, h1_ex⟩
  have h1_not_pb : ∀ addr, scratchState + 0x480 ≤ addr → addr < 2 ^ 64 →
      s1.getMem (BitVec.ofNat 64 addr) = s0.getMem (BitVec.ofNat 64 addr) := fun addr hlo hlt =>
    h1_mem _ (ofNat_ne_of_ne hlt (by rw [saved_pb_val]; omega)
      (by rw [saved_pb_val, scratch_state_val] at *; omega))
  obtain ⟨fuel, hst_eq⟩ : ∃ fuel, submission.steps .opening =
      openPrologueSteps + (openMode0HeaderSteps + (openBottomHaltSteps positions.card + fuel)) :=
    ⟨submission.steps .opening - openMode0Cycles positions.card, by
      have := openMode0Cycles_le positions.card hqM0; unfold openMode0Cycles at *; omega⟩
  have h1_caps : ∀ c (hc : c < 16), readDigest s1 (openTrapdoorAddr + 512 + 32 * c) = heap (16 + c) := fun c hc => by
    rw [readDigest_congr s1 s0 _ (fun j hj => h1_not_pb _
          (by rw [scratch_state_val, open_trap_val]; omega)
          (by rw [open_trap_val]; omega)),
        show openTrapdoorAddr + 512 + 32 * c = openTrapdoorAddr + 32 * (16 + c) by omega]
    exact h0_heap (16 + c) (by rw [len_val]; omega)
  rcases execute_open_mode0_header positions.card hqPos hqM0 (fun v => heap (16 + v.val))
    s1 h1_pc h1_x9 h1_x25 h1_x27 h1_caps with ⟨s2, h2_pc, h2_x25, h2_hdr, h2_reg, h2_mem, h2_ex⟩
  have h2_lo : ∀ addr, scratchState + 0x480 ≤ addr → addr < openProofAddr →
      s2.getMem (BitVec.ofNat 64 addr) = s0.getMem (BitVec.ofNat 64 addr) := fun addr hlo hhi => by
    have hlt64 : addr < 2 ^ 64 := by rw [open_proof_val] at hhi; omega
    rw [h2_mem _ (Or.inl (by rw [toNat_ofNat64 _ hlt64]; exact hhi)), h1_not_pb _ hlo hlt64]
  have hpHiM0 : openProofAddr + mode0HeaderBytes + bottomRecordBytes * sortedPos.length ≤ MEMORY_BYTES := by
    rw [hsortLen]
    have hle := expectedProofBytes_le_max positions.card t hcard ht_le
    unfold expectedProofBytes at hle; simp only [hq0, hqM0, ↓reduceIte] at hle
    rw [proof_size_val] at hle; rw [open_proof_val, mem_bytes_val]; omega
  rcases execute_open_bottom_halt salts heap sortedPos (by omega) (by omega) mode0HeaderBytes (by decide) hpHiM0
    s2 fuel h2_pc (by rw [h2_reg .x3 (by decide) (by decide) (by decide) (by decide), h1_x3])
    (by rw [h2_reg .x9 (by decide) (by decide) (by decide) (by decide), h1_x9])
    (by rw [h2_reg .x18 (by decide) (by decide) (by decide) (by decide), h1_x18])
    (by rw [h2_reg .x19 (by decide) (by decide) (by decide) (by decide), h1_x19])
    (by rw [h2_reg .x24 (by decide) (by decide) (by decide) (by decide), h1_x24])
    h2_x25 (by rw [h2_reg .x27 (by decide) (by decide) (by decide) (by decide), h1_x27, hsortLen])
    (by rw [h2_mem _ (Or.inl (by rw [toNat_ofNat64 _ (by rw [saved_pb_val]; omega), saved_pb_val, open_proof_val]; omega)), h1_pb])
    (fun k hk => by
      rw [h2_lo _ (by rw [scratch_state_val, open_idx_val]; omega)
            (by rw [hsortLen] at hk; rw [len_val] at hcard; rw [open_idx_val, open_proof_val]; omega)]
      exact h0_idx k (by omega))
    (fun i hi => by
      rw [readDigest_congr s2 s0 _ (fun j hj => h2_lo _
            (by rw [scratch_state_val, open_salt_val]; omega)
            (by rw [len_val] at hi; rw [open_salt_val, open_proof_val]; omega))]
      exact h0_salt i hi)
    (fun u hu1 hu2 => by
      rw [readDigest_congr s2 s0 _ (fun j hj => h2_lo _
            (by rw [scratch_state_val, open_trap_val]; omega)
            (by rw [len_val] at hu2; rw [open_trap_val, open_proof_val]; omega))]
      exact h0_heap u hu2) with ⟨sf, hf_x11, hf_recs, hf_mem, hf_ex⟩
  rw [hsortLen] at hf_x11 hf_mem hf_ex
  refine ⟨sf, ?_, ?_, ?_, fun k hk => hf_recs k (by omega)⟩
  · rw [hst_eq, execute_compose_pure h1_ex, execute_compose_pure h2_ex, hf_ex]
    simp only [pure_bind, simulateQ_pure, Execution.charge, Nat.add_zero]
    have hc : openPrologueSteps + (openMode0HeaderSteps + openBottomHaltSteps positions.card) =
        openMode0Cycles positions.card := by unfold openMode0Cycles; omega
    rw [hc]; rfl
  · simp only [expectedProofBytes, hq0, hqM0, ↓reduceIte, hf_x11]
  · funext v; unfold readUpperMode0
    have hv : readUpperMode0 s2 openProofAddr v = heap (16 + v.val) := congrFun h2_hdr v
    have hlt_hdr : ∀ j < 4, openProofAddr + 32 * v.val + 8 * j < openProofAddr + mode0HeaderBytes := by
      intro j hj; have := v.isLt; rw [open_proof_val]; unfold mode0HeaderBytes; omega
    rw [readDigest_congr sf s2 (openProofAddr + 32 * v.val) (fun j hj =>
      hf_mem (BitVec.ofNat 64 (openProofAddr + 32 * v.val + 8 * j)) (Or.inl (by
        have hlt64 : openProofAddr + 32 * v.val + 8 * j < 2 ^ 64 := by
          have := v.isLt; rw [open_proof_val]; omega
        rw [toNat_ofNat64 _ hlt64]; exact hlt_hdr j hj)))]
    exact hv

private theorem mk_vcr_eq
    {a1 b1 : List Digest} {a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 a9 b9 a10 b10 a11 b11 a12 b12 a13 b13 : Digest}
    {a14 b14 : Fin vcrNumQueries → BaseFoldQueryProof}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5)
    (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10)
    (h11 : a11 = b11) (h12 : a12 = b12) (h13 : a13 = b13) (h14 : a14 = b14) :
    VCRUpperProof.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =
      VCRUpperProof.mk b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14; rfl

private def openMode1UpperSteps (qLen t : Nat) : Nat :=
  openPrologueSteps + (3 + (om1SetupSteps qLen t + (om1AllRoundsSteps + (om1SeedsSteps + om1QueriesSteps))))

private def openMode1UpperCycles (qLen t : Nat) : Nat :=
  openPrologueSteps + (3 + (om1SetupCycles qLen t + (om1AllRoundsCycles + (om1SeedsCycles + om1QueriesSteps))))

private def openMode1ToS3Steps (qLen t : Nat) : Nat :=
  openPrologueSteps + (3 + om1SetupSteps qLen t)

private def openMode1ToS3Cycles (qLen t : Nat) : Nat :=
  openPrologueSteps + (3 + om1SetupCycles qLen t)

private def openMode1S3ToS6Steps : Nat :=
  om1AllRoundsSteps + (om1SeedsSteps + om1QueriesSteps)

private def openMode1S3ToS6Cycles : Nat :=
  om1AllRoundsCycles + (om1SeedsCycles + om1QueriesSteps)

private theorem mode1_to_s3_compose_det (oracle : Oracle) (image : Image)
    (n1 n2 n3 : Nat) (s0 s1 s2 s3 : MachineState) (c1 c2 c3 o3 : Nat)
    (h1 : execute image n1 s0 false = pure ⟨.unfinished, s1, c1, 0⟩)
    (h2 : execute image n2 s1 false = pure ⟨.unfinished, s2, c2, 0⟩)
    (h3 : simulateQ (detImpl oracle) (execute image n3 s2 false) = (⟨.unfinished, s3, c3, o3⟩ : Execution)) :
    (simulateQ (detImpl oracle) (execute image (n1 + (n2 + n3)) s0 false) : Execution) =
      ⟨.unfinished, s3, c1 + (c2 + c3), o3⟩ := by
  rw [execute_compose_pure h1, execute_compose_pure h2]
  simp only [simulateQ_bind, simulateQ_pure, h3]
  change (⟨.unfinished, s3, c1 + (c2 + c3), 0 + (0 + o3)⟩ : Execution) = _
  simp only [Nat.zero_add]

private theorem mode1_s3_to_s6_compose_det (oracle : Oracle) (image : Image)
    (n4 n5 n6 : Nat) (s3 s4 s5 s6 : MachineState) (c4 c5 c6 o4 o5 : Nat)
    (h4 : simulateQ (detImpl oracle) (execute image n4 s3 false) = (⟨.unfinished, s4, c4, o4⟩ : Execution))
    (h5 : simulateQ (detImpl oracle) (execute image n5 s4 false) = (⟨.unfinished, s5, c5, o5⟩ : Execution))
    (h6 : execute image n6 s5 false = pure ⟨.unfinished, s6, c6, 0⟩) :
    (simulateQ (detImpl oracle) (execute image (n4 + (n5 + n6)) s3 false) : Execution) =
      ⟨.unfinished, s6, c4 + (c5 + c6), o4 + o5⟩ := by
  have h6' : (simulateQ (detImpl oracle) (execute image n6 s5 false) : Execution) = ⟨.unfinished, s6, c6, 0⟩ := by
    rw [h6]; rfl
  rw [sim_execute_compose (detImpl oracle) image n4 _ s3 s4 c4 o4 h4,
      sim_execute_compose (detImpl oracle) image n5 _ s4 s5 c5 o5 h5, h6']
  change (⟨.unfinished, s6, c4 + (c5 + c6), o4 + (o5 + 0)⟩ : Execution) = _
  simp only [Nat.add_zero]

private theorem execute_opening_mode1_s0_to_s3 (oracle : Oracle)
    (trapdoor : BitVec (8 * submission.sizes.trapdoor)) (positions : Positions)
    (hqGe : canopyModeThreshold ≤ positions.card) :
    let t := (touchedCaps positions).length
    let heap : Nat → Digest := trapdoorSlot trapdoor
    let y : Fin 16 → GF256 := fun v => ⟨heap (16 + v.val)⟩
    let s0 := submission.initialState .opening (trapdoor, positions)
    ∃ s2 s3,
      Mode1SetupPost oracle.compression positions y s2 s3 ∧
      s3.getReg .x18 = BitVec.ofNat 64 openSaltAddr ∧
      s3.getReg .x19 = BitVec.ofNat 64 LENGTH ∧
      s3.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase)) = BitVec.ofNat 64 openProofAddr ∧
      (∀ addr, scratchState + 0x480 ≤ addr → addr < openProofAddr →
        s3.getMem (BitVec.ofNat 64 addr) = s0.getMem (BitVec.ofNat 64 addr)) ∧
      (simulateQ (detImpl oracle)
        (execute (submission.image .opening) (openMode1ToS3Steps positions.card t) s0 false) : Execution) =
        ⟨.unfinished, s3, openMode1ToS3Cycles positions.card t, om1SetupCalls t⟩ := by
  intro t heap y s0
  have hcard : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have ⟨h0_pc, h0_x2, h0_x12, h0_x13, h0_x15, h0_x16⟩ := open_init_regs trapdoor positions
  have h0_twid := open_init_twiddles trapdoor positions
  have h0_idx := open_init_index trapdoor positions
  have h0_heap : ∀ u, u < 2 * LENGTH → readDigest s0 (openTrapdoorAddr + 32 * u) = heap u :=
    fun u hu => open_init_trapdoor_digest trapdoor positions u (by omega)
  rcases execute_open_prologue positions s0 h0_pc h0_x12 h0_x13 h0_x15 h0_x16 with
    ⟨s1, h1_pc, h1_x3, h1_x9, h1_x18, h1_x19, h1_x21, h1_x24, h1_x25, h1_x27, h1_pb, h1_reg, h1_mem, h1_ex⟩
  have h1_not_pb : ∀ addr, scratchState + 0x480 ≤ addr → addr < 2 ^ 64 →
      s1.getMem (BitVec.ofNat 64 addr) = s0.getMem (BitVec.ofNat 64 addr) := fun addr hlo hlt =>
    h1_mem _ (ofNat_ne_of_ne hlt (by rw [saved_pb_val]; omega)
      (by rw [saved_pb_val, scratch_state_val] at *; omega))
  rcases execute_open_dispatch_mode1 positions.card hqGe (by rw [len_val] at hcard; omega) s1 h1_pc h1_x27 with
    ⟨s2, h2_pc, h2_mem, h2_reg, h2_ex⟩
  have h2_twid : HasTwiddles (submission.image .opening) s2 := by
    have hdb : dataBase (submission.image .opening) = MEMORY_BYTES - 480 := dataBase_submission .opening
    refine ⟨by rw [h2_reg .x2 (by decide), h1_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0_x2],
      fun k hk => ?_⟩
    simp only [MachineState.getMem, h2_mem]
    rw [show s1.mem _ = s1.getMem _ from rfl, h1_not_pb _
          (by rw [hdb, scratch_state_val, mem_bytes_val]; omega)
          (by rw [hdb, mem_bytes_val]; omega)]
    exact h0_twid.2 k hk
  rcases execute_om1_setup (detImpl oracle) oracle.compression (fun _ => rfl) positions (by unfold canopyModeThreshold at hqGe; omega) y s2 h2_pc
    (by rw [h2_reg .x3 (by decide), h1_x3]) (by rw [h2_reg .x9 (by decide), h1_x9])
    (by rw [h2_reg .x21 (by decide), h1_x21]) (by rw [h2_reg .x24 (by decide), h1_x24])
    (by rw [h2_reg .x25 (by decide), h1_x25]) (by rw [h2_reg .x27 (by decide), h1_x27]) h2_twid
    (fun k hk => by
      simp only [MachineState.getMem, h2_mem]
      rw [show s1.mem _ = s1.getMem _ from rfl, h1_not_pb _
            (by rw [scratch_state_val, open_idx_val]; omega)
            (by rw [len_val] at hcard; rw [open_idx_val]; omega)]
      exact h0_idx k hk)
    (fun cap hc => by
      rw [readDigest_congr s2 s0 _ (fun j hj => by
            simp only [MachineState.getMem, h2_mem]
            exact h1_not_pb _ (by rw [scratch_state_val, open_trap_val]; omega)
              (by rw [open_trap_val]; omega)),
          show openTrapdoorAddr + 512 + 32 * cap = openTrapdoorAddr + 32 * (16 + cap) by omega]
      exact h0_heap (16 + cap) (by rw [len_val]; omega))
    (fun cap hc => by
      rw [readDigest_congr s2 s0 _ (fun j hj => by
            simp only [MachineState.getMem, h2_mem]
            exact h1_mem _ (ofNat_ne_of_ne (by rw [scratch_w0_val]; omega) (by rw [saved_pb_val]; omega)
              (by rw [scratch_w0_val, saved_pb_val]; omega)))]
      exact open_init_scratchW0_zero trapdoor positions cap hc) with ⟨s3, h3_post, h3_ex⟩
  have h3_lo : ∀ addr, scratchState + 0x480 ≤ addr → addr < openProofAddr →
      s3.getMem (BitVec.ofNat 64 addr) = s0.getMem (BitVec.ofNat 64 addr) := fun addr hlo hhi => by
    have hlt64 : addr < 2 ^ 64 := by rw [open_proof_val] at hhi; omega
    have htn : (BitVec.ofNat 64 addr).toNat = addr := toNat_ofNat64 _ hlt64
    rw [h3_post.mem_outside _ (Or.inr (by rw [htn]; exact hlo)) (Or.inl (by rw [htn]; exact hhi))]
    simp only [MachineState.getMem, h2_mem]; exact h1_not_pb addr hlo hlt64
  exact ⟨s2, s3, h3_post,
    by rw [h3_post.reg_pres .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           h2_reg .x18 (by decide), h1_x18],
    by rw [h3_post.reg_pres .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           h2_reg .x19 (by decide), h1_x19],
    by rw [h3_post.savedProofBase]; simp only [MachineState.getMem, h2_mem]; exact h1_pb,
    h3_lo,
    mode1_to_s3_compose_det oracle (submission.image .opening) openPrologueSteps 3
      (om1SetupSteps positions.card t) s0 s1 s2 s3 openPrologueSteps 3
      (om1SetupCycles positions.card t) (om1SetupCalls t) h1_ex h2_ex h3_ex⟩

private theorem execute_om1_seeds_queries (oracle : Oracle)
    (t : Nat) (ht_le : t ≤ 16)
    (c0 : Fin 64 → GF256) (c1 : Fin 32 → GF256) (c2 : Fin 16 → GF256) (c3 : Fin 8 → GF256)
    (trFinal : Digest) (s4 : MachineState)
    (h4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 583))
    (h4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState)
    (h4_x21 : s4.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (h4_x25 : s4.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * t + 384))
    (h4_tr : readDigest s4 (scratchState + offTR) = trFinal)
    (h4_c0 : ∀ i (hi : i < 64), readDigest s4 (bfCodeAddr 0 + 32 * i) = (c0 ⟨i, hi⟩).bits)
    (h4_mt0 : ∀ u, 1 ≤ u → u < 64 → readDigest s4 (bfMtAddr 0 + 32 * u) = cosetNode oracle.compression 0 (by omega) c0 u)
    (h4_c1 : ∀ i (hi : i < 32), readDigest s4 (bfCodeAddr 1 + 32 * i) = (c1 ⟨i, hi⟩).bits)
    (h4_mt1 : ∀ u, 1 ≤ u → u < 32 → readDigest s4 (bfMtAddr 1 + 32 * u) = cosetNode oracle.compression 1 (by omega) c1 u)
    (h4_c2 : ∀ i (hi : i < 16), readDigest s4 (bfCodeAddr 2 + 32 * i) = (c2 ⟨i, hi⟩).bits)
    (h4_mt2 : ∀ u, 1 ≤ u → u < 16 → readDigest s4 (bfMtAddr 2 + 32 * u) = cosetNode oracle.compression 2 (by omega) c2 u)
    (h4_c3 : ∀ i (hi : i < 8), readDigest s4 (bfCodeAddr 3 + 32 * i) = (c3 ⟨i, hi⟩).bits)
    (h4_mt3 : ∀ u, 1 ≤ u → u < 8 → readDigest s4 (bfMtAddr 3 + 32 * u) = cosetNode oracle.compression 3 (by omega) c3 u) :
    let seeds : Fin vcrNumSeeds → Digest := fun m => combine oracle.compression trFinal (querySeedTag m.val)
    ∃ s6,
      s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 817) ∧
      s6.getReg .x25 = BitVec.ofNat 64 (openProofAddr + mode1HeaderBytes t) ∧
      (∀ idx : Fin vcrNumQueries,
        readBaseFoldQueryProof s6 (openProofAddr + 32 * t + 384 + bfQueryBytes * idx.val) =
          expectedBFQuery oracle.compression c0 c1 c2 c3 (extractQueryIndex seeds idx)) ∧
      (∀ reg, Om1SeedsPresReg reg → Om1QueriesPresReg reg → s6.getReg reg = s4.getReg reg) ∧
      s6.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase)) =
        s4.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase)) ∧
      (∀ addr, scratchState + 0x480 ≤ addr → addr < openProofAddr + 32 * t + 384 →
        s6.getMem (BitVec.ofNat 64 addr) = s4.getMem (BitVec.ofNat 64 addr)) ∧
      (simulateQ (detImpl oracle)
        (execute (submission.image .opening) (om1SeedsSteps + om1QueriesSteps) s4 false) : Execution) =
        ⟨.unfinished, s6, om1SeedsCycles + om1QueriesSteps, 7⟩ := by
  intro seeds
  rcases execute_om1_seeds (detImpl oracle) oracle.compression (fun _ => rfl)
    trFinal s4 h4_pc h4_x3 h4_x21 h4_tr with
    ⟨s5, h5_pc, h5_seeds, h5_reg, h5_mem, h5_ex⟩
  have h5_code_eq : ∀ addr, scratchCompress + 64 ≤ addr → addr + 32 ≤ scratchState →
      readDigest s5 addr = readDigest s4 addr := fun addr hlo hhi =>
    readDigest_congr s5 s4 addr (fun j hj => by
      have hlt64 : addr + 8 * j < 2 ^ 64 := by rw [scratch_state_val] at hhi; omega
      have hge : scratchCompress + 64 ≤ addr + 8 * j := Nat.le_trans hlo (Nat.le_add_right _ _)
      have hlt : addr + 8 * j < scratchState + offSeeds := by
        have h1 : addr + 8 * j < scratchState := by omega
        exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
      exact h5_mem (BitVec.ofNat 64 (addr + 8 * j))
        (Or.inr (by rw [toNat_ofNat64 _ hlt64]; exact hge))
        (Or.inl (by rw [toNat_ofNat64 _ hlt64]; exact hlt)))
  have hp5_lo : scratchState + 0x480 ≤ openProofAddr + 32 * t + 384 := by
    rw [scratch_state_val, open_proof_val]; omega
  have hp5_hi : openProofAddr + 32 * t + 384 + bfQueryBytes * vcrNumQueries ≤ MEMORY_BYTES := by
    rw [open_proof_val, mem_bytes_val]; unfold bfQueryBytes vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega
  rcases execute_om1_queries oracle.compression c0 c1 c2 c3 seeds (openProofAddr + 32 * t + 384)
    (by rw [open_proof_val]; omega) hp5_lo hp5_hi s5 h5_pc
    (by rw [h5_reg .x3 (by unfold Om1SeedsPresReg; decide), h4_x3])
    (by rw [h5_reg .x25 (by unfold Om1SeedsPresReg; decide), h4_x25])
    h5_seeds
    (fun i hi => by rw [h5_code_eq _ (by simp only [scratchCompress, bfCodeAddr]; omega) (by simp only [bfCodeAddr, scratchState]; omega)]; exact h4_c0 i hi)
    (fun u hu1 hu2 => by rw [h5_code_eq _ (by simp only [scratchCompress, bfMtAddr]; omega) (by simp only [bfMtAddr, scratchState]; omega)]; exact h4_mt0 u hu1 hu2)
    (fun i hi => by rw [h5_code_eq _ (by simp only [scratchCompress, bfCodeAddr]; omega) (by simp only [bfCodeAddr, scratchState]; omega)]; exact h4_c1 i hi)
    (fun u hu1 hu2 => by rw [h5_code_eq _ (by simp only [scratchCompress, bfMtAddr]; omega) (by simp only [bfMtAddr, scratchState]; omega)]; exact h4_mt1 u hu1 hu2)
    (fun i hi => by rw [h5_code_eq _ (by simp only [scratchCompress, bfCodeAddr]; omega) (by simp only [bfCodeAddr, scratchState]; omega)]; exact h4_c2 i hi)
    (fun u hu1 hu2 => by rw [h5_code_eq _ (by simp only [scratchCompress, bfMtAddr]; omega) (by simp only [bfMtAddr, scratchState]; omega)]; exact h4_mt2 u hu1 hu2)
    (fun i hi => by rw [h5_code_eq _ (by simp only [scratchCompress, bfCodeAddr]; omega) (by simp only [bfCodeAddr, scratchState]; omega)]; exact h4_c3 i hi)
    (fun u hu1 hu2 => by rw [h5_code_eq _ (by simp only [scratchCompress, bfMtAddr]; omega) (by simp only [bfMtAddr, scratchState]; omega)]; exact h4_mt3 u hu1 hu2) with
    ⟨s6, h6_pc, h6_x25, h6_qs, h6_reg, h6_mem, h6_ex⟩
  have hhdr1 : openProofAddr + 32 * t + 384 + bfQueryBytes * vcrNumQueries = openProofAddr + mode1HeaderBytes t := by
    unfold mode1HeaderBytes bfQueryBytes vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega
  refine ⟨s6, h6_pc, by rw [h6_x25, hhdr1], h6_qs,
    fun reg hr5 hr6 => by rw [h6_reg reg hr6, h5_reg reg hr5], ?_, ?_, ?_⟩
  · have htn : (BitVec.ofNat 64 (scratchState + offSavedProofBase)).toNat = scratchState + offSavedProofBase :=
      toNat_ofNat64 _ (by rw [saved_pb_val]; omega)
    rw [h6_mem _ (Or.inl (by rw [htn, saved_pb_val, scratch_state_val]; omega))
          (Or.inl (by rw [htn, saved_pb_val, open_proof_val]; omega)),
        h5_mem _ (Or.inr (by rw [htn, saved_pb_val, scratch_comp_val]; omega))
          (Or.inr (by rw [htn, saved_pb_val, seeds_end_val]; omega))]
  · intro addr hlo hhi
    have hlt64 : addr < 2 ^ 64 := by rw [open_proof_val] at hhi; omega
    have htn : (BitVec.ofNat 64 addr).toNat = addr := toNat_ofNat64 _ hlt64
    rw [h6_mem _ (Or.inr (by rw [htn, scratch_state_val]; rw [scratch_state_val] at hlo; omega)) (Or.inl (by rw [htn]; exact hhi)),
        h5_mem _ (Or.inr (by rw [htn, scratch_comp_val]; rw [scratch_state_val] at hlo; omega))
          (Or.inr (by rw [htn, seeds_end_val]; rw [scratch_state_val] at hlo; omega))]
  · have h6' : (simulateQ (detImpl oracle) (execute (submission.image .opening) om1QueriesSteps s5 false) : Execution) =
        ⟨.unfinished, s6, om1QueriesSteps, 0⟩ := by rw [h6_ex]; rfl
    rw [sim_execute_compose (detImpl oracle) (submission.image .opening) om1SeedsSteps om1QueriesSteps
          s4 s5 om1SeedsCycles 7 h5_ex, h6']
    change (⟨.unfinished, s6, om1SeedsCycles + om1QueriesSteps, 7 + 0⟩ : Execution) = _
    rw [Nat.add_zero]

private theorem let_congr {α β : Sort _} {a b : α} (hab : a = b) (f g : α → β)
    (hfg : ∀ x, f x = g x) : (let x := a; f x) = (let x := b; g x) := by
  subst hab; exact hfg a

private noncomputable def mode1RoundsSpec (compress : Compression) (capRoots : List Digest)
    (gamma : Digest) (y0 W0 : Fin 16 → GF256) (c0 : Fin 64 → GF256) : VCRUpperProof :=
  let c00 := gfToDigest (scCoeff0 0 (by omega) y0 W0)
  let c02 := gfToDigest (scCoeff2 0 (by omega) y0 W0)
  let r1 := combine compress (combine compress gamma c00) c02
  let y1 := bfFoldMsg 0 (by omega) y0 (digestToGF r1)
  let W1 := bfFoldMsg 0 (by omega) W0 (digestToGF r1)
  let c1 : Fin 32 → GF256 := bfFold 0 (by omega) c0 (digestToGF r1)
  let rt1 := cosetTreeRoot compress 1 (by omega) c1
  let st1 := combine compress r1 rt1
  let c10 := gfToDigest (scCoeff0 1 (by omega) y1 W1)
  let c12 := gfToDigest (scCoeff2 1 (by omega) y1 W1)
  let r2 := combine compress (combine compress st1 c10) c12
  let y2 := bfFoldMsg 1 (by omega) y1 (digestToGF r2)
  let W2 := bfFoldMsg 1 (by omega) W1 (digestToGF r2)
  let c2 : Fin 16 → GF256 := bfFold 1 (by omega) c1 (digestToGF r2)
  let rt2 := cosetTreeRoot compress 2 (by omega) c2
  let st2 := combine compress r2 rt2
  let c20 := gfToDigest (scCoeff0 2 (by omega) y2 W2)
  let c22 := gfToDigest (scCoeff2 2 (by omega) y2 W2)
  let r3 := combine compress (combine compress st2 c20) c22
  let y3 := bfFoldMsg 2 (by omega) y2 (digestToGF r3)
  let W3 := bfFoldMsg 2 (by omega) W2 (digestToGF r3)
  let c3 : Fin 8 → GF256 := bfFold 2 (by omega) c2 (digestToGF r3)
  let rt3 := cosetTreeRoot compress 3 (by omega) c3
  let st3 := combine compress r3 rt3
  let c30 := gfToDigest (scCoeff0 3 (by omega) y3 W3)
  let c32 := gfToDigest (scCoeff2 3 (by omega) y3 W3)
  let r4 := combine compress (combine compress st3 c30) c32
  let y4 := bfFoldMsg 3 (by omega) y3 (digestToGF r4)
  let zeta' := gfToDigest (y4 ⟨0, by unfold bfMsgLen; decide⟩)
  let trFinal := combine compress r4 zeta'
  let seeds : Fin vcrNumSeeds → Digest := fun m => combine compress trFinal (querySeedTag m.val)
  ⟨capRoots, c00, c02, rt1, c10, c12, rt2, c20, c22, rt3, c30, c32, zeta',
   fun idx => expectedBFQuery compress c0 c1 c2 c3 (extractQueryIndex seeds idx)⟩

private theorem mode1RoundsSpec_eq_proveUpperMode1_aux (compress : Compression) (positions : Positions)
    (y : Fin 16 → GF256) :
    let c0 := bfEncode 0 y
    let rt := cosetTreeRoot compress 0 (by omega) c0
    let capRoots := (touchedCaps positions).map fun v => gfToDigest (y v)
    let gamma := fsAbsorbCaps compress rt (touchedMask positions) capRoots
    let claims := (touchedCaps positions).zip (capRoots.map digestToGF)
    let W0 := rdxWeight claims (digestToGF gamma)
    mode1RoundsSpec compress capRoots gamma y W0 c0 = proveUpperMode1 compress positions y := by
  intro c0 rt capRoots gamma claims W0
  unfold mode1RoundsSpec proveUpperMode1 proveUpperMode1Aux
  refine let_congr rfl _ _ fun c00 => let_congr rfl _ _ fun c02 => let_congr rfl _ _ fun r1 => ?_
  refine let_congr rfl _ _ fun y1 => let_congr rfl _ _ fun W1 => let_congr rfl _ _ fun c1 => ?_
  refine let_congr rfl _ _ fun rt1 => let_congr rfl _ _ fun st1 => ?_
  refine let_congr rfl _ _ fun c10 => let_congr rfl _ _ fun c12 => let_congr rfl _ _ fun r2 => ?_
  refine let_congr rfl _ _ fun y2 => let_congr rfl _ _ fun W2 => let_congr rfl _ _ fun c2 => ?_
  refine let_congr rfl _ _ fun rt2 => let_congr rfl _ _ fun st2 => ?_
  refine let_congr rfl _ _ fun c20 => let_congr rfl _ _ fun c22 => let_congr rfl _ _ fun r3 => ?_
  refine let_congr rfl _ _ fun y3 => let_congr rfl _ _ fun W3 => let_congr rfl _ _ fun c3 => ?_
  refine let_congr rfl _ _ fun rt3 => let_congr rfl _ _ fun st3 => ?_
  refine let_congr rfl _ _ fun c30 => let_congr rfl _ _ fun c32 => let_congr rfl _ _ fun r4 => ?_
  refine let_congr rfl _ _ fun y4 => let_congr rfl _ _ fun zeta' => let_congr rfl _ _ fun trFinal => ?_
  refine let_congr rfl _ _ fun seeds => ?_
  rfl

private theorem mode1RoundsSpec_eq_proveUpperMode1 (compress : Compression) (positions : Positions)
    (y : Fin 16 → GF256) (c0 : Fin 64 → GF256) (capRoots : List Digest)
    (gamma : Digest) (W0 : Fin 16 → GF256)
    (hc0 : c0 = bfEncode 0 y)
    (hcap : capRoots = (touchedCaps positions).map fun c => (y c).bits)
    (hgamma : gamma = fsAbsorbCaps compress (cosetTreeRoot compress 0 (by omega) c0) (touchedMask positions) capRoots)
    (hW0 : W0 = rdxWeight ((touchedCaps positions).zip (capRoots.map digestToGF)) (digestToGF gamma)) :
    mode1RoundsSpec compress capRoots gamma y W0 c0 = proveUpperMode1 compress positions y := by
  have hcap' : capRoots = (touchedCaps positions).map fun v => gfToDigest (y v) := hcap
  rw [hW0, hgamma, hcap', hc0]
  exact mode1RoundsSpec_eq_proveUpperMode1_aux compress positions y

private theorem execute_om1_rounds_seeds_queries (oracle : Oracle)
    (t : Nat) (ht_le : t ≤ 16) (capRoots : List Digest) (hcap_len : capRoots.length = t)
    (gamma : Digest) (y W0 : Fin 16 → GF256) (c0 : Fin 64 → GF256) (s3 : MachineState)
    (htw : HasTwiddles (submission.image .opening) s3)
    (h3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 255))
    (h3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState)
    (h3_x21 : s3.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (h3_x25 : s3.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * t))
    (hround : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 0)
    (hcur : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeCur)) = BitVec.ofNat 64 2048)
    (hnext : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 6144)
    (hmt : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedMTNext)) = BitVec.ofNat 64 7168)
    (hhm : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 8)
    (hhc : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 32)
    (h3_caps : ∀ k (hk : k < t), readDigest s3 (openProofAddr + 32 * k) = capRoots[k]'(by omega))
    (h3_tr : readDigest s3 (scratchState + offTR) = gamma)
    (h3_y0 : ∀ k (hk : k < 16), readDigest s3 (scratchY0 + 32 * k) = (y ⟨k, hk⟩).bits)
    (h3_W0 : ∀ k (hk : k < 16), readDigest s3 (scratchW0 + 32 * k) = (W0 ⟨k, hk⟩).bits)
    (h3_c0 : ∀ i (hi : i < 64), readDigest s3 (scratchC0 + 32 * i) = (c0 ⟨i, hi⟩).bits)
    (h3_mt0 : ∀ u, 1 ≤ u → u < 64 → readDigest s3 (scratchMT0 + 32 * u) = cosetNode oracle.compression 0 (by omega) c0 u) :
    ∃ s6,
      s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 817) ∧
      s6.getReg .x25 = BitVec.ofNat 64 (openProofAddr + mode1HeaderBytes t) ∧
      (∀ reg, Om1RoundsPresReg reg → Om1SeedsPresReg reg → Om1QueriesPresReg reg →
        s6.getReg reg = s3.getReg reg) ∧
      s6.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase)) =
        s3.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase)) ∧
      (∀ addr, scratchState + 0x480 ≤ addr → addr < openProofAddr + 32 * t →
        s6.getMem (BitVec.ofNat 64 addr) = s3.getMem (BitVec.ofNat 64 addr)) ∧
      readUpperMode1 t s6 openProofAddr = mode1RoundsSpec oracle.compression capRoots gamma y W0 c0 ∧
      (simulateQ (detImpl oracle)
        (execute (submission.image .opening) openMode1S3ToS6Steps s3 false) : Execution) =
        ⟨.unfinished, s6, openMode1S3ToS6Cycles, om1AllRoundsCalls + 7⟩ := by
  have hp3_lo : scratchState + 2048 ≤ openProofAddr + 32 * t := by
    rw [scratch_state_val, open_proof_val]; omega
  have hp3_hi : openProofAddr + 32 * t + 384 ≤ MEMORY_BYTES - 480 := by
    rw [open_proof_val, mem_bytes_val]; omega
  rcases execute_om1_rounds (detImpl oracle) oracle.compression (fun _ => rfl)
    (openProofAddr + 32 * t) (by rw [open_proof_val]; omega) hp3_lo hp3_hi
    gamma y W0 c0 s3 htw h3_pc h3_x3 h3_x21 h3_x25
    hround hcur hnext hmt hhm hhc h3_tr h3_y0 h3_W0 h3_c0 h3_mt0 with
    ⟨s4, h4_pc, h4_x25, h4_c00, h4_c02, h4_rt1, h4_c10, h4_c12, h4_rt2, h4_c20, h4_c22, h4_rt3,
     h4_c30, h4_c32, h4_zeta, h4_tr, h4_c0, h4_mt0, h4_c1, h4_mt1, h4_c2, h4_mt2, h4_c3, h4_mt3,
     h4_reg, h4_mem, h4_ex⟩
  rcases execute_om1_seeds_queries oracle t ht_le c0 _ _ _ _ s4 h4_pc
    (by rw [h4_reg .x3 (by unfold Om1RoundsPresReg; decide), h3_x3])
    (by rw [h4_reg .x21 (by unfold Om1RoundsPresReg; decide), h3_x21])
    h4_x25 h4_tr h4_c0 h4_mt0 h4_c1 h4_mt1 h4_c2 h4_mt2 h4_c3 h4_mt3 with
    ⟨s6, h6_pc, h6_x25, h6_qs, h6_reg, h6_pb, h6_mem, h6_ex⟩
  have hs6_rd : ∀ off, off + 32 ≤ 384 →
      readDigest s6 (openProofAddr + 32 * t + off) = readDigest s4 (openProofAddr + 32 * t + off) := fun off hoff =>
    readDigest_congr s6 s4 (openProofAddr + 32 * t + off) (fun j hj =>
      h6_mem (openProofAddr + 32 * t + off + 8 * j)
        (by rw [scratch_state_val, open_proof_val]; omega) (by omega))
  have hs6_s3 : ∀ addr, scratchState + 0x480 ≤ addr → addr < openProofAddr + 32 * t →
      s6.getMem (BitVec.ofNat 64 addr) = s3.getMem (BitVec.ofNat 64 addr) := fun addr hlo hhi => by
    have hlt64 : addr < 2 ^ 64 := by rw [open_proof_val] at hhi; omega
    have htn : (BitVec.ofNat 64 addr).toNat = addr := toNat_ofNat64 _ hlt64
    rw [h6_mem addr hlo (by omega), h4_mem _ (Or.inr (Or.inl (by rw [htn]; exact hlo))) (Or.inl (by rw [htn]; exact hhi))]
  refine ⟨s6, h6_pc, h6_x25,
    fun reg hr4 hr5 hr6 => by rw [h6_reg reg hr5 hr6, h4_reg reg hr4],
    ?_, hs6_s3, ?_, ?_⟩
  · have htn : (BitVec.ofNat 64 (scratchState + offSavedProofBase)).toNat = scratchState + offSavedProofBase :=
      toNat_ofNat64 _ (by rw [saved_pb_val]; omega)
    rw [h6_pb, h4_mem _ (Or.inr (Or.inr (by rw [htn]))) (Or.inl (by rw [htn, saved_pb_val, open_proof_val]; omega))]
  · unfold readUpperMode1 mode1RoundsSpec
    refine mk_vcr_eq ?_
      (by rw [show openProofAddr + 32 * t = openProofAddr + 32 * t + 0 by omega, hs6_rd 0 (by omega), Nat.add_zero]; exact h4_c00)
      (by rw [hs6_rd 32 (by omega)]; exact h4_c02)
      (by rw [hs6_rd 64 (by omega)]; exact h4_rt1)
      (by rw [hs6_rd 96 (by omega)]; exact h4_c10)
      (by rw [hs6_rd 128 (by omega)]; exact h4_c12)
      (by rw [hs6_rd 160 (by omega)]; exact h4_rt2)
      (by rw [hs6_rd 192 (by omega)]; exact h4_c20)
      (by rw [hs6_rd 224 (by omega)]; exact h4_c22)
      (by rw [hs6_rd 256 (by omega)]; exact h4_rt3)
      (by rw [hs6_rd 288 (by omega)]; exact h4_c30)
      (by rw [hs6_rd 320 (by omega)]; exact h4_c32)
      (by rw [hs6_rd 352 (by omega)]; exact h4_zeta)
      (funext h6_qs)
    apply List.ext_getElem (by simp only [List.length_map, List.length_range, hcap_len])
    intro k hk1 _
    have hkt : k < t := by simpa using hk1
    simp only [List.getElem_map, List.getElem_range]
    rw [readDigest_congr s6 s3 (openProofAddr + 32 * k) (fun j hj =>
      hs6_s3 (openProofAddr + 32 * k + 8 * j) (by rw [scratch_state_val, open_proof_val]; omega) (by omega))]
    exact h3_caps k hkt
  · rw [openMode1S3ToS6Steps, sim_execute_compose (detImpl oracle) (submission.image .opening)
          om1AllRoundsSteps (om1SeedsSteps + om1QueriesSteps) s3 s4 om1AllRoundsCycles om1AllRoundsCalls h4_ex,
        h6_ex]
    rfl

private theorem list_map_getElem_eq_get {α β : Type _} (l : List α) (f : α → β)
    (k : Nat) (hk : k < l.length) (hkm : k < (l.map f).length) :
    (l.map f)[k]'hkm = f (l.get ⟨k, hk⟩) := by
  rw [List.getElem_map, List.get_eq_getElem]

private theorem list_len_map_map {α β γ} (l : List α) (f : α → β) (g : β → γ) :
    ((l.map f).map g).length = l.length := by
  rw [List.length_map, List.length_map]

private theorem execute_opening_mode1_s3_to_s6 (oracle : Oracle)
    (positions : Positions) (y : Fin 16 → GF256) (s2 s3 : MachineState)
    (h3_post : Mode1SetupPost oracle.compression positions y s2 s3) :
    let t := (touchedCaps positions).length
    ∃ s6,
      s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 817) ∧
      s6.getReg .x3 = BitVec.ofNat 64 scratchState ∧
      s6.getReg .x9 = BitVec.ofNat 64 openTrapdoorAddr ∧
      s6.getReg .x18 = s3.getReg .x18 ∧
      s6.getReg .x19 = s3.getReg .x19 ∧
      s6.getReg .x24 = BitVec.ofNat 64 openIndicesAddr ∧
      s6.getReg .x25 = BitVec.ofNat 64 (openProofAddr + mode1HeaderBytes t) ∧
      s6.getReg .x27 = BitVec.ofNat 64 positions.card ∧
      s6.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase)) =
        s3.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase)) ∧
      (∀ addr, scratchState + 0x480 ≤ addr → addr < openProofAddr →
        s6.getMem (BitVec.ofNat 64 addr) = s3.getMem (BitVec.ofNat 64 addr)) ∧
      readUpperMode1 t s6 openProofAddr = proveUpperMode1 oracle.compression positions y ∧
      (simulateQ (detImpl oracle)
        (execute (submission.image .opening) openMode1S3ToS6Steps s3 false) : Execution) =
        ⟨.unfinished, s6, openMode1S3ToS6Cycles, om1AllRoundsCalls + 7⟩ := by
  intro t
  have ht_le : t ≤ 16 := by
    change (touchedCaps positions).length ≤ 16
    rw [← capsOf_touchedPred]; exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
  let capRoots := (touchedCaps positions).map fun c => (y c).bits
  let gamma := fsAbsorbCaps oracle.compression (cosetTreeRoot oracle.compression 0 (by omega) (bfEncode 0 y))
    (touchedMask positions) capRoots
  have hcap_len : capRoots.length = t := List.length_map _
  have h3_W0 : ∀ k (hk : k < 16), readDigest s3 (scratchW0 + 32 * k) =
      (rdxWeight ((touchedCaps positions).zip (capRoots.map digestToGF)) ⟨gamma⟩ ⟨k, hk⟩).bits := fun k hk =>
    h3_post.w0_eq (capRoots.map digestToGF)
      (list_len_map_map (touchedCaps positions) (fun c => (y c).bits) digestToGF) ⟨k, hk⟩
  have h3_caps : ∀ k (hk : k < t), readDigest s3 (openProofAddr + 32 * k) = capRoots[k]'(by omega) := fun k hk =>
    (h3_post.proof_caps k hk).trans
      (list_map_getElem_eq_get (touchedCaps positions) (fun c => (y c).bits) k hk (by rw [hcap_len]; exact hk)).symm
  rcases execute_om1_rounds_seeds_queries oracle t ht_le capRoots hcap_len gamma y
    (rdxWeight ((touchedCaps positions).zip (capRoots.map digestToGF)) ⟨gamma⟩) (bfEncode 0 y) s3
    h3_post.twiddles h3_post.pc_eq h3_post.x3_eq h3_post.x21_eq h3_post.x25_eq
    h3_post.savedRound h3_post.savedCodeCur h3_post.savedCodeNext h3_post.savedMTNext
    h3_post.savedHalfMsg h3_post.savedHalfCode h3_caps h3_post.tr_eq h3_post.y0_eq h3_W0
    h3_post.c0_eq h3_post.mt0_eq with
    ⟨s6, h6_pc, h6_x25, h6_reg, h6_pb, h6_mem, h6_up, h6_ex⟩
  exact ⟨s6, h6_pc,
    by rw [h6_reg .x3 (by unfold Om1RoundsPresReg; decide) (by unfold Om1SeedsPresReg; decide) (by unfold Om1QueriesPresReg; decide), h3_post.x3_eq],
    by rw [h6_reg .x9 (by unfold Om1RoundsPresReg; decide) (by unfold Om1SeedsPresReg; decide) (by unfold Om1QueriesPresReg; decide), h3_post.x9_eq],
    h6_reg .x18 (by unfold Om1RoundsPresReg; decide) (by unfold Om1SeedsPresReg; decide) (by unfold Om1QueriesPresReg; decide),
    h6_reg .x19 (by unfold Om1RoundsPresReg; decide) (by unfold Om1SeedsPresReg; decide) (by unfold Om1QueriesPresReg; decide),
    by rw [h6_reg .x24 (by unfold Om1RoundsPresReg; decide) (by unfold Om1SeedsPresReg; decide) (by unfold Om1QueriesPresReg; decide), h3_post.x24_eq],
    h6_x25,
    by rw [h6_reg .x27 (by unfold Om1RoundsPresReg; decide) (by unfold Om1SeedsPresReg; decide) (by unfold Om1QueriesPresReg; decide), h3_post.x27_eq],
    h6_pb, fun addr hlo hhi => h6_mem addr hlo (by omega),
    h6_up.trans (mode1RoundsSpec_eq_proveUpperMode1 oracle.compression positions y (bfEncode 0 y) capRoots gamma
      (rdxWeight ((touchedCaps positions).zip (capRoots.map digestToGF)) ⟨gamma⟩) rfl rfl rfl rfl), h6_ex⟩

private theorem execute_opening_mode1_upper (oracle : Oracle)
    (trapdoor : BitVec (8 * submission.sizes.trapdoor)) (positions : Positions)
    (hqGe : canopyModeThreshold ≤ positions.card) :
    let t := (touchedCaps positions).length
    let heap : Nat → Digest := trapdoorSlot trapdoor
    let y : Fin 16 → GF256 := fun v => ⟨heap (16 + v.val)⟩
    let s0 := submission.initialState .opening (trapdoor, positions)
    ∃ s6,
      s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 817) ∧
      s6.getReg .x3 = BitVec.ofNat 64 scratchState ∧
      s6.getReg .x9 = BitVec.ofNat 64 openTrapdoorAddr ∧
      s6.getReg .x18 = BitVec.ofNat 64 openSaltAddr ∧
      s6.getReg .x19 = BitVec.ofNat 64 LENGTH ∧
      s6.getReg .x24 = BitVec.ofNat 64 openIndicesAddr ∧
      s6.getReg .x25 = BitVec.ofNat 64 (openProofAddr + mode1HeaderBytes t) ∧
      s6.getReg .x27 = BitVec.ofNat 64 positions.card ∧
      s6.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase)) = BitVec.ofNat 64 openProofAddr ∧
      (∀ addr, scratchState + 0x480 ≤ addr → addr < openProofAddr →
        s6.getMem (BitVec.ofNat 64 addr) = s0.getMem (BitVec.ofNat 64 addr)) ∧
      readUpperMode1 t s6 openProofAddr = proveUpperMode1 oracle.compression positions y ∧
      (simulateQ (detImpl oracle)
        (execute (submission.image .opening) (openMode1UpperSteps positions.card t) s0 false) : Execution) =
        ⟨.unfinished, s6, openMode1UpperCycles positions.card t, openMode1Calls t⟩ := by
  intro t heap y s0
  rcases execute_opening_mode1_s0_to_s3 oracle trapdoor positions hqGe with
    ⟨s2, s3, h3_post, h3_x18, h3_x19, h3_pb, h3_lo, h3_ex⟩
  rcases execute_opening_mode1_s3_to_s6 oracle positions y s2 s3 h3_post with
    ⟨s6, h6_pc, h6_x3, h6_x9, h6_x18, h6_x19, h6_x24, h6_x25, h6_x27, h6_pb, h6_lo, h6_up, h6_ex⟩
  refine ⟨s6, h6_pc, h6_x3, h6_x9, by rw [h6_x18, h3_x18], by rw [h6_x19, h3_x19],
    h6_x24, h6_x25, h6_x27, by rw [h6_pb, h3_pb],
    fun addr hlo hhi => by rw [h6_lo addr hlo hhi, h3_lo addr hlo hhi], h6_up, ?_⟩
  have hst : openMode1UpperSteps positions.card t =
      openMode1ToS3Steps positions.card t + openMode1S3ToS6Steps := by
    unfold openMode1UpperSteps openMode1ToS3Steps openMode1S3ToS6Steps; omega
  rw [hst, sim_execute_compose (detImpl oracle) (submission.image .opening) _ _ s0 s3 _ _ h3_ex, h6_ex]
  change (⟨.unfinished, s6, openMode1ToS3Cycles positions.card t + openMode1S3ToS6Cycles,
    om1SetupCalls t + (om1AllRoundsCalls + 7)⟩ : Execution) = _
  have hc : openMode1ToS3Cycles positions.card t + openMode1S3ToS6Cycles =
      openMode1UpperCycles positions.card t := by
    unfold openMode1ToS3Cycles openMode1S3ToS6Cycles openMode1UpperCycles; omega
  have ho : om1SetupCalls t + (om1AllRoundsCalls + 7) = openMode1Calls t := by
    unfold openMode1Calls; omega
  rw [hc, ho]

private theorem execute_opening_mode1 (oracle : Oracle)
    (trapdoor : BitVec (8 * submission.sizes.trapdoor)) (positions : Positions)
    (hqGe : canopyModeThreshold ≤ positions.card) :
    let t := (touchedCaps positions).length
    let heap : Nat → Digest := trapdoorSlot trapdoor
    let salts : Nat → Digest := fun i => trapdoorSlot trapdoor (2 * LENGTH + i)
    let y : Fin 16 → GF256 := fun v => ⟨heap (16 + v.val)⟩
    let sortedPos := positions.sort (· ≤ ·)
    ∃ sf,
      (simulateQ (detImpl oracle)
        (execute (submission.image .opening) (submission.steps .opening)
          (submission.initialState .opening (trapdoor, positions)) false) : Execution) =
        ⟨.success, sf, openMode1Cycles positions.card t, openMode1Calls t⟩ ∧
      sf.getReg .x11 = BitVec.ofNat 64 (expectedProofBytes positions.card t) ∧
      readUpperMode1 t sf openProofAddr = proveUpperMode1 oracle.compression positions y ∧
      (∀ k (hk : k < positions.card),
        let pos := (sortedPos[k]'(by rw [Finset.length_sort]; exact hk)).val
        readBottomRecord sf (openProofAddr + mode1HeaderBytes t + bottomRecordBytes * k) =
          (salts pos, (List.range vcrBottomDepth).map fun l => heap (((LENGTH + pos) / 2 ^ l) ^^^ 1))) := by
  intro t heap salts y sortedPos
  have hq0 : positions.card ≠ 0 := by unfold canopyModeThreshold at hqGe; omega
  have hqM0 : ¬(positions.card < canopyModeThreshold) := by omega
  have hcard : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have hsortLen : sortedPos.length = positions.card := Finset.length_sort _
  have ht_le : t ≤ 16 := by
    change (touchedCaps positions).length ≤ 16
    rw [← capsOf_touchedPred]; exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
  set s0 := submission.initialState .opening (trapdoor, positions)
  have h0_idx := open_init_index trapdoor positions
  have h0_heap : ∀ u, u < 2 * LENGTH → readDigest s0 (openTrapdoorAddr + 32 * u) = heap u :=
    fun u hu => open_init_trapdoor_digest trapdoor positions u (by omega)
  have h0_salt : ∀ i, i < LENGTH → readDigest s0 (openSaltAddr + 32 * i) = salts i := fun i hi => by
    have haddr : openSaltAddr + 32 * i = openTrapdoorAddr + 32 * (2 * LENGTH + i) := by
      rw [← open_layout_eq.2.1]; ring
    rw [haddr]; exact open_init_trapdoor_digest trapdoor positions (2 * LENGTH + i) (by omega)
  obtain ⟨fuel, hst_eq⟩ : ∃ fuel, submission.steps .opening =
      openMode1UpperSteps positions.card t + (openBottomHaltSteps positions.card + fuel) :=
    ⟨submission.steps .opening - openMode1Steps positions.card t, by
      have := openMode1Steps_le positions.card t hcard ht_le
      unfold openMode1Steps openMode1UpperSteps at *; omega⟩
  rcases execute_opening_mode1_upper oracle trapdoor positions hqGe with
    ⟨s6, h6_pc, h6_x3, h6_x9, h6_x18, h6_x19, h6_x24, h6_x25, h6_x27, h6_pb, h6_lo, h6_up, h6_ex⟩
  have hpHiM1 : openProofAddr + mode1HeaderBytes t + bottomRecordBytes * sortedPos.length ≤ MEMORY_BYTES := by
    rw [hsortLen]
    have hle := expectedProofBytes_le_max positions.card t hcard ht_le
    unfold expectedProofBytes at hle; simp only [hq0, hqM0, ↓reduceIte] at hle
    rw [proof_size_val] at hle; rw [open_proof_val, mem_bytes_val]; omega
  rcases execute_open_bottom_halt salts heap sortedPos (by omega) (by omega) (mode1HeaderBytes t)
    (by unfold mode1HeaderBytes; omega) hpHiM1 s6 fuel h6_pc h6_x3 h6_x9 h6_x18 h6_x19 h6_x24 h6_x25
    (by rw [h6_x27, hsortLen]) h6_pb
    (fun k hk => by
      rw [h6_lo _ (by rw [scratch_state_val, open_idx_val]; omega)
            (by rw [hsortLen] at hk; rw [len_val] at hcard; rw [open_idx_val, open_proof_val]; omega)]
      exact h0_idx k (by omega))
    (fun i hi => by
      rw [readDigest_congr s6 s0 _ (fun j hj => h6_lo _
            (by rw [scratch_state_val, open_salt_val]; omega)
            (by rw [len_val] at hi; rw [open_salt_val, open_proof_val]; omega))]
      exact h0_salt i hi)
    (fun u hu1 hu2 => by
      rw [readDigest_congr s6 s0 _ (fun j hj => h6_lo _
            (by rw [scratch_state_val, open_trap_val]; omega)
            (by rw [len_val] at hu2; rw [open_trap_val, open_proof_val]; omega))]
      exact h0_heap u hu2) with ⟨sf, hf_x11, hf_recs, hf_mem, hf_ex⟩
  rw [hsortLen] at hf_x11 hf_mem hf_ex
  have hsf_hdr : ∀ addr, openProofAddr ≤ addr → addr + 32 ≤ openProofAddr + mode1HeaderBytes t →
      readDigest sf addr = readDigest s6 addr := fun addr hlo hhi =>
    readDigest_congr sf s6 addr (fun j hj => hf_mem _ (Or.inl (by
      have hlt64 : addr + 8 * j < 2 ^ 64 := by
        rw [open_proof_val] at hhi; unfold mode1HeaderBytes at hhi; omega
      rw [toNat_ofNat64 _ hlt64]; omega)))
  refine ⟨sf, ?_, ?_, ?_, fun k hk => hf_recs k (by omega)⟩
  · rw [hst_eq, sim_execute_compose (detImpl oracle) (submission.image .opening) _ _ s0 s6 _ _ h6_ex]
    have hf' : (simulateQ (detImpl oracle) (execute (submission.image .opening) (openBottomHaltSteps positions.card + fuel) s6 false) : Execution) =
        ⟨.success, sf, openBottomHaltSteps positions.card, 0⟩ := by rw [hf_ex]; rfl
    rw [hf']
    change (⟨.success, sf, openMode1UpperCycles positions.card t + openBottomHaltSteps positions.card,
      openMode1Calls t + 0⟩ : Execution) = _
    have hc : openMode1UpperCycles positions.card t + openBottomHaltSteps positions.card =
        openMode1Cycles positions.card t := by unfold openMode1UpperCycles openMode1Cycles; omega
    rw [hc, Nat.add_zero]
  · simp only [expectedProofBytes, hq0, hqM0, ↓reduceIte, hf_x11]
  · rw [← h6_up]; dsimp only [readUpperMode1]
    refine mk_vcr_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply List.ext_getElem (by simp only [List.length_map, List.length_range]; rfl)
      intro k hk1 _
      have hkt : k < t := by simpa using hk1
      simp only [List.getElem_map, List.getElem_range]
      exact hsf_hdr (openProofAddr + 32 * k) (Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · exact hsf_hdr (openProofAddr + 32 * t) (Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · exact hsf_hdr (openProofAddr + 32 * t + 32) (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · exact hsf_hdr (openProofAddr + 32 * t + 64) (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · exact hsf_hdr (openProofAddr + 32 * t + 96) (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · exact hsf_hdr (openProofAddr + 32 * t + 128) (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · exact hsf_hdr (openProofAddr + 32 * t + 160) (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · exact hsf_hdr (openProofAddr + 32 * t + 192) (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · exact hsf_hdr (openProofAddr + 32 * t + 224) (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · exact hsf_hdr (openProofAddr + 32 * t + 256) (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · exact hsf_hdr (openProofAddr + 32 * t + 288) (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · exact hsf_hdr (openProofAddr + 32 * t + 320) (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · exact hsf_hdr (openProofAddr + 32 * t + 352) (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
        (by unfold mode1HeaderBytes; rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)
    · funext idx
      have hq_lo : ∀ off, openProofAddr ≤ openProofAddr + 32 * t + 384 + bfQueryBytes * idx.val + 32 * off := fun off => by
        rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact Nat.le_add_right _ _
      have hq_hi : ∀ off, off < 19 →
          openProofAddr + 32 * t + 384 + bfQueryBytes * idx.val + 32 * off + 32 ≤ openProofAddr + mode1HeaderBytes t := by
        intro off hoff
        have hlt : idx.val < vcrNumQueries := idx.isLt
        have hsub : 32 * t + 384 + bfQueryBytes * idx.val + 32 * off + 32 ≤ mode1HeaderBytes t := by
          unfold mode1HeaderBytes bfQueryBytes vcrNumQueries vcrNumSeeds vcrSlicesPerSeed
          unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed at hlt
          omega
        have heq : openProofAddr + 32 * t + 384 + bfQueryBytes * idx.val + 32 * off + 32 =
            openProofAddr + (32 * t + 384 + bfQueryBytes * idx.val + 32 * off + 32) := by ring
        rw [heq]; exact Nat.add_le_add_left hsub _
      exact readBaseFoldQueryProof_congr sf s6 (openProofAddr + 32 * t + 384 + bfQueryBytes * idx.val)
        (fun off hoff => hsf_hdr _ (hq_lo off) (hq_hi off hoff))

/-- Top-level opening execution theorem covering all three modes (`|Q| = 0`, Mode 0, Mode 1). -/
theorem execute_opening (oracle : Oracle)
    (trapdoor : BitVec (8 * submission.sizes.trapdoor)) (positions : Positions) :
    let t := (touchedCaps positions).length
    let heap : Nat → Digest := trapdoorSlot trapdoor
    let salts : Nat → Digest := fun i => trapdoorSlot trapdoor (2 * LENGTH + i)
    let y : Fin 16 → GF256 := fun v => ⟨heap (16 + v.val)⟩
    let sortedPos := positions.sort (· ≤ ·)
    let cycles :=
      if positions.card = 0 then openEmptyTotalSteps
      else if positions.card < canopyModeThreshold then openMode0Cycles positions.card
      else openMode1Cycles positions.card t
    let calls :=
      if positions.card < canopyModeThreshold then 0 else openMode1Calls t
    ∃ s',
      oracle.run (submission.run .opening (trapdoor, positions)) =
        pure (⟨.success, s', cycles, calls⟩, calls) ∧
      s'.getReg .x11 = BitVec.ofNat 64 (expectedProofBytes positions.card t) ∧
      (0 < positions.card → positions.card < canopyModeThreshold →
        readUpperMode0 s' openProofAddr = fun v => heap (16 + v.val)) ∧
      (canopyModeThreshold ≤ positions.card →
        readUpperMode1 t s' openProofAddr = proveUpperMode1 oracle.compression positions y) ∧
      (0 < positions.card → ∀ k (hk : k < positions.card),
        let hdr := if positions.card < canopyModeThreshold then mode0HeaderBytes else mode1HeaderBytes t
        let pos := (sortedPos[k]'(by rw [Finset.length_sort]; exact hk)).val
        readBottomRecord s' (openProofAddr + hdr + bottomRecordBytes * k) =
          (salts pos, (List.range vcrBottomDepth).map fun l => heap (((LENGTH + pos) / 2 ^ l) ^^^ 1))) := by
  intro t heap salts y sortedPos cycles calls
  by_cases hq0 : positions.card = 0
  · set s0 := submission.initialState .opening (trapdoor, positions)
    have ⟨h0_pc, _, h0_x12, h0_x13, h0_x15, h0_x16⟩ := open_init_regs trapdoor positions
    rcases execute_open_prologue positions s0 h0_pc h0_x12 h0_x13 h0_x15 h0_x16 with
      ⟨s1, h1_pc, _, _, _, _, _, _, _, h1_x27, _, _, _, h1_ex⟩
    let fuel := submission.steps .opening - openEmptyTotalSteps
    have hst_eq : submission.steps .opening = openPrologueSteps + (5 + fuel) := by
      have := openEmptyTotalSteps_le; dsimp only [fuel]; unfold openEmptyTotalSteps openPrologueSteps at *; omega
    rcases execute_open_empty s1 fuel h1_pc (by rw [h1_x27, hq0]; rfl) with ⟨sf, _, hf_x11, hf_ex⟩
    have hdet : (simulateQ (detImpl oracle) (execute (submission.image .opening) (submission.steps .opening) s0 false) : Execution) =
        ⟨.success, sf, openEmptyTotalSteps, 0⟩ := by
      rw [hst_eq, execute_compose_pure h1_ex, hf_ex]
      simp only [pure_bind, simulateQ_pure, Execution.charge, Nat.add_zero]
      have : openPrologueSteps + 5 = openEmptyTotalSteps := rfl
      rw [this]; rfl
    refine ⟨sf, ?_, ?_, fun h => by omega, fun h => by unfold canopyModeThreshold at h; omega, fun h => by omega⟩
    · simp only [cycles, calls, hq0, ↓reduceIte, show 0 < canopyModeThreshold from by decide]
      exact run_of_det oracle trapdoor positions sf openEmptyTotalSteps 0 hdet
    · simp only [expectedProofBytes, hq0, ↓reduceIte, hf_x11]; rfl
  · by_cases hqM0 : positions.card < canopyModeThreshold
    · rcases execute_opening_mode0 oracle trapdoor positions (by omega) hqM0 with
        ⟨sf, hdet, hx11, hhdr, hrecs⟩
      refine ⟨sf, ?_, hx11, fun _ _ => hhdr, fun h => by omega, fun _ k hk => ?_⟩
      · simp only [cycles, calls, hq0, hqM0, ↓reduceIte]
        exact run_of_det oracle trapdoor positions sf (openMode0Cycles positions.card) 0 hdet
      · simp only [hqM0, ↓reduceIte]; exact hrecs k hk
    · rcases execute_opening_mode1 oracle trapdoor positions (by omega) with
        ⟨sf, hdet, hx11, hhdr, hrecs⟩
      refine ⟨sf, ?_, hx11, fun _ h => by omega, fun _ => hhdr, fun _ k hk => ?_⟩
      · simp only [cycles, calls, hq0, hqM0, ↓reduceIte]
        exact run_of_det oracle trapdoor positions sf (openMode1Cycles positions.card t) (openMode1Calls t) hdet
      · simp only [hqM0, ↓reduceIte]; exact hrecs k hk

end CommitGolfCandidate.OpeningExec
