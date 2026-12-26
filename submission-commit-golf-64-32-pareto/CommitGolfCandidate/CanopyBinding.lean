import CommitGolfCandidate.CheckExec
import CommitGolfCandidate.CanopyROMSoundness
import CommitGolfCandidate.CompressionSampling

/-!
# Certificate Field 8: Full 120-bit Position Binding (`submission_binding`)

Proves `submission.scheme.Binding` for the Phase 2 Canopy Sumcheck-VCR + BaseFold RV64IM
submission by reducing any `budget`-bounded binding adversary to the master ROM soundness bound
`CanopyROMSoundness.canopy_rom_bad_bound`:

1. Enforce the adversary's public-query budget via `limitPublicQueries adversary budget`.
2. When a conflicting claim `(rt, I₀, a₀, pf₀, I₁, a₁, pf₁)` is returned, replay:
   - the upper verification queries of both openings (Mode 0: `63` calls; Mode 1: `≤ 6336` calls), and
   - the bottom 20-level Merkle path + 8-block salted leaf hash (`28` calls) of both openings at
     the conflicting index `i ∈ I₀ ∩ I₁`.
   Total replay overhead is at most `2 * (6336 + 28) = 12728 ≤ 13000` queries.
3. Under lazy compression logging (`logRun`), if the replay accepts under `LogGood log ∧ ¬ HasBadQuery log`:
   - `extract_mode0_of_good_log` / `extract_mode1_of_good_log` extract messages `m₀, m₁ : Fin 16 → GF256`
     within Hamming distance `≤ 16` of `extractCosetWord log 0 _ rt` that agree with the opened cap
     roots `cap₀, cap₁` at `capIdx = i >> 20`.
   - `unique_decoding` forces `m₀ = m₁`, hence `cap₀ = cap₁`.
   - Collision-freeness of `log` (`LogNoCollision`) unwinds both 20-step bottom paths and both 8-block
     salted leaf chains at index `i`, forcing `a₀[i] = a₁[i]`, contradicting `a₀[i] ≠ a₁[i]`.
4. Applying `canopy_rom_bad_bound` and averaging over the independent permutation yields
   `Pr[Breaks ∧ calls ≤ budget] ≤ budget / 2^120` for all `budget ≥ 1`.
-/

namespace CommitGolfCandidate.CanopyBinding

local instance canopyBindingDiscreteSpace {α : Type} : MeasurableSpace α := ⊤

open CommitGolf
open OracleComp OracleSpec OracleComp.DeferredSampling
open CommitGolfCandidate
open CommitGolfCandidate.CanopyProximity
open CommitGolfCandidate.CanopySumcheck
open CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.CanopyROMTrace
open CommitGolfCandidate.CanopyROMSoundness
open CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.OpeningSetupMask
open CommitGolfCandidate.OpeningSetupCaps
open CommitGolfCandidate.OpeningExec
open CommitGolfCandidate.CheckSlices
open CommitGolfCandidate.CheckBottom
open CommitGolfCandidate.CheckExec

/-! ## 1. `LogExt`, `logRun` Monotonicity, and `combineM` -/

/-- `log1` extends `log0` if every cached compression entry in `log0` is preserved in `log1`. -/
def LogExt (log0 log1 : QueryLog) : Prop :=
  ∀ x y, logCache log0 x = some y → logCache log1 x = some y

lemma LogExt.refl (log : QueryLog) : LogExt log log := fun _ _ h => h

lemma LogExt.trans {l0 l1 l2 : QueryLog} (h01 : LogExt l0 l1) (h12 : LogExt l1 l2) :
    LogExt l0 l2 := fun x y h => h12 x y (h01 x y h)

lemma LogExt.cons_fresh {log : QueryLog} {x : CompressionSpec.Domain} {y : Digest}
    (hfresh : logCache log x = none) : LogExt log ((x, y) :: log) := by
  intro k v hk
  have hne : k ≠ x := fun heq => by subst heq; rw [hfresh] at hk; cases hk
  rw [logCache_cons]
  have hq := QueryCache.cacheQuery_of_ne (logCache log) (y : CompressionSpec.Range x) hne
  exact hq.trans hk

lemma LogExt.cOfLog_eq {l0 l1 : QueryLog} (hext : LogExt l0 l1)
    {x : CompressionSpec.Domain} {y : Digest} (h : logCache l0 x = some y) :
    cOfLog l1 x = y :=
  cOfLog_eq_of_logCache_eq_some (hext x y h)

lemma LogExt.ne_none {l0 l1 : QueryLog} (hext : LogExt l0 l1)
    {x : CompressionSpec.Domain} {y : Digest} (h : logCache l0 x = some y) :
    logCache l1 x ≠ none := by
  rw [hext x y h]; exact Option.some_ne_none y

lemma logRun_bind (permutation : Perm) {α β : Type}
    (c : OracleComp World α) (f : α → OracleComp World β) (log : QueryLog) :
    logRun permutation (c >>= f) log =
      (logRun permutation c log) >>= fun p => logRun permutation (f p.1) p.2 := by
  simp only [logRun, simulateQ_bind, StateT.run_bind]

/-- A single public compression query `combine L R = compress (R ++ L)`. -/
def combineM (L R : Digest) : OracleComp World Digest :=
  (liftM (World.query (.inr (.inl ((R ++ L : CompressionSpec.Domain))))) :
    OracleComp World (World.Range (.inr (.inl ((R ++ L : CompressionSpec.Domain)))))) >>= pure

lemma combineM_bound (L R : Digest) : PublicQueryBound (combineM L R) 1 := by
  unfold combineM PublicQueryBound
  change Oracle.callCost (.inr (.inl ((R ++ L : CompressionSpec.Domain)))) ≤ 1 ∧ ∀ _, True
  exact ⟨Nat.le_refl 1, fun _ => trivial⟩

lemma combineM_oracle_run (oracle : Oracle) (L R : Digest) :
    oracle.run (combineM L R) = pure (combine oracle.compression L R, 1) := by
  unfold combineM
  erw [oracle_run_public_bind, oracle_run_pure, pure_bind]
  rfl

lemma combineM_logRun_support (permutation : Perm) (L R : Digest) (log0 : QueryLog)
    (res : Digest × QueryLog) (hres : res ∈ support (logRun permutation (combineM L R) log0)) :
    LogExt log0 res.2 ∧ logCache res.2 (R ++ L) = some res.1 := by
  let inp : CompressionSpec.Domain := R ++ L
  let res' : World.Range (.inr (.inl inp)) × QueryLog := res
  have hres' : res' ∈ support (logRun permutation
      ((liftM (World.query (.inr (.inl inp))) : OracleComp World (World.Range (.inr (.inl inp)))) >>= pure) log0) := hres
  rw [logRun_compress] at hres'
  cases hc : logCache log0 inp with
  | some y =>
    rw [hc] at hres'
    dsimp only at hres'
    rw [logRun_pure, support_pure, Set.mem_singleton_iff] at hres'
    have hEq : res = (y, log0) := hres'
    rw [hEq]
    exact ⟨LogExt.refl log0, hc⟩
  | none =>
    rw [hc] at hres'
    dsimp only at hres'
    rw [mem_support_bind_iff] at hres'
    rcases hres' with ⟨y, _, hy⟩
    erw [logRun_pure, support_pure, Set.mem_singleton_iff] at hy
    have hEq : res = (y, (inp, y) :: log0) := hy
    rw [hEq]
    refine ⟨LogExt.cons_fresh hc, ?_⟩
    rw [logCache_cons]
    exact QueryCache.cacheQuery_self (logCache log0) inp (y : CompressionSpec.Range inp)

private lemma climbPathInLog_cons_odd (log : QueryLog) (cur sib : Digest) (pos : Nat)
    (rest : List Digest) (hodd : pos % 2 = 1) :
    climbPathInLog log cur pos (sib :: rest) ↔
      logCache log (cur ++ sib) ≠ none ∧
      climbPathInLog log (combine (cOfLog log) sib cur) (pos / 2) rest := by
  rw [climbPathInLog]
  exact Eq.to_iff (congrArg (fun x : CompressionSpec.Domain =>
    logCache log x ≠ none ∧ climbPathInLog log (cOfLog log x) (pos / 2) rest) (ite_eq_left hodd))

private lemma climbPathInLog_cons_even (log : QueryLog) (cur sib : Digest) (pos : Nat)
    (rest : List Digest) (heven : pos % 2 ≠ 1) :
    climbPathInLog log cur pos (sib :: rest) ↔
      logCache log (sib ++ cur) ≠ none ∧
      climbPathInLog log (combine (cOfLog log) cur sib) (pos / 2) rest := by
  rw [climbPathInLog]
  exact Eq.to_iff (congrArg (fun x : CompressionSpec.Domain =>
    logCache log x ≠ none ∧ climbPathInLog log (cOfLog log x) (pos / 2) rest) (ite_eq_right heven))

/-! ## 2. Monadic Replays (`foldl`, `climbPath`, `leafDigest`, `cosetNode`, `verifyUpperMode1`) -/

/-- Replay `xs.foldl (combine c) acc` making exactly `xs.length` compression queries. -/
def foldlCombineM (acc : Digest) : List Digest → OracleComp World Digest
  | [] => pure acc
  | x :: rest => do
      let next ← combineM acc x
      foldlCombineM next rest

lemma foldlCombineM_bound (acc : Digest) (xs : List Digest) :
    PublicQueryBound (foldlCombineM acc xs) xs.length := by
  induction xs generalizing acc with
  | nil => trivial
  | cons x rest ih =>
    simp only [foldlCombineM, List.length_cons]
    rw [show rest.length + 1 = 1 + rest.length by omega]
    exact public_query_bound_bind (combineM_bound acc x) fun next => ih next

lemma foldlCombineM_oracle_run (oracle : Oracle) (acc : Digest) (xs : List Digest) :
    oracle.run (foldlCombineM acc xs) =
      pure (xs.foldl (combine oracle.compression) acc, xs.length) := by
  induction xs generalizing acc with
  | nil => exact oracle_run_pure _ _
  | cons x rest ih =>
    simp only [foldlCombineM, List.foldl_cons, List.length_cons]
    rw [oracle_run_bind, combineM_oracle_run, pure_bind]
    dsimp only
    rw [ih, pure_bind]
    simp only [Nat.add_comm 1]

lemma foldlCombineM_logRun_support (permutation : Perm) (acc : Digest) (xs : List Digest)
    (log0 : QueryLog) (res : Digest × QueryLog)
    (hres : res ∈ support (logRun permutation (foldlCombineM acc xs) log0)) :
    LogExt log0 res.2 ∧
    ∀ log2, LogExt res.2 log2 →
      res.1 = xs.foldl (combine (cOfLog log2)) acc ∧ foldlInLog log2 acc xs := by
  induction xs generalizing acc log0 with
  | nil =>
    rw [foldlCombineM, logRun_pure, support_pure, Set.mem_singleton_iff] at hres
    subst hres
    exact ⟨LogExt.refl _, fun _ _ => ⟨rfl, trivial⟩⟩
  | cons x rest ih =>
    simp only [foldlCombineM, logRun_bind, mem_support_bind_iff] at hres
    rcases hres with ⟨⟨next, log1⟩, hstep, hrest⟩
    have ⟨hext01, hcache1⟩ := combineM_logRun_support permutation acc x log0 (next, log1) hstep
    have ⟨hext12, hih⟩ := ih next log1 hrest
    refine ⟨hext01.trans hext12, fun log2 hext2 => ?_⟩
    have hnext_eq : next = combine (cOfLog log2) acc x :=
      ((hext12.trans hext2).cOfLog_eq hcache1).symm
    have ⟨hres_eq, hfold⟩ := hih log2 hext2
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.foldl_cons, ← hnext_eq]; exact hres_eq
    · exact (hext12.trans hext2).ne_none hcache1
    · change foldlInLog log2 (combine (cOfLog log2) acc x) rest
      rw [← hnext_eq]; exact hfold

/-- Replay `climbPath c cur pos sibs` making exactly `sibs.length` compression queries. -/
def climbPathM (cur : Digest) (pos : Nat) : List Digest → OracleComp World Digest
  | [] => pure cur
  | sib :: rest =>
      (if pos % 2 = 1 then combineM sib cur else combineM cur sib) >>= fun next =>
      climbPathM next (pos / 2) rest

lemma climbPathM_bound (cur : Digest) (pos : Nat) (sibs : List Digest) :
    PublicQueryBound (climbPathM cur pos sibs) sibs.length := by
  induction sibs generalizing cur pos with
  | nil => trivial
  | cons sib rest ih =>
    simp only [climbPathM, List.length_cons]
    rw [show rest.length + 1 = 1 + rest.length by omega]
    by_cases hodd : pos % 2 = 1
    · simp only [hodd, ↓reduceIte]
      exact public_query_bound_bind (combineM_bound sib cur) fun next => ih next (pos / 2)
    · simp only [hodd, ↓reduceIte]
      exact public_query_bound_bind (combineM_bound cur sib) fun next => ih next (pos / 2)

lemma climbPathM_oracle_run (oracle : Oracle) (cur : Digest) (pos : Nat) (sibs : List Digest) :
    oracle.run (climbPathM cur pos sibs) =
      pure (climbPath oracle.compression cur pos sibs, sibs.length) := by
  induction sibs generalizing cur pos with
  | nil => exact oracle_run_pure _ _
  | cons sib rest ih =>
    simp only [climbPathM, climbPath, List.length_cons]
    by_cases hodd : pos % 2 = 1
    · simp only [hodd, ↓reduceIte]
      rw [oracle_run_bind, combineM_oracle_run, pure_bind]
      dsimp only
      rw [ih, pure_bind]
      simp only [Nat.add_comm 1]
    · simp only [hodd, ↓reduceIte]
      rw [oracle_run_bind, combineM_oracle_run, pure_bind]
      dsimp only
      rw [ih, pure_bind]
      simp only [Nat.add_comm 1]

lemma climbPathM_logRun_support (permutation : Perm) (cur : Digest) (pos : Nat) (sibs : List Digest)
    (log0 : QueryLog) (res : Digest × QueryLog)
    (hres : res ∈ support (logRun permutation (climbPathM cur pos sibs) log0)) :
    LogExt log0 res.2 ∧
    ∀ log2, LogExt res.2 log2 →
      res.1 = climbPath (cOfLog log2) cur pos sibs ∧ climbPathInLog log2 cur pos sibs := by
  induction sibs generalizing cur pos log0 with
  | nil =>
    rw [climbPathM, logRun_pure, support_pure, Set.mem_singleton_iff] at hres
    subst hres
    exact ⟨LogExt.refl _, fun _ _ => ⟨rfl, trivial⟩⟩
  | cons sib rest ih =>
    by_cases hodd : pos % 2 = 1
    · simp only [climbPathM, hodd, ↓reduceIte, logRun_bind, mem_support_bind_iff] at hres
      rcases hres with ⟨⟨next, log1⟩, hstep, hrest⟩
      have ⟨hext01, hcache1⟩ := combineM_logRun_support permutation sib cur log0 (next, log1) hstep
      have ⟨hext12, hih⟩ := ih next (pos / 2) log1 hrest
      refine ⟨hext01.trans hext12, fun log2 hext2 => ?_⟩
      have hnext_eq : next = combine (cOfLog log2) sib cur :=
        ((hext12.trans hext2).cOfLog_eq hcache1).symm
      have ⟨hres_eq, hcl⟩ := hih log2 hext2
      refine ⟨?_, ?_⟩
      · simp only [climbPath, hodd, ↓reduceIte, ← hnext_eq]; exact hres_eq
      · rw [climbPathInLog_cons_odd _ _ _ _ _ hodd, ← hnext_eq]
        exact ⟨(hext12.trans hext2).ne_none hcache1, hcl⟩
    · simp only [climbPathM, hodd, ↓reduceIte, logRun_bind, mem_support_bind_iff] at hres
      rcases hres with ⟨⟨next, log1⟩, hstep, hrest⟩
      have ⟨hext01, hcache1⟩ := combineM_logRun_support permutation cur sib log0 (next, log1) hstep
      have ⟨hext12, hih⟩ := ih next (pos / 2) log1 hrest
      refine ⟨hext01.trans hext12, fun log2 hext2 => ?_⟩
      have hnext_eq : next = combine (cOfLog log2) cur sib :=
        ((hext12.trans hext2).cOfLog_eq hcache1).symm
      have ⟨hres_eq, hcl⟩ := hih log2 hext2
      refine ⟨?_, ?_⟩
      · simp only [climbPath, hodd, ↓reduceIte, ← hnext_eq]; exact hres_eq
      · rw [climbPathInLog_cons_even _ _ _ _ _ hodd, ← hnext_eq]
        exact ⟨(hext12.trans hext2).ne_none hcache1, hcl⟩

/-- Express `leafPure` as a left fold over `List.range n`. -/
lemma leafPure_eq_foldl (c : Compression) :
    ∀ (n : Nat) (acc : Digest) (f : Nat → Digest) (off : Nat),
      leafPure c n acc f off = ((List.range n).map fun k => f (off + k)).foldl (combine c) acc
  | 0, _, _, _ => rfl
  | n + 1, acc, f, off => by
    rw [leafPure, List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons, Nat.add_zero]
    rw [leafPure_eq_foldl c n (combine c acc (f off)) f (off + 1)]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_def]; congr 1; omega

lemma check_leafDigest_eq_foldl (c : Compression) (salt : Digest) (val : Entry) :
    CheckExec.leafDigest c salt val = ((List.range 8).map (entryBlockDigest val)).foldl (combine c) salt := by
  unfold CheckExec.leafDigest
  simpa only [Nat.zero_add] using leafPure_eq_foldl c 8 salt (entryBlockDigest val) 0

/-- Replay the 8-block salted leaf hash. -/
def leafDigestM (salt : Digest) (val : Entry) : OracleComp World Digest :=
  foldlCombineM salt ((List.range 8).map (entryBlockDigest val))

lemma leafDigestM_bound (salt : Digest) (val : Entry) :
    PublicQueryBound (leafDigestM salt val) 8 := by
  simpa [leafDigestM] using foldlCombineM_bound salt ((List.range 8).map (entryBlockDigest val))

lemma leafDigestM_oracle_run (oracle : Oracle) (salt : Digest) (val : Entry) :
    oracle.run (leafDigestM salt val) = pure (CheckExec.leafDigest oracle.compression salt val, 8) := by
  unfold leafDigestM
  rw [foldlCombineM_oracle_run, ← check_leafDigest_eq_foldl]
  simp

/-- Replay the subtree rooted at heap index `u` of height `d` in the 64-leaf level-0 coset tree. -/
def cosetNode0M (w : Fin 64 → GF256) : Nat → Nat → OracleComp World Digest
  | 0, u =>
    if hu : 32 ≤ u ∧ u < 64 then
      combineM (gfToDigest (w ⟨u - 32, by omega⟩)) (gfToDigest (w ⟨u, hu.2⟩))
    else pure 0
  | d + 1, u => do
    let L ← cosetNode0M w d (2 * u)
    let R ← cosetNode0M w d (2 * u + 1)
    combineM L R

lemma cosetNode0M_bound (w : Fin 64 → GF256) (d u : Nat) :
    PublicQueryBound (cosetNode0M w d u) (2 ^ (d + 1) - 1) := by
  induction d generalizing u with
  | zero =>
    simp only [cosetNode0M, Nat.zero_add, pow_one, show 2 - 1 = 1 from rfl]
    split
    · exact combineM_bound _ _
    · trivial
  | succ d ih =>
    simp only [cosetNode0M]
    have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    have hsum : 2 ^ (d + 1 + 1) - 1 = (2 ^ (d + 1) - 1) + ((2 ^ (d + 1) - 1) + 1) := by
      rw [pow_succ']; omega
    rw [hsum]
    exact public_query_bound_bind (ih (2 * u)) fun L =>
      public_query_bound_bind (ih (2 * u + 1)) fun R =>
        combineM_bound L R

private lemma cosetNode0_leaf_eq (c : Compression) (w : Fin 64 → GF256)
    (u : Nat) (hlo : 32 ≤ u) (hhi : u < 64) :
    cosetNode c 0 (by omega) w u =
      combine c (gfToDigest (w ⟨u - 32, by omega⟩)) (gfToDigest (w ⟨u, hhi⟩)) := by
  have hleaf := cosetNode_leaf c 0 (by omega) w ⟨u - 32, by change u - 32 < 32; omega⟩
  have hidx : bfCodeLen 1 + (u - 32) = u := by change 32 + (u - 32) = u; omega
  rw [hidx] at hleaf
  rw [hleaf]
  congr 2
  exact congrArg w (Fin.ext (by change u - 32 + 32 = u; omega))

lemma cosetNode0M_oracle_run (oracle : Oracle) (w : Fin 64 → GF256) (d : Nat) :
    ∀ u, d ≤ 5 → 2 ^ (5 - d) ≤ u → u < 2 ^ (6 - d) →
      oracle.run (cosetNode0M w d u) =
        pure (cosetNode oracle.compression 0 (by omega) w u, 2 ^ (d + 1) - 1) := by
  induction d with
  | zero =>
    intro u _ hlo hhi
    have hu : 32 ≤ u ∧ u < 64 := ⟨by simpa using hlo, by simpa using hhi⟩
    simp only [cosetNode0M, hu, and_self, ↓reduceDIte, combineM_oracle_run]
    rw [cosetNode0_leaf_eq oracle.compression w u hu.1 hu.2]
    rfl
  | succ d ih =>
    intro u hd hlo hhi
    have hpow5 : 2 ^ (5 - d) = 2 * 2 ^ (5 - (d + 1)) := by
      rw [show 5 - d = (5 - (d + 1)) + 1 by omega, pow_succ']
    have hpow6 : 2 ^ (6 - d) = 2 * 2 ^ (6 - (d + 1)) := by
      rw [show 6 - d = (6 - (d + 1)) + 1 by omega, pow_succ']
    have hu0 : 0 < u := by
      have : 1 ≤ 2 ^ (5 - (d + 1)) := Nat.one_le_pow _ _ (by omega); omega
    have hult : u < bfCodeLen 1 := by
      change u < 32
      have : 2 ^ (6 - (d + 1)) ≤ 32 := by
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 6 - (d + 1) ≤ 5 by omega)
        simpa using this
      omega
    have hL := ih (2 * u) (by omega) (by omega) (by omega)
    have hR := ih (2 * u + 1) (by omega) (by omega) (by omega)
    have hstep := cosetNode_step oracle.compression 0 (by omega) w u hu0 hult
    have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    have hsum : (2 ^ (d + 1) - 1) + ((2 ^ (d + 1) - 1) + 1) = 2 ^ (d + 1 + 1) - 1 := by
      rw [pow_succ']; omega
    simp only [cosetNode0M]
    rw [oracle_run_bind, hL, pure_bind]
    dsimp only
    rw [oracle_run_bind, hR, pure_bind]
    dsimp only
    rw [combineM_oracle_run, pure_bind]
    dsimp only
    rw [pure_bind]
    dsimp only
    rw [← hstep, hsum]

/-- Predicate that every internal and leaf node in the subtree of `u` of height `d` in `MT_top`
has its compression query present in `log`. -/
def cosetSubtreeInLog (log : QueryLog) (w : Fin 64 → GF256) (d u : Nat) : Prop :=
  ∀ k ≤ d, ∀ v, u * 2 ^ k ≤ v → v < (u + 1) * 2 ^ k →
    if v < 32 then
      logCache log (cosetNode (cOfLog log) 0 (by omega) w (2 * v + 1) ++
                    cosetNode (cOfLog log) 0 (by omega) w (2 * v)) ≠ none
    else if hv : v < 64 then
      logCache log (gfToDigest (w ⟨v, hv⟩) ++ gfToDigest (w ⟨v - 32, by omega⟩)) ≠ none
    else True

lemma cosetNode0M_logRun_support (permutation : Perm) (w : Fin 64 → GF256) (d : Nat) :
    ∀ u, d ≤ 5 → 2 ^ (5 - d) ≤ u → u < 2 ^ (6 - d) →
      ∀ (log0 : QueryLog) (res : Digest × QueryLog),
        res ∈ support (logRun permutation (cosetNode0M w d u) log0) →
        LogExt log0 res.2 ∧
        ∀ log2, LogExt res.2 log2 →
          res.1 = cosetNode (cOfLog log2) 0 (by omega) w u ∧
          cosetSubtreeInLog log2 w d u := by
  induction d with
  | zero =>
    intro u _ hlo hhi log0 res hres
    have hu : 32 ≤ u ∧ u < 64 := ⟨by simpa using hlo, by simpa using hhi⟩
    simp only [cosetNode0M, hu, and_self, ↓reduceDIte] at hres
    have ⟨hext, hcache⟩ := combineM_logRun_support permutation _ _ log0 res hres
    refine ⟨hext, fun log2 hext2 => ⟨?_, ?_⟩⟩
    · rw [cosetNode0_leaf_eq (cOfLog log2) w u hu.1 hu.2]
      exact (hext2.cOfLog_eq hcache).symm
    · intro k hk v hvlo hvhi
      have hk0 : k = 0 := by omega
      subst hk0
      have hvu : v = u := by simp only [Nat.pow_zero, Nat.mul_one] at hvlo hvhi; omega
      rw [hvu]
      have hnot32 : ¬(u < 32) := by omega
      simp only [hnot32, ↓reduceIte, hu.2, ↓reduceDIte]
      exact hext2.ne_none hcache
  | succ d ih =>
    intro u hd hlo hhi log0 res hres
    have hpow5 : 2 ^ (5 - d) = 2 * 2 ^ (5 - (d + 1)) := by
      rw [show 5 - d = (5 - (d + 1)) + 1 by omega, pow_succ']
    have hpow6 : 2 ^ (6 - d) = 2 * 2 ^ (6 - (d + 1)) := by
      rw [show 6 - d = (6 - (d + 1)) + 1 by omega, pow_succ']
    have hu0 : 0 < u := by
      have : 1 ≤ 2 ^ (5 - (d + 1)) := Nat.one_le_pow _ _ (by omega); omega
    have hult : u < 32 := by
      have : 2 ^ (6 - (d + 1)) ≤ 32 := by
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 6 - (d + 1) ≤ 5 by omega)
        simpa using this
      omega
    simp only [cosetNode0M, logRun_bind, mem_support_bind_iff] at hres
    rcases hres with ⟨⟨L, log1⟩, hL, ⟨R, log2⟩, hR, hComb⟩
    have ⟨hext01, ihL⟩ := ih (2 * u) (by omega) (by omega) (by omega) log0 (L, log1) hL
    have ⟨hext12, ihR⟩ := ih (2 * u + 1) (by omega) (by omega) (by omega) log1 (R, log2) hR
    have ⟨hext23, hcache⟩ := combineM_logRun_support permutation L R log2 res hComb
    refine ⟨hext01.trans (hext12.trans hext23), fun logF hextF => ?_⟩
    have ⟨hLeq, hsubL⟩ := ihL logF (hext12.trans (hext23.trans hextF))
    have ⟨hReq, hsubR⟩ := ihR logF (hext23.trans hextF)
    dsimp only at hLeq hReq
    refine ⟨?_, ?_⟩
    · rw [cosetNode_step (cOfLog logF) 0 (by omega) w u hu0 (by change u < 32; exact hult),
          ← hLeq, ← hReq]
      exact (hextF.cOfLog_eq hcache).symm
    · intro k hk v hvlo hvhi
      cases k with
      | zero =>
        have hvu : v = u := by simp only [Nat.pow_zero, Nat.mul_one] at hvlo hvhi; omega
        rw [hvu, ite_eq_left hult, ← hLeq, ← hReq]
        exact hextF.ne_none hcache
      | succ k' =>
        have hpowS : 2 ^ (k' + 1) = 2 * 2 ^ k' := pow_succ' 2 k'
        have hk'le : k' ≤ d := by omega
        by_cases hleft : v < (2 * u + 1) * 2 ^ k'
        · have hloL : 2 * u * 2 ^ k' ≤ v := by
            have hmul : u * (2 * 2 ^ k') = 2 * u * 2 ^ k' := by ring
            rw [hpowS, hmul] at hvlo; exact hvlo
          exact hsubL k' hk'le v hloL hleft
        · have hloR : (2 * u + 1) * 2 ^ k' ≤ v := Nat.le_of_not_lt hleft
          have hhiR : v < (2 * u + 1 + 1) * 2 ^ k' := by
            have hmul : (u + 1) * (2 * 2 ^ k') = (2 * u + 1 + 1) * 2 ^ k' := by ring
            rw [hpowS, hmul] at hvhi; exact hvhi
          exact hsubR k' hk'le v hloR hhiR

private lemma nat_xor_one_of_odd (u : Nat) (hodd : u % 2 = 1) : u ^^^ 1 = 2 * (u / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero => simp [Nat.testBit_zero, hodd]
  | succ k =>
    have h1 : Nat.testBit 1 (k + 1) = false :=
      Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2; omega)
    rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, show 2 * (u / 2) / 2 = u / 2 by omega]

private lemma nat_xor_one_of_even (u : Nat) (heven : u % 2 = 0) : u ^^^ 1 = 2 * (u / 2) + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero => simp [Nat.testBit_zero, heven]
  | succ k =>
    have h1 : Nat.testBit 1 (k + 1) = false :=
      Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2; omega)
    rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ,
        show (2 * (u / 2) + 1) / 2 = u / 2 by omega]

/-- From `cosetSubtreeInLog log w 5 1`, derive `cosetTreeInLog log 0 _ w`. -/
lemma cosetTreeInLog_of_subtree (log : QueryLog) (w : Fin 64 → GF256)
    (hsub : cosetSubtreeInLog log w 5 1) :
    cosetTreeInLog log 0 (by omega) w := by
  intro q
  have hq : q.val < 32 := q.isLt
  have hleafIn : logCache log
      (gfToDigest (w ⟨q.val + bfCodeLen 1, by change q.val + 32 < 64; omega⟩) ++
       gfToDigest (w ⟨q.val, by omega⟩)) ≠ none := by
    have h := hsub 5 (Nat.le_refl 5) (32 + q.val) (by omega) (by omega)
    have hnot32 : ¬(32 + q.val < 32) := by omega
    have hlt64 : 32 + q.val < 64 := by omega
    simp only [hnot32, ↓reduceIte, hlt64, ↓reduceDIte] at h
    have h1 : (⟨32 + q.val, hlt64⟩ : Fin 64) = ⟨q.val + bfCodeLen 1, by change q.val + 32 < 64; omega⟩ :=
      Fin.ext (by change 32 + q.val = q.val + 32; omega)
    have h2 : (⟨32 + q.val - 32, by omega⟩ : Fin 64) = ⟨q.val, by omega⟩ :=
      Fin.ext (by change 32 + q.val - 32 = q.val; omega)
    rw [h1, h2] at h
    exact h
  refine ⟨hleafIn, ?_⟩
  have hleafEq : combine (cOfLog log)
      (gfToDigest (w ⟨q.val, by omega⟩))
      (gfToDigest (w ⟨q.val + bfCodeLen 1, by change q.val + 32 < 64; omega⟩)) =
      cosetNode (cOfLog log) 0 (by omega) w (32 + q.val) :=
    (cosetNode_leaf (cOfLog log) 0 (by omega) w q).symm
  change climbPathInLog log
    (combine (cOfLog log) (gfToDigest (w ⟨q.val, by omega⟩))
      (gfToDigest (w ⟨q.val + bfCodeLen 1, by change q.val + 32 < 64; omega⟩)))
    q.val (cosetSiblings (cOfLog log) 0 (by omega) w q.val)
  rw [hleafEq]
  have haux : ∀ (steps : Nat) (u : Nat), steps ≤ 5 → 2 ^ steps ≤ u → u < 2 ^ (steps + 1) →
      climbPathInLog log (cosetNode (cOfLog log) 0 (by omega) w u) (u - 2 ^ steps)
        ((List.range steps).map fun l => cosetNode (cOfLog log) 0 (by omega) w ((u / 2 ^ l) ^^^ 1)) := by
    intro steps
    induction steps with
    | zero => intro _ _ _ _; simp [climbPathInLog]
    | succ s ih =>
      intro u hsu hulo huhi
      have hpow_succ : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
      have hp_lo : 2 ^ s ≤ u / 2 := by rw [hpow_succ] at hulo; omega
      have hp_hi : u / 2 < 2 ^ (s + 1) := by rw [pow_succ' 2 (s + 1)] at huhi; omega
      have hp_lt32 : u / 2 < 32 := by
        have : 2 ^ (s + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hsu
        omega
      have hp_pos : 0 < u / 2 := by have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by omega); omega
      have hpar_in : logCache log (cosetNode (cOfLog log) 0 (by omega) w (2 * (u / 2) + 1) ++
          cosetNode (cOfLog log) 0 (by omega) w (2 * (u / 2))) ≠ none := by
        have h := hsub s (by omega) (u / 2) (by omega) (by omega)
        simpa only [hp_lt32, ↓reduceIte] using h
      have hst := cosetNode_step (cOfLog log) 0 (by omega) w (u / 2) hp_pos (by change u / 2 < 32; exact hp_lt32)
      have hmod_eq : (u - 2 ^ (s + 1)) % 2 = u % 2 := by rw [hpow_succ]; omega
      have hdiv_eq : (u - 2 ^ (s + 1)) / 2 = u / 2 - 2 ^ s := by rw [hpow_succ]; omega
      have hmap : List.map ((fun l => cosetNode (cOfLog log) 0 (by omega) w ((u / 2 ^ l) ^^^ 1)) ∘ Nat.succ)
          (List.range s) =
          (List.range s).map fun l => cosetNode (cOfLog log) 0 (by omega) w (((u / 2) / 2 ^ l) ^^^ 1) := by
        apply List.map_congr_left; intro l _
        simp only [Function.comp_def, pow_succ', Nat.div_div_eq_div_mul]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.pow_zero, Nat.div_one]
      rw [hmap]
      by_cases hodd : u % 2 = 1
      · rw [climbPathInLog_cons_odd _ _ _ _ _ (by rw [hmod_eq]; exact hodd)]
        rw [hdiv_eq]
        have hxor := nat_xor_one_of_odd u hodd
        have hu_eq : u = 2 * (u / 2) + 1 := by omega
        rw [hxor]
        have hnode : cosetNode (cOfLog log) 0 (by omega) w (2 * (u / 2) + 1) =
            cosetNode (cOfLog log) 0 (by omega) w u :=
          congrArg (cosetNode (cOfLog log) 0 (by omega) w) hu_eq.symm
        have hpar' : logCache log (cosetNode (cOfLog log) 0 (by omega) w u ++
            cosetNode (cOfLog log) 0 (by omega) w (2 * (u / 2))) ≠ none := by
          rw [← hnode]; exact hpar_in
        have hcomb : combine (cOfLog log) (cosetNode (cOfLog log) 0 (by omega) w (2 * (u / 2)))
            (cosetNode (cOfLog log) 0 (by omega) w u) = cosetNode (cOfLog log) 0 (by omega) w (u / 2) := by
          rw [← hnode]; exact hst.symm
        rw [hcomb]
        exact ⟨hpar', ih (u / 2) (by omega) hp_lo hp_hi⟩
      · rw [climbPathInLog_cons_even _ _ _ _ _ (by rw [hmod_eq]; exact hodd)]
        rw [hdiv_eq]
        have heven : u % 2 = 0 := by omega
        have hxor := nat_xor_one_of_even u heven
        have hu_eq : u = 2 * (u / 2) := by omega
        rw [hxor]
        have hnode : cosetNode (cOfLog log) 0 (by omega) w (2 * (u / 2)) =
            cosetNode (cOfLog log) 0 (by omega) w u :=
          congrArg (cosetNode (cOfLog log) 0 (by omega) w) hu_eq.symm
        have hpar' : logCache log (cosetNode (cOfLog log) 0 (by omega) w (2 * (u / 2) + 1) ++
            cosetNode (cOfLog log) 0 (by omega) w u) ≠ none := by
          rw [← hnode]; exact hpar_in
        have hcomb : combine (cOfLog log) (cosetNode (cOfLog log) 0 (by omega) w u)
            (cosetNode (cOfLog log) 0 (by omega) w (2 * (u / 2) + 1)) =
            cosetNode (cOfLog log) 0 (by omega) w (u / 2) := by
          rw [← hnode]; exact hst.symm
        rw [hcomb]
        exact ⟨hpar', ih (u / 2) (by omega) hp_lo hp_hi⟩
  have h := haux 5 (32 + q.val) (Nat.le_refl 5) (by omega) (by omega)
  have hsub32 : 32 + q.val - 2 ^ 5 = q.val := by omega
  rw [hsub32] at h
  exact h

/-- Replay one BaseFold 4-level query proof (`≤ 18` compression queries). -/
noncomputable def verifyQueryM (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 : Digest)
    (q : Fin 32) (qp : BaseFoldQueryProof) : OracleComp World Bool :=
  if qp.sib0.length = 5 ∧ qp.sib1.length = 4 ∧ qp.sib2.length = 3 ∧ qp.sib3.length = 2 then do
    let q0 := q.val
    let q1 := q.val % 16
    let q2 := q.val % 8
    let q3 := q.val % 4
    let h0 ← combineM qp.L0 qp.R0
    let c0 ← climbPathM h0 q0 qp.sib0
    let v1 := gfToDigest (bfFoldPair 0 q0 (digestToGF qp.L0) (digestToGF qp.R0) (digestToGF r1))
    let (L1, R1) := placePair v1 qp.coset1 (decide (16 ≤ q0))
    let h1 ← combineM L1 R1
    let c1 ← climbPathM h1 q1 qp.sib1
    let v2 := gfToDigest (bfFoldPair 1 q1 (digestToGF L1) (digestToGF R1) (digestToGF r2))
    let (L2, R2) := placePair v2 qp.coset2 (decide (8 ≤ q1))
    let h2 ← combineM L2 R2
    let c2 ← climbPathM h2 q2 qp.sib2
    let v3 := gfToDigest (bfFoldPair 2 q2 (digestToGF L2) (digestToGF R2) (digestToGF r3))
    let (L3, R3) := placePair v3 qp.coset3 (decide (4 ≤ q2))
    let h3 ← combineM L3 R3
    let c3 ← climbPathM h3 q3 qp.sib3
    let v4 := gfToDigest (bfFoldPair 3 q3 (digestToGF L3) (digestToGF R3) (digestToGF r4))
    return decide (c0 = rt ∧ c1 = rt1 ∧ c2 = rt2 ∧ c3 = rt3 ∧ v4 = zeta')
  else pure false

lemma verifyQueryM_bound (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 : Digest)
    (q : Fin 32) (qp : BaseFoldQueryProof) :
    PublicQueryBound (verifyQueryM rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 q qp) 18 := by
  unfold verifyQueryM
  split
  · rename_i hlen
    rcases hlen with ⟨hs0, hs1, hs2, hs3⟩
    dsimp only
    rw [show (18 : Nat) = 1 + (5 + (1 + (4 + (1 + (3 + (1 + (2 + 0))))))) by decide]
    refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
    refine public_query_bound_bind (hs0 ▸ climbPathM_bound _ _ _) fun _ => ?_
    refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
    refine public_query_bound_bind (hs1 ▸ climbPathM_bound _ _ _) fun _ => ?_
    refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
    refine public_query_bound_bind (hs2 ▸ climbPathM_bound _ _ _) fun _ => ?_
    refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
    refine public_query_bound_bind (hs3 ▸ climbPathM_bound _ _ _) fun _ => ?_
    trivial
  · trivial

lemma verifyQueryM_oracle_run (oracle : Oracle) (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 : Digest)
    (q : Fin 32) (qp : BaseFoldQueryProof) :
    ∃ b n, oracle.run (verifyQueryM rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 q qp) = pure (b, n) ∧
      (b = true ↔ verifyQuery oracle.compression rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 q qp) := by
  unfold verifyQueryM
  by_cases hlen : qp.sib0.length = 5 ∧ qp.sib1.length = 4 ∧ qp.sib2.length = 3 ∧ qp.sib3.length = 2
  · rw [ite_eq_left hlen]
    rw [oracle_run_bind, combineM_oracle_run, pure_bind]; dsimp only
    rw [oracle_run_bind, climbPathM_oracle_run, pure_bind]; dsimp only
    rw [oracle_run_bind, combineM_oracle_run, pure_bind]; dsimp only
    rw [oracle_run_bind, climbPathM_oracle_run, pure_bind]; dsimp only
    rw [oracle_run_bind, combineM_oracle_run, pure_bind]; dsimp only
    rw [oracle_run_bind, climbPathM_oracle_run, pure_bind]; dsimp only
    rw [oracle_run_bind, combineM_oracle_run, pure_bind]; dsimp only
    rw [oracle_run_bind, climbPathM_oracle_run, pure_bind]; dsimp only
    rw [oracle_run_pure, pure_bind]; dsimp only
    simp only [pure_bind]
    refine ⟨_, _, rfl, ?_⟩
    rw [decide_eq_true_iff]
    unfold verifyQuery
    dsimp only
    exact ⟨fun ⟨h0, h1, h2, h3, h4⟩ => ⟨hlen.1, hlen.2.1, hlen.2.2.1, hlen.2.2.2, h0, h1, h2, h3, h4⟩,
           fun ⟨_, _, _, _, h0, h1, h2, h3, h4⟩ => ⟨h0, h1, h2, h3, h4⟩⟩
  · rw [ite_eq_right hlen, oracle_run_pure]
    refine ⟨false, 0, rfl, ?_⟩
    unfold verifyQuery
    dsimp only
    exact ⟨fun h => Bool.noConfusion h, fun ⟨h0, h1, h2, h3, _⟩ => absurd ⟨h0, h1, h2, h3⟩ hlen⟩

lemma verifyQueryM_logRun_support (permutation : Perm)
    (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 : Digest) (q : Fin 32) (qp : BaseFoldQueryProof)
    (log0 : QueryLog) (res : Bool × QueryLog)
    (hres : res ∈ support (logRun permutation (verifyQueryM rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 q qp) log0)) :
    LogExt log0 res.2 ∧
    (res.1 = true → ∀ log2, LogExt res.2 log2 →
      verifyQuery (cOfLog log2) rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 q qp ∧
      let c := cOfLog log2
      let q0 := q.val; let q1 := q.val % 16; let q2 := q.val % 8; let q3 := q.val % 4
      let v1 := gfToDigest (bfFoldPair 0 q0 (digestToGF qp.L0) (digestToGF qp.R0) (digestToGF r1))
      let (L1, R1) := placePair v1 qp.coset1 (decide (16 ≤ q0))
      let v2 := gfToDigest (bfFoldPair 1 q1 (digestToGF L1) (digestToGF R1) (digestToGF r2))
      let (L2, R2) := placePair v2 qp.coset2 (decide (8 ≤ q1))
      let v3 := gfToDigest (bfFoldPair 2 q2 (digestToGF L2) (digestToGF R2) (digestToGF r3))
      let (L3, R3) := placePair v3 qp.coset3 (decide (4 ≤ q2))
      logCache log2 (qp.R0 ++ qp.L0) ≠ none ∧
      climbPathInLog log2 (combine c qp.L0 qp.R0) q0 qp.sib0 ∧
      logCache log2 (R1 ++ L1) ≠ none ∧
      climbPathInLog log2 (combine c L1 R1) q1 qp.sib1 ∧
      logCache log2 (R2 ++ L2) ≠ none ∧
      climbPathInLog log2 (combine c L2 R2) q2 qp.sib2 ∧
      logCache log2 (R3 ++ L3) ≠ none ∧
      climbPathInLog log2 (combine c L3 R3) q3 qp.sib3) := by
  unfold verifyQueryM at hres
  split at hres
  · rename_i hlen
    simp only [logRun_bind, logRun_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨h0, l1⟩, hh0, ⟨c0, l2⟩, hc0, ⟨h1, l3⟩, hh1, ⟨c1, l4⟩, hc1,
      ⟨h2, l5⟩, hh2, ⟨c2, l6⟩, hc2, ⟨h3, l7⟩, hh3, ⟨c3, l8⟩, hc3, hresEq⟩
    subst hresEq
    have ⟨e01, ca0⟩ := combineM_logRun_support permutation _ _ log0 (h0, l1) hh0
    have ⟨e12, cl0⟩ := climbPathM_logRun_support permutation _ _ _ l1 (c0, l2) hc0
    have ⟨e23, ca1⟩ := combineM_logRun_support permutation _ _ l2 (h1, l3) hh1
    have ⟨e34, cl1⟩ := climbPathM_logRun_support permutation _ _ _ l3 (c1, l4) hc1
    have ⟨e45, ca2⟩ := combineM_logRun_support permutation _ _ l4 (h2, l5) hh2
    have ⟨e56, cl2⟩ := climbPathM_logRun_support permutation _ _ _ l5 (c2, l6) hc2
    have ⟨e67, ca3⟩ := combineM_logRun_support permutation _ _ l6 (h3, l7) hh3
    have ⟨e78, cl3⟩ := climbPathM_logRun_support permutation _ _ _ l7 (c3, l8) hc3
    refine ⟨e01.trans (e12.trans (e23.trans (e34.trans (e45.trans (e56.trans (e67.trans e78)))))), ?_⟩
    intro htrue logF e8F
    have hdec := of_decide_eq_true htrue
    have e1F := e12.trans (e23.trans (e34.trans (e45.trans (e56.trans (e67.trans (e78.trans e8F))))))
    have e2F := e23.trans (e34.trans (e45.trans (e56.trans (e67.trans (e78.trans e8F)))))
    have e3F := e34.trans (e45.trans (e56.trans (e67.trans (e78.trans e8F))))
    have e4F := e45.trans (e56.trans (e67.trans (e78.trans e8F)))
    have e5F := e56.trans (e67.trans (e78.trans e8F))
    have e6F := e67.trans (e78.trans e8F)
    have e7F := e78.trans e8F
    have hh0_eq : h0 = combine (cOfLog logF) qp.L0 qp.R0 := (e1F.cOfLog_eq ca0).symm
    have ⟨hc0_eq, hcl0⟩ := cl0 logF e2F
    have hh1_eq : h1 = combine (cOfLog logF) _ _ := (e3F.cOfLog_eq ca1).symm
    have ⟨hc1_eq, hcl1⟩ := cl1 logF e4F
    have hh2_eq : h2 = combine (cOfLog logF) _ _ := (e5F.cOfLog_eq ca2).symm
    have ⟨hc2_eq, hcl2⟩ := cl2 logF e6F
    have hh3_eq : h3 = combine (cOfLog logF) _ _ := (e7F.cOfLog_eq ca3).symm
    have ⟨hc3_eq, hcl3⟩ := cl3 logF e8F
    rw [hh0_eq] at hc0_eq hcl0
    rw [hh1_eq] at hc1_eq hcl1
    rw [hh2_eq] at hc2_eq hcl2
    rw [hh3_eq] at hc3_eq hcl3
    refine ⟨?_, e1F.ne_none ca0, hcl0, e3F.ne_none ca1, hcl1, e5F.ne_none ca2, hcl2, e7F.ne_none ca3, hcl3⟩
    unfold verifyQuery
    refine ⟨hlen.1, hlen.2.1, hlen.2.2.1, hlen.2.2.2,
      hc0_eq.symm.trans hdec.1, hc1_eq.symm.trans hdec.2.1,
      hc2_eq.symm.trans hdec.2.2.1, hc3_eq.symm.trans hdec.2.2.2.1, hdec.2.2.2.2⟩
  · rw [logRun_pure, support_pure, Set.mem_singleton_iff] at hres
    subst hres
    exact ⟨LogExt.refl _, fun h => Bool.noConfusion h⟩

/-- Replay all BaseFold queries in `xs`. -/
noncomputable def verifyQueriesM (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 : Digest)
    (seeds : Fin vcrNumSeeds → Digest) (queries : Fin vcrNumQueries → BaseFoldQueryProof) :
    List (Fin vcrNumQueries) → OracleComp World Bool
  | [] => pure true
  | t :: rest => do
    let ok1 ← verifyQueryM rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 (extractQueryIndex seeds t) (queries t)
    let ok2 ← verifyQueriesM rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 seeds queries rest
    return (ok1 && ok2)

lemma verifyQueriesM_bound (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 : Digest)
    (seeds : Fin vcrNumSeeds → Digest) (queries : Fin vcrNumQueries → BaseFoldQueryProof)
    (xs : List (Fin vcrNumQueries)) :
    PublicQueryBound (verifyQueriesM rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 seeds queries xs)
      (18 * xs.length) := by
  induction xs with
  | nil => trivial
  | cons t rest ih =>
    simp only [verifyQueriesM, List.length_cons]
    rw [show 18 * (rest.length + 1) = 18 + (18 * rest.length + 0) by omega]
    exact public_query_bound_bind (verifyQueryM_bound _ _ _ _ _ _ _ _ _ _ _) fun _ =>
      public_query_bound_bind ih fun _ => trivial

lemma verifyQueriesM_oracle_run (oracle : Oracle)
    (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 : Digest)
    (seeds : Fin vcrNumSeeds → Digest) (queries : Fin vcrNumQueries → BaseFoldQueryProof)
    (xs : List (Fin vcrNumQueries)) :
    ∃ b n, oracle.run (verifyQueriesM rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 seeds queries xs) =
      pure (b, n) ∧
      (b = true ↔ ∀ t ∈ xs,
        verifyQuery oracle.compression rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
          (extractQueryIndex seeds t) (queries t)) := by
  induction xs with
  | nil =>
    refine ⟨true, 0, oracle_run_pure _ _, by simp⟩
  | cons t rest ih =>
    rcases verifyQueryM_oracle_run oracle rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
      (extractQueryIndex seeds t) (queries t) with ⟨b1, n1, h1, hiff1⟩
    rcases ih with ⟨b2, n2, h2, hiff2⟩
    unfold verifyQueriesM
    rw [oracle_run_bind, h1, pure_bind]; dsimp only
    rw [oracle_run_bind, h2, pure_bind]; dsimp only
    rw [oracle_run_pure, pure_bind]; dsimp only
    rw [pure_bind]; dsimp only
    refine ⟨b1 && b2, _, rfl, ?_⟩
    rw [Bool.and_eq_true_iff, hiff1, hiff2]
    simp

lemma verifyQueriesM_logRun_support (permutation : Perm)
    (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 : Digest)
    (seeds : Fin vcrNumSeeds → Digest) (queries : Fin vcrNumQueries → BaseFoldQueryProof)
    (xs : List (Fin vcrNumQueries)) (log0 : QueryLog) (res : Bool × QueryLog)
    (hres : res ∈ support (logRun permutation
      (verifyQueriesM rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 seeds queries xs) log0)) :
    LogExt log0 res.2 ∧
    (res.1 = true → ∀ log2, LogExt res.2 log2 →
      ∀ t ∈ xs,
        verifyQuery (cOfLog log2) rt rt1 rt2 rt3 zeta' r1 r2 r3 r4
          (extractQueryIndex seeds t) (queries t) ∧
        let c := cOfLog log2
        let q := extractQueryIndex seeds t
        let q0 := q.val; let q1 := q.val % 16; let q2 := q.val % 8; let q3 := q.val % 4
        let qp := queries t
        let v1 := gfToDigest (bfFoldPair 0 q0 (digestToGF qp.L0) (digestToGF qp.R0) (digestToGF r1))
        let (L1, R1) := placePair v1 qp.coset1 (decide (16 ≤ q0))
        let v2 := gfToDigest (bfFoldPair 1 q1 (digestToGF L1) (digestToGF R1) (digestToGF r2))
        let (L2, R2) := placePair v2 qp.coset2 (decide (8 ≤ q1))
        let v3 := gfToDigest (bfFoldPair 2 q2 (digestToGF L2) (digestToGF R2) (digestToGF r3))
        let (L3, R3) := placePair v3 qp.coset3 (decide (4 ≤ q2))
        logCache log2 (qp.R0 ++ qp.L0) ≠ none ∧
        climbPathInLog log2 (combine c qp.L0 qp.R0) q0 qp.sib0 ∧
        logCache log2 (R1 ++ L1) ≠ none ∧
        climbPathInLog log2 (combine c L1 R1) q1 qp.sib1 ∧
        logCache log2 (R2 ++ L2) ≠ none ∧
        climbPathInLog log2 (combine c L2 R2) q2 qp.sib2 ∧
        logCache log2 (R3 ++ L3) ≠ none ∧
        climbPathInLog log2 (combine c L3 R3) q3 qp.sib3) := by
  induction xs generalizing log0 res with
  | nil =>
    rw [verifyQueriesM, logRun_pure, support_pure, Set.mem_singleton_iff] at hres
    subst hres
    exact ⟨LogExt.refl _, fun _ _ _ _ ht => by simp at ht⟩
  | cons t rest ih =>
    simp only [verifyQueriesM, logRun_bind, logRun_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨ok1, l1⟩, h1, ⟨ok2, l2⟩, h2, hEq⟩
    subst hEq
    have ⟨e01, hq1⟩ := verifyQueryM_logRun_support permutation _ _ _ _ _ _ _ _ _ _ _ log0 (ok1, l1) h1
    have ⟨e12, hq2⟩ := ih l1 (ok2, l2) h2
    refine ⟨e01.trans e12, fun htrue logF e2F u hu => ?_⟩
    rcases Bool.and_eq_true_iff.mp htrue with ⟨hok1, hok2⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hq1 hok1 logF (e12.trans e2F)
    · exact hq2 hok2 logF e2F u hu'

/-- Replay the complete Mode 1 upper verifier (`≤ 6336` compression queries). -/
noncomputable def verifyUpperMode1M (rt : Digest) (positions : Positions)
    (pf : VCRUpperProof) : OracleComp World Bool :=
  let caps := touchedCaps positions
  if pf.capRoots.length = caps.length then do
    let mask := touchedMask positions
    let stInit ← combineM (fsInitTag mask) rt
    let gamma ← foldlCombineM stInit pf.capRoots
    let mid0 ← combineM gamma pf.c00
    let r1 ← combineM mid0 pf.c02
    let st1 ← combineM r1 pf.rt1
    let mid1 ← combineM st1 pf.c10
    let r2 ← combineM mid1 pf.c12
    let st2 ← combineM r2 pf.rt2
    let mid2 ← combineM st2 pf.c20
    let r3 ← combineM mid2 pf.c22
    let st3 ← combineM r3 pf.rt3
    let mid3 ← combineM st3 pf.c30
    let r4 ← combineM mid3 pf.c32
    let trFinal ← combineM r4 pf.zeta'
    let s0 ← combineM trFinal (querySeedTag 0)
    let s1 ← combineM trFinal (querySeedTag 1)
    let s2 ← combineM trFinal (querySeedTag 2)
    let s3 ← combineM trFinal (querySeedTag 3)
    let s4 ← combineM trFinal (querySeedTag 4)
    let s5 ← combineM trFinal (querySeedTag 5)
    let s6 ← combineM trFinal (querySeedTag 6)
    let seeds : Fin vcrNumSeeds → Digest := fun m =>
      match m.val with
      | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | _ => s6
    let claims : List (Fin 16 × GF256) := caps.zip (pf.capRoots.map digestToGF)
    let gammaGF := digestToGF gamma
    let r1GF := digestToGF r1
    let r2GF := digestToGF r2
    let r3GF := digestToGF r3
    let r4GF := digestToGF r4
    let W0 := rdxWeight claims gammaGF
    let claim0 := rdxTarget claims gammaGF
    let claim1 := scEval claim0 (digestToGF pf.c00) (digestToGF pf.c02) r1GF
    let claim2 := scEval claim1 (digestToGF pf.c10) (digestToGF pf.c12) r2GF
    let claim3 := scEval claim2 (digestToGF pf.c20) (digestToGF pf.c22) r3GF
    let claim4 := scEval claim3 (digestToGF pf.c30) (digestToGF pf.c32) r4GF
    let scOk := decide (digestToGF pf.zeta' * bfFold4Msg W0 r1GF r2GF r3GF r4GF = claim4)
    let qOk ← verifyQueriesM rt pf.rt1 pf.rt2 pf.rt3 pf.zeta' r1 r2 r3 r4 seeds pf.queries
      (List.finRange vcrNumQueries)
    return (scOk && qOk)
  else pure false

lemma verifyUpperMode1M_bound (rt : Digest) (positions : Positions) (pf : VCRUpperProof) :
    PublicQueryBound (verifyUpperMode1M rt positions pf) 6336 := by
  unfold verifyUpperMode1M
  dsimp only
  split
  · rename_i hlen
    have htLe : pf.capRoots.length ≤ 16 := by
      rw [hlen, ← capsOfMask_touchedMask positions]; exact capsOfMask_length_le _
    apply PublicQueryBound.mono (budget := 1 + (pf.capRoots.length + (1 + (1 + (1 + (1 + (1 + (1 +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
        (18 * (List.finRange vcrNumQueries).length + 0))))))))))))))))))))))
    · refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (foldlCombineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (combineM_bound _ _) fun _ => ?_
      refine public_query_bound_bind (verifyQueriesM_bound _ _ _ _ _ _ _ _ _ _ _ _) fun _ => trivial
    · rw [List.length_finRange]; unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega
  · trivial

private lemma seeds_match_fn (c : Compression) (trFinal : Digest) :
    (fun m : Fin vcrNumSeeds =>
      match m.val with
      | 0 => combine c trFinal (querySeedTag 0)
      | 1 => combine c trFinal (querySeedTag 1)
      | 2 => combine c trFinal (querySeedTag 2)
      | 3 => combine c trFinal (querySeedTag 3)
      | 4 => combine c trFinal (querySeedTag 4)
      | 5 => combine c trFinal (querySeedTag 5)
      | _ => combine c trFinal (querySeedTag 6)) =
    (fun m : Fin vcrNumSeeds => combine c trFinal (querySeedTag m.val)) := by
  funext m
  have hm : m.val < 7 := m.isLt
  interval_cases h : m.val <;> rfl

lemma verifyUpperMode1M_oracle_run (oracle : Oracle) (rt : Digest)
    (positions : Positions) (pf : VCRUpperProof) :
    ∃ b n, oracle.run (verifyUpperMode1M rt positions pf) = pure (b, n) ∧
      (b = true ↔ verifyUpperMode1 oracle.compression rt positions pf) := by
  unfold verifyUpperMode1M
  dsimp only
  by_cases hlen : pf.capRoots.length = (touchedCaps positions).length
  · rw [ite_eq_left hlen]
    rw [oracle_run_bind, combineM_oracle_run, pure_bind]; dsimp only
    rw [oracle_run_bind, foldlCombineM_oracle_run, pure_bind]; dsimp only
    repeat (rw [oracle_run_bind, combineM_oracle_run, pure_bind]; dsimp only)
    rw [seeds_match_fn]
    let tr := computeTranscript oracle.compression rt (touchedMask positions) pf
    have htr_r1 : combine oracle.compression (combine oracle.compression
        (pf.capRoots.foldl (combine oracle.compression) (combine oracle.compression (fsInitTag (touchedMask positions)) rt))
        pf.c00) pf.c02 = tr.r1 := rfl
    have htr_r2 : combine oracle.compression (combine oracle.compression (combine oracle.compression tr.r1 pf.rt1) pf.c10) pf.c12 = tr.r2 := rfl
    have htr_r3 : combine oracle.compression (combine oracle.compression (combine oracle.compression tr.r2 pf.rt2) pf.c20) pf.c22 = tr.r3 := rfl
    have htr_r4 : combine oracle.compression (combine oracle.compression (combine oracle.compression tr.r3 pf.rt3) pf.c30) pf.c32 = tr.r4 := rfl
    have htr_seeds : (fun m : Fin vcrNumSeeds => combine oracle.compression (combine oracle.compression tr.r4 pf.zeta') (querySeedTag m.val)) = tr.seeds := rfl
    rw [htr_r1, htr_r2, htr_r3, htr_r4, htr_seeds]
    rcases verifyQueriesM_oracle_run oracle rt pf.rt1 pf.rt2 pf.rt3 pf.zeta'
      tr.r1 tr.r2 tr.r3 tr.r4 tr.seeds pf.queries (List.finRange vcrNumQueries) with ⟨bq, nq, hq, hiffq⟩
    rw [oracle_run_bind, hq, pure_bind]; dsimp only
    rw [oracle_run_pure, pure_bind]; dsimp only
    simp only [pure_bind]
    refine ⟨_, _, rfl, ?_⟩
    rw [Bool.and_eq_true_iff, decide_eq_true_iff, hiffq]
    unfold verifyUpperMode1
    simp only [hlen, true_and, List.mem_finRange, true_implies]
    rfl
  · rw [ite_eq_right hlen, oracle_run_pure]
    refine ⟨false, 0, rfl, ?_⟩
    unfold verifyUpperMode1
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => hlen h.1

lemma verifyUpperMode1M_logRun_support (permutation : Perm) (rt : Digest)
    (positions : Positions) (pf : VCRUpperProof) (log0 : QueryLog) (res : Bool × QueryLog)
    (hres : res ∈ support (logRun permutation (verifyUpperMode1M rt positions pf) log0)) :
    LogExt log0 res.2 ∧
    (res.1 = true → ∀ log2, LogExt res.2 log2 →
      verifyUpperMode1 (cOfLog log2) rt positions pf ∧
      verifyUpperMode1InLog log2 rt positions pf) := by
  unfold verifyUpperMode1M at hres
  dsimp only at hres
  split at hres
  · rename_i hlen
    simp only [logRun_bind, logRun_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨stInit, l1⟩, hInit, ⟨gamma, l2⟩, hGam,
      ⟨mid0, l3⟩, hm0, ⟨r1, l4⟩, hr1, ⟨st1, l5⟩, hs1,
      ⟨mid1, l6⟩, hm1, ⟨r2, l7⟩, hr2, ⟨st2, l8⟩, hs2,
      ⟨mid2, l9⟩, hm2, ⟨r3, l10⟩, hr3, ⟨st3, l11⟩, hs3,
      ⟨mid3, l12⟩, hm3, ⟨r4, l13⟩, hr4, ⟨trFinal, l14⟩, htrF,
      ⟨sd0, l15⟩, hsd0, ⟨sd1, l16⟩, hsd1, ⟨sd2, l17⟩, hsd2, ⟨sd3, l18⟩, hsd3,
      ⟨sd4, l19⟩, hsd4, ⟨sd5, l20⟩, hsd5, ⟨sd6, l21⟩, hsd6,
      ⟨qOk, l22⟩, hqOk, hresEq⟩
    subst hresEq
    have ⟨e01, cInit⟩ := combineM_logRun_support permutation _ _ log0 (stInit, l1) hInit
    have ⟨e12, fGam⟩ := foldlCombineM_logRun_support permutation _ _ l1 (gamma, l2) hGam
    have ⟨e23, cm0⟩ := combineM_logRun_support permutation _ _ l2 (mid0, l3) hm0
    have ⟨e34, cr1⟩ := combineM_logRun_support permutation _ _ l3 (r1, l4) hr1
    have ⟨e45, cs1⟩ := combineM_logRun_support permutation _ _ l4 (st1, l5) hs1
    have ⟨e56, cm1⟩ := combineM_logRun_support permutation _ _ l5 (mid1, l6) hm1
    have ⟨e67, cr2⟩ := combineM_logRun_support permutation _ _ l6 (r2, l7) hr2
    have ⟨e78, cs2⟩ := combineM_logRun_support permutation _ _ l7 (st2, l8) hs2
    have ⟨e89, cm2⟩ := combineM_logRun_support permutation _ _ l8 (mid2, l9) hm2
    have ⟨e910, cr3⟩ := combineM_logRun_support permutation _ _ l9 (r3, l10) hr3
    have ⟨e1011, cs3⟩ := combineM_logRun_support permutation _ _ l10 (st3, l11) hs3
    have ⟨e1112, cm3⟩ := combineM_logRun_support permutation _ _ l11 (mid3, l12) hm3
    have ⟨e1213, cr4⟩ := combineM_logRun_support permutation _ _ l12 (r4, l13) hr4
    have ⟨e1314, ctrF⟩ := combineM_logRun_support permutation _ _ l13 (trFinal, l14) htrF
    have ⟨e1415, csd0⟩ := combineM_logRun_support permutation _ _ l14 (sd0, l15) hsd0
    have ⟨e1516, csd1⟩ := combineM_logRun_support permutation _ _ l15 (sd1, l16) hsd1
    have ⟨e1617, csd2⟩ := combineM_logRun_support permutation _ _ l16 (sd2, l17) hsd2
    have ⟨e1718, csd3⟩ := combineM_logRun_support permutation _ _ l17 (sd3, l18) hsd3
    have ⟨e1819, csd4⟩ := combineM_logRun_support permutation _ _ l18 (sd4, l19) hsd4
    have ⟨e1920, csd5⟩ := combineM_logRun_support permutation _ _ l19 (sd5, l20) hsd5
    have ⟨e2021, csd6⟩ := combineM_logRun_support permutation _ _ l20 (sd6, l21) hsd6
    have ⟨e2122, hqRes⟩ := verifyQueriesM_logRun_support permutation _ _ _ _ _ _ _ _ _ _ _ _ l21 (qOk, l22) hqOk
    have e14_22 := e1415.trans (e1516.trans (e1617.trans (e1718.trans (e1819.trans (e1920.trans (e2021.trans e2122))))))
    have e8_14 := e89.trans (e910.trans (e1011.trans (e1112.trans (e1213.trans e1314))))
    have e0_8 := e01.trans (e12.trans (e23.trans (e34.trans (e45.trans (e56.trans (e67.trans e78))))))
    refine ⟨e0_8.trans (e8_14.trans e14_22), fun htrue logF e22F => ?_⟩
    rcases Bool.and_eq_true_iff.mp htrue with ⟨hscOk, hqOkTrue⟩
    have e21F := e2122.trans e22F
    have e20F := e2021.trans e21F
    have e19F := e1920.trans e20F
    have e18F := e1819.trans e19F
    have e17F := e1718.trans e18F
    have e16F := e1617.trans e17F
    have e15F := e1516.trans e16F
    have e14F := e1415.trans e15F
    have e13F := e1314.trans e14F
    have e12F := e1213.trans e13F
    have e11F := e1112.trans e12F
    have e10F := e1011.trans e11F
    have e9F := e910.trans e10F
    have e8F := e89.trans e9F
    have e7F := e78.trans e8F
    have e6F := e67.trans e7F
    have e5F := e56.trans e6F
    have e4F := e45.trans e5F
    have e3F := e34.trans e4F
    have e2F := e23.trans e3F
    have e1F := e12.trans e2F
    set c := cOfLog logF
    set tr := computeTranscript c rt (touchedMask positions) pf
    have hInitEq : stInit = combine c (fsInitTag (touchedMask positions)) rt := (e1F.cOfLog_eq cInit).symm
    have ⟨hGamEq, hFoldGam⟩ := fGam logF e2F
    dsimp only at hGamEq
    have hGamTr : gamma = tr.gamma := by rw [hGamEq, hInitEq]; rfl
    have hm0Eq : mid0 = combine c tr.gamma pf.c00 := by rw [← hGamTr]; exact (e3F.cOfLog_eq cm0).symm
    have hr1Tr : r1 = tr.r1 := by change r1 = combine c (combine c tr.gamma pf.c00) pf.c02; rw [← hm0Eq]; exact (e4F.cOfLog_eq cr1).symm
    have hs1Tr : st1 = tr.st1 := by change st1 = combine c tr.r1 pf.rt1; rw [← hr1Tr]; exact (e5F.cOfLog_eq cs1).symm
    have hm1Eq : mid1 = combine c tr.st1 pf.c10 := by rw [← hs1Tr]; exact (e6F.cOfLog_eq cm1).symm
    have hr2Tr : r2 = tr.r2 := by change r2 = combine c (combine c tr.st1 pf.c10) pf.c12; rw [← hm1Eq]; exact (e7F.cOfLog_eq cr2).symm
    have hs2Tr : st2 = tr.st2 := by change st2 = combine c tr.r2 pf.rt2; rw [← hr2Tr]; exact (e8F.cOfLog_eq cs2).symm
    have hm2Eq : mid2 = combine c tr.st2 pf.c20 := by rw [← hs2Tr]; exact (e9F.cOfLog_eq cm2).symm
    have hr3Tr : r3 = tr.r3 := by change r3 = combine c (combine c tr.st2 pf.c20) pf.c22; rw [← hm2Eq]; exact (e10F.cOfLog_eq cr3).symm
    have hs3Tr : st3 = tr.st3 := by change st3 = combine c tr.r3 pf.rt3; rw [← hr3Tr]; exact (e11F.cOfLog_eq cs3).symm
    have hm3Eq : mid3 = combine c tr.st3 pf.c30 := by rw [← hs3Tr]; exact (e12F.cOfLog_eq cm3).symm
    have hr4Tr : r4 = tr.r4 := by change r4 = combine c (combine c tr.st3 pf.c30) pf.c32; rw [← hm3Eq]; exact (e13F.cOfLog_eq cr4).symm
    have htrFTr : trFinal = tr.trFinal := by change trFinal = combine c tr.r4 pf.zeta'; rw [← hr4Tr]; exact (e14F.cOfLog_eq ctrF).symm
    have hsd0Eq : sd0 = combine c tr.trFinal (querySeedTag 0) := by rw [← htrFTr]; exact (e15F.cOfLog_eq csd0).symm
    have hsd1Eq : sd1 = combine c tr.trFinal (querySeedTag 1) := by rw [← htrFTr]; exact (e16F.cOfLog_eq csd1).symm
    have hsd2Eq : sd2 = combine c tr.trFinal (querySeedTag 2) := by rw [← htrFTr]; exact (e17F.cOfLog_eq csd2).symm
    have hsd3Eq : sd3 = combine c tr.trFinal (querySeedTag 3) := by rw [← htrFTr]; exact (e18F.cOfLog_eq csd3).symm
    have hsd4Eq : sd4 = combine c tr.trFinal (querySeedTag 4) := by rw [← htrFTr]; exact (e19F.cOfLog_eq csd4).symm
    have hsd5Eq : sd5 = combine c tr.trFinal (querySeedTag 5) := by rw [← htrFTr]; exact (e20F.cOfLog_eq csd5).symm
    have hsd6Eq : sd6 = combine c tr.trFinal (querySeedTag 6) := by rw [← htrFTr]; exact (e21F.cOfLog_eq csd6).symm
    have hseedsTr : (fun m : Fin vcrNumSeeds =>
        match m.val with
        | 0 => sd0 | 1 => sd1 | 2 => sd2 | 3 => sd3 | 4 => sd4 | 5 => sd5 | _ => sd6) = tr.seeds := by
      rw [hsd0Eq, hsd1Eq, hsd2Eq, hsd3Eq, hsd4Eq, hsd5Eq, hsd6Eq]
      exact seeds_match_fn c tr.trFinal
    have hqAll := hqRes hqOkTrue logF e22F
    rw [hr1Tr, hr2Tr, hr3Tr, hr4Tr, hseedsTr] at hqAll
    have hscProp := of_decide_eq_true hscOk
    rw [hGamTr, hr1Tr, hr2Tr, hr3Tr, hr4Tr] at hscProp
    refine ⟨⟨hlen, hscProp, fun t => (hqAll t (List.mem_finRange t)).1⟩, ?_⟩
    unfold verifyUpperMode1InLog
    dsimp only
    refine ⟨e1F.ne_none cInit, hInitEq ▸ hFoldGam,
      hGamTr ▸ e3F.ne_none cm0, hm0Eq ▸ e4F.ne_none cr1,
      hr1Tr ▸ e5F.ne_none cs1, hs1Tr ▸ e6F.ne_none cm1,
      hm1Eq ▸ e7F.ne_none cr2, hr2Tr ▸ e8F.ne_none cs2,
      hs2Tr ▸ e9F.ne_none cm2, hm2Eq ▸ e10F.ne_none cr3,
      hr3Tr ▸ e11F.ne_none cs3, hs3Tr ▸ e12F.ne_none cm3,
      hm3Eq ▸ e13F.ne_none cr4, hr4Tr ▸ e14F.ne_none ctrF,
      fun m => ?_, fun t => (hqAll t (List.mem_finRange t)).2⟩
    have hm : m.val < 7 := m.isLt
    interval_cases m.val
    · exact htrFTr ▸ e15F.ne_none csd0
    · exact htrFTr ▸ e16F.ne_none csd1
    · exact htrFTr ▸ e17F.ne_none csd2
    · exact htrFTr ▸ e18F.ne_none csd3
    · exact htrFTr ▸ e19F.ne_none csd4
    · exact htrFTr ▸ e20F.ne_none csd5
    · exact htrFTr ▸ e21F.ne_none csd6
  · rw [logRun_pure, support_pure, Set.mem_singleton_iff] at hres
    subst hres
    exact ⟨LogExt.refl _, fun h => Bool.noConfusion h⟩

/-! ## 3. Single-Opening & Full-Claim Replays (`≤ 12728` Queries) -/

attribute [irreducible] verifyUpperMode1M

/-- Find the canonical position of `i ∈ positions` inside `positions.sort (· ≤ ·)`. -/
private lemma exists_sort_index {positions : Positions} {i : Index} (hi : i ∈ positions) :
    ∃ k, ∃ (hk : k < positions.card),
      (positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk) = i := by
  have hmem : i ∈ positions.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hi
  rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
  exact ⟨k, by rw [Finset.length_sort] at hk; exact hk, hget⟩

/-- Canonical index of `i ∈ positions` inside `positions.sort (· ≤ ·)`. -/
private noncomputable def sortIndex (positions : Positions) (i : Index) (hi : i ∈ positions) : Nat :=
  Classical.choose (exists_sort_index hi)

private lemma sortIndex_lt (positions : Positions) (i : Index) (hi : i ∈ positions) :
    sortIndex positions i hi < positions.card :=
  (Classical.choose_spec (exists_sort_index hi)).1

private lemma sortIndex_getElem (positions : Positions) (i : Index) (hi : i ∈ positions) :
    (positions.sort (· ≤ ·))[sortIndex positions i hi]'(by rw [Finset.length_sort]; exact sortIndex_lt positions i hi) = i :=
  (Classical.choose_spec (exists_sort_index hi)).2

/-- Replay one opening `(rt, positions, values, proof)` focused on a specific opened index `i ∈ positions`:
verifies the upper proof (Mode 0 or Mode 1) and the single bottom path + 8-block salted leaf hash at `i`.
Makes at most `6336 + 28 = 6364` compression queries. -/
noncomputable def replayOpeningM (rt : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) (i : Index) (hi : i ∈ positions) :
    OracleComp World Bool :=
  let k := sortIndex positions i hi
  let capIdx : Fin 16 := ⟨i.val / 2 ^ 20, by have := i.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩
  if positions.card < canopyModeThreshold then do
    let y : Fin (bfMsgLen 0) → GF256 := fun c => digestToGF (proofUpperMode0 proof ⟨c.val, Nat.lt_of_lt_of_eq c.isLt (by decide : bfMsgLen 0 = 16)⟩)
    let root ← cosetNode0M (bfEncode 0 y) 5 1
    let brec := proofBottomRecord proof (mode0HeaderBytes + 672 * k)
    let leaf ← leafDigestM brec.1 (values ⟨i, hi⟩)
    let capGot ← climbPathM leaf i.val brec.2
    return ((root == rt) && (capGot == proofUpperMode0 proof capIdx))
  else do
    let t := (touchedCaps positions).length
    let upOk ← verifyUpperMode1M rt positions (proofUpperMode1 t proof)
    let brec := proofBottomRecord proof (mode1HeaderBytes t + 672 * k)
    let leaf ← leafDigestM brec.1 (values ⟨i, hi⟩)
    let capGot ← climbPathM leaf i.val brec.2
    return (upOk && (capGot == mode1CapMap positions proof capIdx))

lemma replayOpeningM_bound (rt : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) (i : Index) (hi : i ∈ positions) :
    PublicQueryBound (replayOpeningM rt positions values proof i hi) 6364 := by
  unfold replayOpeningM
  dsimp only
  split
  · apply PublicQueryBound.mono (budget := (2 ^ (5 + 1) - 1) + (8 + (20 + 0)))
    · refine public_query_bound_bind (cosetNode0M_bound _ 5 1) fun _ => ?_
      refine public_query_bound_bind (leafDigestM_bound _ _) fun _ => ?_
      have hlen20 : (proofBottomRecord proof (mode0HeaderBytes + 672 * sortIndex positions i hi)).2.length = 20 := by
        simp [proofBottomRecord, vcrBottomDepth]
      refine public_query_bound_bind (hlen20 ▸ climbPathM_bound _ _ _) fun _ => trivial
    · decide
  · apply PublicQueryBound.mono (budget := 6336 + (8 + (20 + 0)))
    · refine public_query_bound_bind (verifyUpperMode1M_bound _ _ _) fun _ => ?_
      refine public_query_bound_bind (leafDigestM_bound _ _) fun _ => ?_
      have hlen20 : (proofBottomRecord proof (mode1HeaderBytes (touchedCaps positions).length + 672 * sortIndex positions i hi)).2.length = 20 := by
        simp [proofBottomRecord, vcrBottomDepth]
      refine public_query_bound_bind (hlen20 ▸ climbPathM_bound _ _ _) fun _ => trivial
    · decide

private lemma climbPath_eq_of_index_eq {c : Compression} {positions : Positions}
    {values : Values positions} {caps : Fin 16 → Digest} {salt : Digest} {sibs : List Digest}
    {a b : Index} (ha : a ∈ positions) (hb : b ∈ positions) (hab : a = b)
    (h : climbPath c (CheckExec.leafDigest c salt (values ⟨a, ha⟩)) a.val sibs =
      caps ⟨a.val / 2 ^ 20, by have := a.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩) :
    climbPath c (CheckExec.leafDigest c salt (values ⟨b, hb⟩)) b.val sibs =
      caps ⟨b.val / 2 ^ 20, by have := b.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩ := by
  subst hab; exact h

private lemma checkBottomOk_at_sortIndex (c : Compression) (rt : Commitment)
    (positions : Positions) (values : Values positions) (proof : Proof)
    (caps : Fin 16 → Digest) (hdr : Nat) (i : Index) (hi : i ∈ positions)
    (hbot : checkBottomOk c ⟨rt, positions, values, proof⟩ caps hdr) :
    let brec := proofBottomRecord proof (hdr + 672 * sortIndex positions i hi)
    climbPath c (CheckExec.leafDigest c brec.1 (values ⟨i, hi⟩)) i.val brec.2 =
      caps ⟨i.val / 2 ^ 20, by have := i.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩ := by
  have hk := sortIndex_lt positions i hi
  have hget := sortIndex_getElem positions i hi
  have h := hbot (sortIndex positions i hi) hk
  exact climbPath_eq_of_index_eq
    ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)) hi hget h

lemma replayOpeningM_oracle_run_true (oracle : Oracle) (rt : Commitment)
    (positions : Positions) (values : Values positions) (proof : Proof)
    (i : Index) (hi : i ∈ positions)
    (hspec : checkSpec oracle.compression ⟨rt, positions, values, proof⟩) :
    ∃ n, oracle.run (replayOpeningM rt positions values proof i hi) = pure (true, n) := by
  have hpos : 0 < positions.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hq0 : positions.card ≠ 0 := by omega
  unfold checkSpec at hspec
  simp only [hq0, ↓reduceIte] at hspec
  unfold replayOpeningM
  dsimp only
  by_cases hM0 : positions.card < canopyModeThreshold
  · simp only [hM0, ↓reduceIte] at hspec ⊢
    rcases hspec with ⟨_, hrt, hbot⟩
    have hbotk' := checkBottomOk_at_sortIndex oracle.compression rt positions values proof
      (proofUpperMode0 proof) mode0HeaderBytes i hi hbot
    rw [oracle_run_bind]
    erw [cosetNode0M_oracle_run oracle
      (bfEncode 0 fun c => digestToGF (proofUpperMode0 proof ⟨c.val, Nat.lt_of_lt_of_eq c.isLt (by decide : bfMsgLen 0 = 16)⟩))
      5 1 (by omega) (by decide) (by decide)]
    rw [pure_bind]
    dsimp only
    rw [oracle_run_bind, leafDigestM_oracle_run, pure_bind]
    dsimp only
    rw [oracle_run_bind, climbPathM_oracle_run, pure_bind]
    dsimp only
    rw [oracle_run_pure, pure_bind]
    dsimp only
    simp only [pure_bind]
    exact ⟨_, congrArg pure (Prod.ext
      (by rw [Bool.and_eq_true_iff]; exact ⟨beq_iff_eq.mpr hrt, beq_iff_eq.mpr hbotk'⟩)
      rfl)⟩
  · simp only [hM0, ↓reduceIte] at hspec ⊢
    rcases hspec with ⟨_, hup, hbot⟩
    have hbotk' := checkBottomOk_at_sortIndex oracle.compression rt positions values proof
      (mode1CapMap positions proof) (mode1HeaderBytes (touchedCaps positions).length) i hi hbot
    rcases verifyUpperMode1M_oracle_run oracle rt positions (proofUpperMode1 (touchedCaps positions).length proof) with ⟨b1, n1, hn1, hiff1⟩
    have hb1 : b1 = true := hiff1.mpr hup
    rw [hb1] at hn1
    rw [oracle_run_bind, hn1, pure_bind]
    dsimp only
    rw [oracle_run_bind, leafDigestM_oracle_run, pure_bind]
    dsimp only
    rw [oracle_run_bind, climbPathM_oracle_run, pure_bind]
    dsimp only
    rw [oracle_run_pure, pure_bind]
    dsimp only
    simp only [pure_bind]
    exact ⟨_, congrArg pure (Prod.ext (by rw [Bool.true_and, beq_iff_eq]; exact hbotk') rfl)⟩

/-- Replay both openings of a conflicting claim at a canonical conflicting index `i ∈ I₀ ∩ I₁`. -/
noncomputable def replayCanopyClaimM (claim : Scheme.Claim) : OracleComp World Bool :=
  @dite _ claim.Conflicting (Classical.propDecidable _) (fun h =>
    let i := Classical.choose h
    let h₀ : i ∈ claim.positions₀ := (Classical.choose_spec h).1
    let h₁ : i ∈ claim.positions₁ := (Classical.choose_spec h).2.1
    do
      let ok₀ ← replayOpeningM claim.root claim.positions₀ claim.values₀ claim.proof₀ i h₀
      let ok₁ ← replayOpeningM claim.root claim.positions₁ claim.values₁ claim.proof₁ i h₁
      return (ok₀ && ok₁))
    (fun _ => pure false)

lemma replayCanopyClaimM_bound (claim : Scheme.Claim) :
    PublicQueryBound (replayCanopyClaimM claim) 12728 := by
  unfold replayCanopyClaimM
  by_cases h : claim.Conflicting
  · simp only [h, ↓reduceDIte]
    rw [show (12728 : Nat) = 6364 + (6364 + 0) by decide]
    exact public_query_bound_bind (replayOpeningM_bound _ _ _ _ _ _) fun _ =>
      public_query_bound_bind (replayOpeningM_bound _ _ _ _ _ _) fun _ => trivial
  · simp only [h, ↓reduceDIte]; trivial

lemma replayCanopyClaimM_oracle_run_of_breaks (oracle : Oracle) (claim : Scheme.Claim)
    (hbr : submission.scheme.Breaks oracle claim) :
    ∃ n, oracle.run (replayCanopyClaimM claim) = pure (true, n) := by
  rcases hbr with ⟨hconf, hchk0, hchk1⟩
  have hspec0 : checkSpec oracle.compression
      ⟨claim.root, claim.positions₀, claim.values₀, claim.proof₀⟩ :=
    ((scheme_check_eval oracle ⟨claim.root, claim.positions₀, claim.values₀, claim.proof₀⟩).1).mp hchk0
  have hspec1 : checkSpec oracle.compression
      ⟨claim.root, claim.positions₁, claim.values₁, claim.proof₁⟩ :=
    ((scheme_check_eval oracle ⟨claim.root, claim.positions₁, claim.values₁, claim.proof₁⟩).1).mp hchk1
  unfold replayCanopyClaimM
  simp only [hconf, ↓reduceDIte]
  rcases replayOpeningM_oracle_run_true oracle claim.root claim.positions₀ claim.values₀ claim.proof₀
    _ _ hspec0 with ⟨n0, hn0⟩
  rcases replayOpeningM_oracle_run_true oracle claim.root claim.positions₁ claim.values₁ claim.proof₁
    _ _ hspec1 with ⟨n1, hn1⟩
  refine ⟨n0 + n1, ?_⟩
  rw [oracle_run_bind, hn0, pure_bind]
  dsimp only
  rw [oracle_run_bind, hn1, pure_bind]
  dsimp only
  rw [oracle_run_pure, pure_bind]
  simp

/-- Enforce the adversary's public-query budget and replay both openings at the conflicting index. -/
noncomputable def boundedCanopySearch (adversary : Scheme.Adversary) (budget : Nat) :
    OracleComp World Bool := do
  let result ← limitPublicQueries adversary budget
  match result with
  | none => pure false
  | some claim => replayCanopyClaimM claim

lemma boundedCanopySearch_bound (adversary : Scheme.Adversary) (budget : Nat) :
    PublicQueryBound (boundedCanopySearch adversary budget) (budget + 12728) := by
  unfold boundedCanopySearch
  apply public_query_bound_bind (limit_public_bound adversary budget)
  intro res
  cases res with
  | none => trivial
  | some claim => exact replayCanopyClaimM_bound claim

/-! ## 4. Deterministic Extraction & Collision Unwinding under `LogGood ∧ ¬ HasBadQuery` -/

private lemma mem_log_of_cache_ne_none {log : QueryLog} {inp : CompressionSpec.Domain}
    (h : logCache log inp ≠ none) : (inp, cOfLog log inp) ∈ log := by
  rcases Option.ne_none_iff_exists'.mp h with ⟨y0, hs⟩
  let y : Digest := y0
  have hs' : logCache log inp = some y := hs
  rw [cOfLog_eq_of_logCache_eq_some hs']
  exact mem_of_logCache_eq_some hs'

/-- Helper: under `LogNoCollision log`, equal `climbPath` results at the same index
with both paths in `log` imply equal starting leaf digests. -/
private lemma climbPath_eq_of_noCollision {log : QueryLog}
    (hnc : LogNoCollision log) :
    ∀ (sibs0 sibs1 : List Digest) (leaf0 leaf1 : Digest) (pos : Nat),
      sibs0.length = sibs1.length →
      climbPathInLog log leaf0 pos sibs0 →
      climbPathInLog log leaf1 pos sibs1 →
      climbPath (cOfLog log) leaf0 pos sibs0 = climbPath (cOfLog log) leaf1 pos sibs1 →
      leaf0 = leaf1
  | [], [], leaf0, leaf1, _, _, _, _, heq => heq
  | [], _ :: _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _ => by simp at hlen
  | s0 :: r0, s1 :: r1, leaf0, leaf1, pos, hlen, hin0, hin1, heq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [climbPath] at heq
    by_cases hodd : pos % 2 = 1
    · rw [climbPathInLog_cons_odd _ _ _ _ _ hodd] at hin0 hin1
      simp only [hodd, ↓reduceIte] at heq
      let x0 : CompressionSpec.Domain := leaf0 ++ s0
      let x1 : CompressionSpec.Domain := leaf1 ++ s1
      have hnext : cOfLog log x0 = cOfLog log x1 :=
        climbPath_eq_of_noCollision hnc r0 r1 _ _ (pos / 2) hlen hin0.2 hin1.2 heq
      have hmem0 : (x0, cOfLog log x0) ∈ log := mem_log_of_cache_ne_none hin0.1
      have hmem1 : (x1, cOfLog log x0) ∈ log := by
        rw [hnext]; exact mem_log_of_cache_ne_none hin1.1
      have hinp : x0 = x1 := hnc (x0, cOfLog log x0) hmem0 (x1, cOfLog log x0) hmem1 rfl
      have hhi := congrArg inputHi hinp
      dsimp only [x0, x1] at hhi
      rw [inputHi_append, inputHi_append] at hhi
      exact hhi
    · rw [climbPathInLog_cons_even _ _ _ _ _ hodd] at hin0 hin1
      simp only [hodd, ↓reduceIte] at heq
      let x0 : CompressionSpec.Domain := s0 ++ leaf0
      let x1 : CompressionSpec.Domain := s1 ++ leaf1
      have hnext : cOfLog log x0 = cOfLog log x1 :=
        climbPath_eq_of_noCollision hnc r0 r1 _ _ (pos / 2) hlen hin0.2 hin1.2 heq
      have hmem0 : (x0, cOfLog log x0) ∈ log := mem_log_of_cache_ne_none hin0.1
      have hmem1 : (x1, cOfLog log x0) ∈ log := by
        rw [hnext]; exact mem_log_of_cache_ne_none hin1.1
      have hinp : x0 = x1 := hnc (x0, cOfLog log x0) hmem0 (x1, cOfLog log x0) hmem1 rfl
      have hlo := congrArg inputLo hinp
      dsimp only [x0, x1] at hlo
      rw [inputLo_append, inputLo_append] at hlo
      exact hlo

/-- Helper: under `LogNoCollision log`, equal `foldl (combine (cOfLog log))` outputs with both
chains in `log` imply identical initial states and block lists. -/
private lemma foldl_eq_of_noCollision {log : QueryLog} (hnc : LogNoCollision log) :
    ∀ (xs0 xs1 : List Digest) (st0 st1 : Digest),
      xs0.length = xs1.length →
      foldlInLog log st0 xs0 →
      foldlInLog log st1 xs1 →
      xs0.foldl (combine (cOfLog log)) st0 = xs1.foldl (combine (cOfLog log)) st1 →
      st0 = st1 ∧ xs0 = xs1
  | [], [], st0, st1, _, _, _, heq => ⟨heq, rfl⟩
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen
  | b0 :: r0, b1 :: r1, st0, st1, hlen, hin0, hin1, heq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.foldl_cons, foldlInLog] at hin0 hin1 heq
    have ⟨hnext, htail⟩ := foldl_eq_of_noCollision hnc r0 r1 _ _ hlen hin0.2 hin1.2 heq
    let x0 : CompressionSpec.Domain := b0 ++ st0
    let x1 : CompressionSpec.Domain := b1 ++ st1
    have hnext' : cOfLog log x0 = cOfLog log x1 := hnext
    have hmem0 : (x0, cOfLog log x0) ∈ log := mem_log_of_cache_ne_none hin0.1
    have hmem1 : (x1, cOfLog log x0) ∈ log := by
      rw [hnext']; exact mem_log_of_cache_ne_none hin1.1
    have hinp : x0 = x1 := hnc (x0, cOfLog log x0) hmem0 (x1, cOfLog log x0) hmem1 rfl
    have hst : st0 = st1 := by
      have h := congrArg inputLo hinp; dsimp only [x0, x1] at h
      rw [inputLo_append, inputLo_append] at h; exact h
    have hb : b0 = b1 := by
      have h := congrArg inputHi hinp; dsimp only [x0, x1] at h
      rw [inputHi_append, inputHi_append] at h; exact h
    exact ⟨hst, by rw [hb, htail]⟩

/-- Two 256-byte `Entry` values with identical 8 32-byte blocks are equal. -/
private lemma entry_eq_of_blocks_eq {v0 v1 : Entry}
    (h : ∀ b < 8, entryBlockDigest v0 b = entryBlockDigest v1 b) : v0 = v1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb : i / 256 < 8 := by unfold LEAF_SIZE at hi; omega
  have hj : i % 256 < 256 := Nat.mod_lt i (by decide)
  have hbit := congrArg (fun d : Digest => d.getLsbD (i % 256)) (h (i / 256) hb)
  unfold entryBlockDigest at hbit
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    show 256 * (i / 256) + i % 256 = i by omega] at hbit
  exact hbit

/-- Helper: if `p ⟨c, hc⟩ = true`, then `(capsOf p)[(capsBefore p c).length]? = some ⟨c, hc⟩`. -/
private lemma capsOf_getElem?_capsBefore_bind (p : Fin 16 → Bool) (c : Nat) (hc : c < 16)
    (hp : p ⟨c, hc⟩ = true) :
    (capsOf p)[(capsBefore p c).length]? = some ⟨c, hc⟩ := by
  have haux : ∀ n, n ≤ 16 → c < n → (capsBefore p n)[(capsBefore p c).length]? = some ⟨c, hc⟩ := by
    intro n
    induction n with
    | zero => intro _ hlt; omega
    | succ m ih =>
      intro hm hlt
      have hstep : capsBefore p (m + 1) =
          capsBefore p m ++ (if p ⟨m, by omega⟩ then [⟨m, by omega⟩] else []) := by
        unfold capsBefore
        rw [show (List.finRange 16).take (m + 1) = (List.finRange 16).take m ++ [⟨m, by omega⟩] by
              rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; omega)]
              simp [List.getElem_finRange],
            List.filter_append]
        simp only [List.filter]; cases p ⟨m, by omega⟩ <;> rfl
      rw [hstep]
      by_cases hcm : c < m
      · have ih' := ih (by omega) hcm
        have hltLen : (capsBefore p c).length < (capsBefore p m).length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at ih'
          cases ih'
        rw [List.getElem?_append_left hltLen]
        exact ih'
      · have hceq : c = m := by omega
        subst hceq
        simp only [hp, ↓reduceIte, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
  rw [← capsBefore_16 p]
  exact haux 16 (Nat.le_refl 16) hc

/-- From a successful `replayOpeningM` in a good log `logF`, extract:
- a message `m : Fin 16 → GF256` within Hamming distance `≤ 16` of `extractCosetWord logF 0 _ rt`,
- the bottom record `(salt, sibs)` with `sibs.length = 20`,
- both the 8-block salted leaf chain and 20-step bottom path in `logF`, climbing to `gfToDigest (m capIdx)`. -/
private lemma extract_opening_of_logRun (permutation : Perm) (rt : Commitment)
    (positions : Positions) (values : Values positions) (proof : Proof)
    (i : Index) (hi : i ∈ positions) (log0 : QueryLog) (res : Bool × QueryLog)
    (hres : res ∈ support (logRun permutation (replayOpeningM rt positions values proof i hi) log0)) :
    LogExt log0 res.2 ∧
    (res.1 = true → ∀ logF, LogExt res.2 logF → LogGood logF → ¬ HasBadQuery logF →
      let capIdx : Fin 16 := ⟨i.val / 2 ^ 20, by have := i.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩
      ∃ (m : Fin 16 → GF256) (salt : Digest) (sibs : List Digest),
        hammingDist (extractCosetWord logF 0 (by omega) rt) (bfEncode 0 m) ≤ bfRadius 0 ∧
        sibs.length = 20 ∧
        foldlInLog logF salt ((List.range 8).map (entryBlockDigest (values ⟨i, hi⟩))) ∧
        climbPathInLog logF (CheckExec.leafDigest (cOfLog logF) salt (values ⟨i, hi⟩)) i.val sibs ∧
        climbPath (cOfLog logF) (CheckExec.leafDigest (cOfLog logF) salt (values ⟨i, hi⟩)) i.val sibs =
          gfToDigest (m capIdx)) := by
  unfold replayOpeningM at hres
  dsimp only at hres
  split at hres
  · -- Mode 0
    simp only [logRun_bind, logRun_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨root, l1⟩, hRoot, ⟨leaf, l2⟩, hLeaf, ⟨capGot, l3⟩, hCap, hEq⟩
    subst hEq
    have ⟨e01, hrtSup⟩ := cosetNode0M_logRun_support permutation _ 5 1 (by omega) (by decide) (by decide) log0 (root, l1) hRoot
    have ⟨e12, hlfSup⟩ := foldlCombineM_logRun_support permutation _ _ l1 (leaf, l2) hLeaf
    have ⟨e23, hcpSup⟩ := climbPathM_logRun_support permutation _ _ _ l2 (capGot, l3) hCap
    refine ⟨e01.trans (e12.trans e23), fun htrue logF e3F hg _ => ?_⟩
    rcases Bool.and_eq_true_iff.mp htrue with ⟨hrtBeq, hcapBeq⟩
    have hdec1 : root = rt := beq_iff_eq.mp hrtBeq
    have hdec2 : capGot = proofUpperMode0 proof ⟨i.val / 2 ^ 20, by have := i.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩ :=
      beq_iff_eq.mp hcapBeq
    have ⟨hrtEq, hsub⟩ := hrtSup logF (e12.trans (e23.trans e3F))
    have ⟨hlfEq, hlfIn⟩ := hlfSup logF (e23.trans e3F)
    have ⟨hcpEq, hcpIn⟩ := hcpSup logF e3F
    set y : Fin 16 → GF256 := fun c => digestToGF (proofUpperMode0 proof c)
    have hroot : cosetTreeRoot (cOfLog logF) 0 (by omega) (bfEncode 0 y) = rt :=
      hrtEq.symm.trans hdec1
    have hinLog := cosetTreeInLog_of_subtree logF (bfEncode 0 y) hsub
    have ⟨_, hdist⟩ := extract_mode0_of_good_log hg hroot hinLog
    let brec := proofBottomRecord proof (mode0HeaderBytes + 672 * sortIndex positions i hi)
    have hlfDig : leaf = CheckExec.leafDigest (cOfLog logF) brec.1 (values ⟨i, hi⟩) := by
      rw [check_leafDigest_eq_foldl]; exact hlfEq
    rw [hlfDig] at hcpEq hcpIn
    refine ⟨y, brec.1, brec.2, hdist, by simp [brec, proofBottomRecord, vcrBottomDepth], hlfIn, hcpIn, ?_⟩
    exact hcpEq.symm.trans hdec2
  · -- Mode 1
    simp only [logRun_bind, logRun_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨upOk, l1⟩, hUp, ⟨leaf, l2⟩, hLeaf, ⟨capGot, l3⟩, hCap, hEq⟩
    subst hEq
    have ⟨e01, hupSup⟩ := verifyUpperMode1M_logRun_support permutation rt positions _ log0 (upOk, l1) hUp
    have ⟨e12, hlfSup⟩ := foldlCombineM_logRun_support permutation _ _ l1 (leaf, l2) hLeaf
    have ⟨e23, hcpSup⟩ := climbPathM_logRun_support permutation _ _ _ l2 (capGot, l3) hCap
    refine ⟨e01.trans (e12.trans e23), fun htrue logF e3F hg hnbq => ?_⟩
    rcases Bool.and_eq_true_iff.mp htrue with ⟨hupTrue, hcapDec⟩
    have hcapEq : capGot = mode1CapMap positions proof ⟨i.val / 2 ^ 20, by have := i.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩ :=
      beq_iff_eq.mp hcapDec
    have ⟨hver, hinLog⟩ := hupSup hupTrue logF (e12.trans (e23.trans e3F))
    have ⟨hlfEq, hlfIn⟩ := hlfSup logF (e23.trans e3F)
    have ⟨hcpEq, hcpIn⟩ := hcpSup logF e3F
    obtain ⟨m, hdist, hagree⟩ := extract_mode1_of_good_log hg hnbq ⟨i, hi⟩ hver hinLog
    let capIdx : Fin 16 := ⟨i.val / 2 ^ 20, by have := i.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩
    have htouch : touchedPred positions capIdx = true := by
      unfold touchedPred; rw [decide_eq_true_eq]; exact ⟨i, hi, rfl⟩
    have htc_elem : (touchedCaps positions)[(capsBefore (touchedPred positions) capIdx.val).length]? =
        some capIdx := by
      have h := capsOf_getElem?_capsBefore_bind (touchedPred positions) capIdx.val capIdx.isLt htouch
      simpa only [capsOf_touchedPred] using h
    have hk_lt : (capsBefore (touchedPred positions) capIdx.val).length < (touchedCaps positions).length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htc_elem
      cases htc_elem
    set idxK := (capsBefore (touchedPred positions) capIdx.val).length
    let pf := proofUpperMode1 (touchedCaps positions).length proof
    let pairs := (touchedCaps positions).zip (pf.capRoots.map digestToGF)
    have hmemZip : (capIdx, digestToGF (mode1CapMap positions proof capIdx)) ∈ pairs := by
      have hcapElem : (pf.capRoots.map digestToGF)[idxK]? =
          some (digestToGF (mode1CapMap positions proof capIdx)) := by
        simp [pf, proofUpperMode1, mode1CapMap, htouch, idxK, hk_lt]
      have hzipElem : pairs[idxK]? = some (capIdx, digestToGF (mode1CapMap positions proof capIdx)) := by
        dsimp only [pairs]
        rw [List.zip, List.getElem?_zipWith, htc_elem, hcapElem]
      exact List.mem_of_getElem? hzipElem
    have hmCap : gfToDigest (m capIdx) = mode1CapMap positions proof capIdx := by
      rw [hagree _ hmemZip]
      exact gfToDigest_digestToGF _
    let brec := proofBottomRecord proof
      (mode1HeaderBytes (touchedCaps positions).length + 672 * sortIndex positions i hi)
    have hlfDig : leaf = CheckExec.leafDigest (cOfLog logF) brec.1 (values ⟨i, hi⟩) := by
      rw [check_leafDigest_eq_foldl]; exact hlfEq
    rw [hlfDig] at hcpEq hcpIn
    refine ⟨m, brec.1, brec.2, hdist, by simp [brec, proofBottomRecord, vcrBottomDepth], hlfIn, hcpIn, ?_⟩
    exact hcpEq.symm.trans (hcapEq.trans hmCap.symm)

/-- Core deterministic soundness theorem: whenever `boundedCanopySearch` returns `true` under `logRun`,
the final query log must fail `LogGood` or trigger `HasBadQuery`. -/
theorem search_true_implies_bad_log (permutation : Perm) (adversary : Scheme.Adversary)
    (budget : Nat) (res : Bool × QueryLog)
    (hres : res ∈ support (logRun permutation (boundedCanopySearch adversary budget) []))
    (htrue : res.1 = true) :
    ¬ LogGood res.2 ∨ HasBadQuery res.2 := by
  by_contra hgood
  push Not at hgood
  rcases hgood with ⟨hg, hnbq⟩
  have hsg := logGood_structGood hg
  have hnc := logStructGood_noCollision hsg
  unfold boundedCanopySearch at hres
  rw [logRun_bind, mem_support_bind_iff] at hres
  rcases hres with ⟨⟨optClaim, log1⟩, _, hreplay⟩
  cases optClaim with
  | none =>
    dsimp only at hreplay
    rw [logRun_pure, support_pure, Set.mem_singleton_iff] at hreplay
    rw [hreplay] at htrue; exact Bool.noConfusion htrue
  | some claim =>
    dsimp only at hreplay
    unfold replayCanopyClaimM at hreplay
    by_cases hconf : claim.Conflicting
    · simp only [hconf, ↓reduceDIte] at hreplay
      set i := Classical.choose hconf
      have ⟨h₀, h₁, hvalNe⟩ := Classical.choose_spec hconf
      simp only [logRun_bind, logRun_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hreplay
      rcases hreplay with ⟨⟨ok0, log2⟩, hok0, ⟨ok1, log3⟩, hok1, hEq⟩
      subst hEq
      rcases Bool.and_eq_true_iff.mp htrue with ⟨ht0, ht1⟩
      have ⟨_, hex0⟩ := extract_opening_of_logRun permutation claim.root claim.positions₀
        claim.values₀ claim.proof₀ i h₀ log1 (ok0, log2) hok0
      have ⟨e23, hex1⟩ := extract_opening_of_logRun permutation claim.root claim.positions₁
        claim.values₁ claim.proof₁ i h₁ log2 (ok1, log3) hok1
      obtain ⟨m0, salt0, sibs0, hdist0, hlen0, hfold0, hcl0, hcap0⟩ := hex0 ht0 log3 e23 hg hnbq
      obtain ⟨m1, salt1, sibs1, hdist1, hlen1, hfold1, hcl1, hcap1⟩ := hex1 ht1 log3 (LogExt.refl _) hg hnbq
      have hmEq : m0 = m1 := unique_decoding 0 (by omega)
        (extractCosetWord log3 0 (by omega) claim.root) m0 m1 hdist0 hdist1
      have hcapEq : climbPath (cOfLog log3) (CheckExec.leafDigest (cOfLog log3) salt0 (claim.values₀ ⟨i, h₀⟩)) i.val sibs0 =
          climbPath (cOfLog log3) (CheckExec.leafDigest (cOfLog log3) salt1 (claim.values₁ ⟨i, h₁⟩)) i.val sibs1 := by
        rw [hcap0, hcap1, hmEq]
      have hleafEq : CheckExec.leafDigest (cOfLog log3) salt0 (claim.values₀ ⟨i, h₀⟩) =
          CheckExec.leafDigest (cOfLog log3) salt1 (claim.values₁ ⟨i, h₁⟩) :=
        climbPath_eq_of_noCollision hnc sibs0 sibs1 _ _ i.val (hlen0.trans hlen1.symm) hcl0 hcl1 hcapEq
      rw [check_leafDigest_eq_foldl, check_leafDigest_eq_foldl] at hleafEq
      have ⟨_, hblocksEq⟩ := foldl_eq_of_noCollision hnc _ _ salt0 salt1 (by simp) hfold0 hfold1 hleafEq
      have hvEq : claim.values₀ ⟨i, h₀⟩ = claim.values₁ ⟨i, h₁⟩ := by
        apply entry_eq_of_blocks_eq
        intro b hb
        have hget := congrArg (fun l : List Digest => l[b]?) hblocksEq
        simp only [List.getElem?_map, List.getElem?_range hb, Option.map_some, Option.some.injEq] at hget
        exact hget
      exact hvalNe hvEq
    · simp only [hconf, ↓reduceDIte] at hreplay
      rw [logRun_pure, support_pure, Set.mem_singleton_iff] at hreplay
      rw [hreplay] at htrue; exact Bool.noConfusion htrue

/-! ## 5. Probability Assembly: `submission_binding` -/

private lemma logRun_fst_evalDist_eq (permutation : Perm) {α : Type}
    (computation : OracleComp World α) :
    𝒟[Prod.fst <$> logRun permutation computation []] =
    𝒟[do let table ← $ᵗ Compression; fixedOracleRun ⟨table, permutation⟩ computation] := by
  rw [← compression_sampling_empty, ← logCache_nil, ← logRun_map_logCache_eq_compressionRun]
  simp only [Functor.map_map]
  rfl

private lemma binding_fixed_le_search (oracle : Oracle) (adversary : Scheme.Adversary) (budget : Nat) :
    prEvent ((fun result => submission.scheme.Breaks oracle result.1 ∧ result.2 ≤ budget) <$> oracle.run adversary) ≤
    prEvent ((fun b : Bool => b = true) <$> fixedOracleRun oracle (boundedCanopySearch adversary budget)) := by
  classical
  rw [← limit_public_probability oracle adversary budget (submission.scheme.Breaks oracle)]
  have hrhs : fixedOracleRun oracle (boundedCanopySearch adversary budget) =
      (oracle.run (limitPublicQueries adversary budget) >>= fun p =>
        match p.1 with
        | none => pure false
        | some claim => Prod.fst <$> oracle.run (replayCanopyClaimM claim)) := by
    unfold fixedOracleRun boundedCanopySearch
    rw [oracle_run_bind, map_bind]
    apply bind_congr; rintro ⟨res, calls⟩
    cases res with
    | none => simp [oracle_run_pure]
    | some claim =>
      dsimp only
      rw [map_bind, map_eq_bind_pure_comp]
      apply bind_congr; rintro ⟨b, n⟩
      simp
  rw [hrhs, OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
  apply ENNReal.tsum_le_tsum
  rintro ⟨result, calls⟩
  cases result with
  | none =>
    simp
  | some claim =>
    dsimp only
    by_cases hbr : submission.scheme.Breaks oracle claim
    · rcases replayCanopyClaimM_oracle_run_of_breaks oracle claim hbr with ⟨n, hn⟩
      rw [hn, map_pure, prEvent_pure]
      simp [hbr]
    · simp [hbr]

private lemma fixed_permutation_canopy_bound (permutation : Perm) (adversary : Scheme.Adversary)
    (budget : Nat) (hpos : 1 ≤ budget) (hsmall : budget ≤ 2 ^ BINDING_SECURITY_BITS) :
    prEvent ((fun b : Bool => b = true) <$> ((($ᵗ Compression) >>= fun compression =>
      fixedOracleRun ⟨compression, permutation⟩ (boundedCanopySearch adversary budget)))) ≤
      (budget : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
  have heq := (EvalDistEq.of_evalDist_eq
    (logRun_fst_evalDist_eq permutation (boundedCanopySearch adversary budget))).prEvent_eq
    (fun b : Bool => b = true)
  simp only [prEvent_map] at heq
  rw [← heq]
  have hmono :
      prEvent ((fun r : Bool × QueryLog => r.1 = true) <$>
        logRun permutation (boundedCanopySearch adversary budget) []) ≤
      prEvent ((fun r => ¬ LogGood r.2 ∨ HasBadQuery r.2) <$>
        logRun permutation (boundedCanopySearch adversary budget) []) :=
    prEvent_mono_of_support _ _ _ fun r hmem htrue =>
      search_true_implies_bad_log permutation adversary budget r hmem htrue
  exact hmono.trans (canopy_rom_bad_bound permutation (boundedCanopySearch adversary budget)
    budget 12728 hpos hsmall (by decide) (boundedCanopySearch_bound adversary budget))

private lemma sampled_canopy_bound (adversary : Scheme.Adversary) (budget : Nat)
    (hpos : 1 ≤ budget) (hsmall : budget ≤ 2 ^ BINDING_SECURITY_BITS) :
    prEvent ((fun b : Bool => b = true) <$> (Oracle.sample >>= fun oracle =>
      fixedOracleRun oracle (boundedCanopySearch adversary budget))) ≤
      (budget : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
  have hswap := distribution_bind_comm ($ᵗ Compression) ($ᵗ Perm)
    (fun compression permutation => fixedOracleRun ⟨compression, permutation⟩ (boundedCanopySearch adversary budget))
  have hpr := (EvalDistEq.of_evalDist_eq hswap).prEvent_eq (fun b : Bool => b = true)
  simp only [Oracle.sample, bind_assoc, pure_bind]
  rw [hpr]
  apply prEvent_bind_le_of_forall_le_of_support
  intro permutation _
  exact fixed_permutation_canopy_bound permutation adversary budget hpos hsmall

private lemma binding_large_budget_canopy (adversary : Scheme.Adversary) (budget : Nat)
    (hlarge : 2 ^ BINDING_SECURITY_BITS ≤ budget) :
    prEvent ((fun (oracle, claim, calls) => submission.scheme.Breaks oracle claim ∧ calls ≤ budget) <$>
      Scheme.bindingGame adversary) ≤
    (budget : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
  apply le_trans (prEvent_le_one _)
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr
  simpa using (show ((2 ^ BINDING_SECURITY_BITS : Nat) : ENNReal) ≤ budget from
    Nat.cast_le.mpr hlarge)

/-- **Certificate Field 8: `Binding` (Full 120-bit Position Binding in the ROM).** -/
theorem submission_binding : submission.scheme.Binding := by
  intro adversary budget hpos
  by_cases hlarge : 2 ^ BINDING_SECURITY_BITS ≤ budget
  · exact binding_large_budget_canopy adversary budget hlarge
  · have hred :
        prEvent ((fun (oracle, claim, calls) => submission.scheme.Breaks oracle claim ∧ calls ≤ budget) <$>
          Scheme.bindingGame adversary) ≤
        prEvent ((fun b : Bool => b = true) <$> (Oracle.sample >>= fun oracle =>
          fixedOracleRun oracle (boundedCanopySearch adversary budget))) := by
      simp only [Scheme.bindingGame, bind_pure_comp]
      rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
      apply ENNReal.tsum_le_tsum
      intro oracle
      apply mul_le_mul' le_rfl
      rw [prEvent_map]
      exact binding_fixed_le_search oracle adversary budget
    exact hred.trans (sampled_canopy_bound adversary budget hpos (by omega))

end CommitGolfCandidate.CanopyBinding
