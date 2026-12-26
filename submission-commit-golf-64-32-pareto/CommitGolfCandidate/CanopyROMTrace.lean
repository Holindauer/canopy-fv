import CommitGolfCandidate.CanopyVCRSpec
import CommitGolfCandidate.CompressionROM

/-!
# Lazy ROM Query Log, Causal Merkle Extraction, and Fiat–Shamir Unwinding

Augments `compressionRun` with an append-only, duplicate-free `QueryLog := List (CompressionSpec.Domain × Digest)`
(stored newest-first) that has the exact same distribution on `(result, logCache log)` as
`compressionRun`.

Defines:
1. `findPreimage log u`: looks up the preimage `(L, R)` of digest `u` in `log`.
2. `extractCosetWord log j hj rt`: extracts the unique `Fin (bfCodeLen j) → GF256` coset-pair
   codeword committed under `rt` in `log` (assigning `0` to unbuilt leaves), together with:
   - **Soundness** under `LogNoCollision`: any coset opening verified in `log` matches `extractCosetWord`.
   - **Causal Freezing** under `StepNoBackwardHit`: once `rt` appears in `keyHalves log`, its entire
     extracted codeword is immutable under all subsequent fresh queries.
3. `unwindLeft log fuel u`: deterministically unwinds a Fiat–Shamir left-child chain back to
   `fsInitTag mask`, recovering `(mask, rt, absorbed, outs)` uniquely under `LogNoCollision` +
   no `fsInitTag` outputs, with both **exactness** on `computeTranscript` and **causal freezing**.
-/

namespace CommitGolfCandidate.CanopyROMTrace

open CommitGolf
open OracleComp OracleSpec
open CommitGolfCandidate
open CommitGolfCandidate.CanopyProximity
open CommitGolfCandidate.CanopySumcheck
open CommitGolfCandidate.CanopyVCRSpec

/-! ## 1. Query Log & Lazy Trace Semantics -/

abbrev QueryLog := List (CompressionSpec.Domain × Digest)

def inputLo (x : CompressionSpec.Domain) : Digest := x.extractLsb' 0 256
def inputHi (x : CompressionSpec.Domain) : Digest := x.extractLsb' 256 256

lemma inputLo_append (R L : Digest) : inputLo (R ++ L) = L := by
  unfold inputLo
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((R ++ L).extractLsb' 0 256).getLsbD i = L.getLsbD i
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append, Nat.zero_add, ↓reduceIte]

lemma inputHi_append (R L : Digest) : inputHi (R ++ L) = R := by
  unfold inputHi
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((R ++ L).extractLsb' 256 256).getLsbD i = R.getLsbD i
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (256 + i < 256) by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

lemma append_inputHi_inputLo (x : CompressionSpec.Domain) : inputHi x ++ inputLo x = x := by
  unfold inputHi inputLo
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h256 : i < 256
  · simp only [h256, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
      Nat.zero_add]; rfl
  · have hsub : i - 256 < 256 := by omega
    have hadd : 256 + (i - 256) = i := by omega
    simp only [h256, ↓reduceIte, BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and, hadd]
    rfl

def logCache (log : QueryLog) : CompressionCache :=
  ⟨fun x => (log.find? fun p => p.1 == x).map Prod.snd⟩

/-- Total compression function extending a finite `QueryLog` by `0` outside the log. -/
def cOfLog (log : QueryLog) : Compression :=
  fun x => ((logCache log) x).getD 0

lemma logCache_nil : logCache [] = (∅ : CompressionCache) := by
  ext x; rfl

lemma logCache_cons (x : CompressionSpec.Domain) (y : Digest) (log : QueryLog) :
    logCache ((x, y) :: log) = (logCache log).cacheQuery x y := by
  apply QueryCache.ext
  intro k
  by_cases h : k = x
  · subst h
    simp [logCache, QueryCache.cacheQuery]
    rfl
  · have hne : (x == k) = false := beq_false_of_ne (Ne.symm h)
    have hq := QueryCache.cacheQuery_of_ne (logCache log) (y : CompressionSpec.Range x) h
    rw [hq]
    simp [logCache, hne]

lemma logCache_eq_some_of_mem_nodup {log : QueryLog} (hnodup : (log.map Prod.fst).Nodup)
    {x : CompressionSpec.Domain} {y : Digest} (hmem : (x, y) ∈ log) :
    logCache log x = some y := by
  induction log with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with hhd | htl
    · rcases hd with ⟨hx, hy⟩
      simp only [Prod.mk.injEq] at hhd
      rcases hhd with ⟨rfl, rfl⟩
      simp [logCache]; rfl
    · have hne : hd.1 ≠ x := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem htl)
      have hbeq : (hd.1 == x) = false := beq_false_of_ne hne
      change ((List.find? (fun p => p.1 == x) (hd :: tl)).map Prod.snd) = some y
      simp only [List.find?_cons, hbeq]
      exact ih hnodup.2 htl

lemma mem_of_logCache_eq_some {log : QueryLog} {x : CompressionSpec.Domain} {y : Digest}
    (h : logCache log x = some y) : (x, y) ∈ log := by
  change ((log.find? fun p => p.1 == x).map Prod.snd) = some y at h
  cases hfind : log.find? (fun p => p.1 == x) with
  | none => rw [hfind] at h; cases h
  | some p =>
    rw [hfind] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred : p.1 = x := by simpa using List.find?_some hfind
    rcases p with ⟨px, py⟩
    dsimp only at h hpred
    subst h; subst hpred
    exact hmem

lemma cOfLog_eq_of_logCache_eq_some {log : QueryLog} {x : CompressionSpec.Domain} {y : Digest}
    (h : logCache log x = some y) : cOfLog log x = y := by
  unfold cOfLog; rw [h]; rfl

/-- Lazy compression handler that records every fresh `(input, answer)` pair into `QueryLog`. -/
def logHandler (permutation : Perm) : QueryImpl World (StateT QueryLog ProbComp)
  | .inl coins => do
      let answer ← (liftM (unifSpec.query coins) : ProbComp (unifSpec.Range coins))
      return answer
  | .inr (.inl input) => do
      let log ← get
      match logCache log input with
      | some answer => return answer
      | none => do
          let answer ← ($ᵗ Digest)
          set ((input, answer) :: log)
          return answer
  | .inr (.inr (.inl input)) => pure (permutation input)
  | .inr (.inr (.inr input)) => pure (permutation.symm input)

def logRun (permutation : Perm) {α : Type} (computation : OracleComp World α)
    (log : QueryLog) : ProbComp (α × QueryLog) :=
  (simulateQ (logHandler permutation) computation).run log

theorem logRun_pure (permutation : Perm) {α : Type} (value : α) (log : QueryLog) :
    logRun permutation (pure value) log = pure (value, log) := by
  simp [logRun]

theorem logRun_query_bind (permutation : Perm) {α : Type} (query : World.Domain)
    (next : World.Range query → OracleComp World α) (log : QueryLog) :
    logRun permutation ((liftM (World.query query) : OracleComp World _) >>= next) log =
      (logHandler permutation query).run log >>= fun result =>
        logRun permutation (next result.1) result.2 := by
  simp [logRun, simulateQ_bind, StateT.run_bind]

theorem logRun_private (permutation : Perm) {α : Type} (coins : unifSpec.Domain)
    (next : unifSpec.Range coins → OracleComp World α) (log : QueryLog) :
    logRun permutation ((liftM (World.query (.inl coins)) : OracleComp World _) >>= next) log =
      (liftM (unifSpec.query coins) : ProbComp _) >>= fun answer =>
        logRun permutation (next answer) log := by
  rw [logRun_query_bind]
  simp [logHandler]

theorem logRun_compress (permutation : Perm) {α : Type} (input : CompressionSpec.Domain)
    (next : CompressionSpec.Range input → OracleComp World α) (log : QueryLog) :
    logRun permutation ((liftM (World.query (.inr (.inl input))) : OracleComp World _) >>= next) log =
      match logCache log input with
      | some answer => logRun permutation (next answer) log
      | none => ($ᵗ Digest) >>= fun answer =>
          logRun permutation (next answer) ((input, answer) :: log) := by
  rw [logRun_query_bind]
  simp only [logHandler, StateT.run_bind, StateT.run_get, pure_bind]
  cases logCache log input with
  | some answer => simp
  | none =>
    simp only [StateT.run_bind, StateT.run_map, StateT.run_set, StateT.run_lift,
      bind_assoc, pure_bind, map_eq_bind_pure_comp]
    rfl

theorem logRun_permute (permutation : Perm) {α : Type} (input : BitVec PERMUTATION_WIDTH)
    (next : BitVec PERMUTATION_WIDTH → OracleComp World α) (log : QueryLog) :
    logRun permutation ((liftM (World.query (.inr (.inr (.inl input)))) : OracleComp World _) >>= next) log =
      logRun permutation (next (permutation input)) log := by
  rw [logRun_query_bind]; rfl

theorem logRun_inverse (permutation : Perm) {α : Type} (input : BitVec PERMUTATION_WIDTH)
    (next : BitVec PERMUTATION_WIDTH → OracleComp World α) (log : QueryLog) :
    logRun permutation ((liftM (World.query (.inr (.inr (.inr input)))) : OracleComp World _) >>= next) log =
      logRun permutation (next (permutation.symm input)) log := by
  rw [logRun_query_bind]; rfl

/-- Projecting `logRun` via `logCache` produces the exact `compressionRun` distribution. -/
theorem logRun_map_logCache_eq_compressionRun (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (log : QueryLog) :
    Prod.map id logCache <$> logRun permutation computation log =
      compressionRun permutation computation (logCache log) := by
  induction computation using OracleComp.inductionOn generalizing log with
  | pure value =>
    rw [logRun_pure, compression_run_pure]; simp
  | query_bind query next ih =>
    rcases query with coins | publicQuery
    · rw [logRun_private, compression_run_private, map_bind]
      exact bind_congr fun answer => ih answer log
    · rcases publicQuery with input | permQuery
      · rw [logRun_compress, compression_run_compress]
        cases h : logCache log input with
        | some answer =>
          exact ih answer log
        | none =>
          rw [map_bind]
          refine bind_congr fun answer => ?_
          have hstep := ih answer ((input, answer) :: log)
          rw [logCache_cons] at hstep
          exact hstep
      · rcases permQuery with input | input
        · rw [logRun_permute, compression_run_permute]; exact ih _ log
        · rw [logRun_inverse, compression_run_inverse]; exact ih _ log

/-- Every `(result, finalLog)` in the support of `logRun` starting from a duplicate-free log
keeps `(finalLog.map Prod.fst).Nodup` and extends `log` as a suffix. -/
theorem logRun_support_nodup (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (log : QueryLog)
    (hnodup : (log.map Prod.fst).Nodup)
    {res : α × QueryLog} (hmem : res ∈ support (logRun permutation computation log)) :
    (res.2.map Prod.fst).Nodup ∧ ∀ p ∈ log, p ∈ res.2 := by
  induction computation using OracleComp.inductionOn generalizing log with
  | pure value =>
    rw [logRun_pure] at hmem
    simp only [support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hnodup, fun _ hp => hp⟩
  | query_bind query next ih =>
    rcases query with coins | publicQuery
    · rw [logRun_private, mem_support_bind_iff] at hmem
      rcases hmem with ⟨a, _, ha⟩
      exact ih a log hnodup ha
    · rcases publicQuery with input | permQuery
      · rw [logRun_compress] at hmem
        cases h : logCache log input with
        | some answer =>
          rw [h] at hmem
          exact ih answer log hnodup hmem
        | none =>
          rw [h, mem_support_bind_iff] at hmem
          rcases hmem with ⟨y, _, hy⟩
          have hnotmem : input ∉ log.map Prod.fst := by
            intro hm
            rw [List.mem_map] at hm
            rcases hm with ⟨⟨kx, ky⟩, hpm, rfl⟩
            have hsome := logCache_eq_some_of_mem_nodup hnodup hpm
            rw [h] at hsome; cases hsome
          have hnd' : (((input, y) :: log).map Prod.fst).Nodup := by
            simp only [List.map_cons, List.nodup_cons]
            exact ⟨hnotmem, hnodup⟩
          have ⟨hndFinal, hsub⟩ := ih y ((input, y) :: log) hnd' hy
          exact ⟨hndFinal, fun p hp => hsub p (List.mem_cons_of_mem _ hp)⟩
      · rcases permQuery with input | input
        · rw [logRun_permute] at hmem; exact ih _ log hnodup hmem
        · rw [logRun_inverse] at hmem; exact ih _ log hnodup hmem

/-! ## 2. Basic Structural Properties of a Good Query Log -/

/-- No two distinct keys in `log` map to the same output digest. -/
def LogNoCollision (log : QueryLog) : Prop :=
  ∀ p ∈ log, ∀ q ∈ log, p.2 = q.2 → p.1 = q.1

/-- `u` appears as either 256-bit half of some input key in `log`. -/
def InKeyHalves (log : QueryLog) (u : Digest) : Prop :=
  ∃ p ∈ log, u = inputLo p.1 ∨ u = inputHi p.1

/-- Domain-separation tag test: `d` is `fsInitTag mask` (`mask < 65536`) or `querySeedTag m` (`m < 7`). -/
def IsDomainTag (d : Digest) : Prop :=
  (∃ mask < 65536, d = fsInitTag mask) ∨ (∃ m < vcrNumSeeds, d = querySeedTag m)

/-- Fresh output `y` does not collide with any existing output in `log`. -/
def StepNoCollision (log : QueryLog) (y : Digest) : Prop :=
  ∀ p ∈ log, y ≠ p.2

/-- Fresh output `y` does not hit any key half in `log`, nor `x`'s own halves, nor any domain tag. -/
def StepNoBackwardHit (log : QueryLog) (x : CompressionSpec.Domain) (y : Digest) : Prop :=
  ¬ InKeyHalves log y ∧ y ≠ inputLo x ∧ y ≠ inputHi x ∧ ¬ IsDomainTag y

/-- Structural (collision-free + causal/backward-hit-free + nodup) log predicate. -/
def LogStructGood : QueryLog → Prop
  | [] => True
  | (x, y) :: log =>
    LogStructGood log ∧
    logCache log x = none ∧
    StepNoCollision log y ∧
    StepNoBackwardHit log x y

lemma logStructGood_nodup {log : QueryLog} (hg : LogStructGood log) :
    (log.map Prod.fst).Nodup := by
  induction log with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨x, y⟩
    rcases hg with ⟨htl, hfresh, _, _⟩
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih htl⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨kx, ky⟩, hpm, rfl⟩
    have hsome := logCache_eq_some_of_mem_nodup (ih htl) hpm
    rw [hfresh] at hsome; cases hsome

lemma logStructGood_noCollision {log : QueryLog} (hg : LogStructGood log) :
    LogNoCollision log := by
  induction log with
  | nil => intro p hp; simp at hp
  | cons hd tl ih =>
    rcases hd with ⟨x, y⟩
    rcases hg with ⟨htl, _, hnocoll, _⟩
    intro p hp q hq heq
    rcases List.mem_cons.mp hp with hpeq | hptl <;> rcases List.mem_cons.mp hq with hqeq | hqtl
    · rw [hpeq, hqeq]
    · exfalso; subst hpeq; exact hnocoll q hqtl heq
    · exfalso; subst hqeq; exact hnocoll p hptl heq.symm
    · exact ih htl p hptl q hqtl heq

lemma logStructGood_noDomainTag {log : QueryLog} (hg : LogStructGood log)
    {p : CompressionSpec.Domain × Digest} (hp : p ∈ log) : ¬ IsDomainTag p.2 := by
  induction log with
  | nil => simp at hp
  | cons hd tl ih =>
    rcases hd with ⟨x, y⟩
    rcases hg with ⟨htl, _, _, ⟨_, _, _, hnotag⟩⟩
    rcases List.mem_cons.mp hp with heq | htlp
    · subst heq; exact hnotag
    · exact ih htl htlp

lemma logStructGood_noBackward_mem {log : QueryLog} (hg : LogStructGood log)
    {x : CompressionSpec.Domain} {y : Digest} (hmem : (x, y) ∈ log) :
    y ≠ inputLo x ∧ y ≠ inputHi x := by
  induction log with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨hx, hy⟩
    rcases hg with ⟨htl, _, _, ⟨_, hlo, hhi, _⟩⟩
    rcases List.mem_cons.mp hmem with heq | htlmem
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨hlo, hhi⟩
    · exact ih htl htlmem

/-! ## 3. Preimage Lookup & Causal Merkle Extraction -/

/-- Find the preimage `(L, R)` of digest `u` in `log` (recall `combine L R = compress (R ++ L)`). -/
def findPreimage (log : QueryLog) (u : Digest) : Option (Digest × Digest) :=
  (log.find? fun p => p.2 == u).map fun p => (inputLo p.1, inputHi p.1)

lemma findPreimage_cons_of_ne (log : QueryLog) (x : CompressionSpec.Domain) (y u : Digest)
    (hne : y ≠ u) :
    findPreimage ((x, y) :: log) u = findPreimage log u := by
  unfold findPreimage
  have hbeq : (y == u) = false := beq_false_of_ne hne
  simp [hbeq]

lemma findPreimage_eq_of_mem {log : QueryLog} (hnc : LogNoCollision log)
    {L R u : Digest} (hmem : (R ++ L, u) ∈ log) :
    findPreimage log u = some (L, R) := by
  unfold findPreimage
  have hex : ∃ p ∈ log, (p.2 == u) = true := ⟨(R ++ L, u), hmem, beq_self_eq_true u⟩
  cases hfind : log.find? (fun p => p.2 == u) with
  | none =>
    exfalso
    rcases hex with ⟨p, hpm, hpb⟩
    exact absurd (List.find?_eq_none.mp hfind p hpm) (by simp [hpb])
  | some p =>
    simp only [Option.map_some, Option.some.injEq]
    have hpm := List.mem_of_find?_eq_some hfind
    have hpb : p.2 = u := by simpa using List.find?_some hfind
    have hxeq := hnc p hpm (R ++ L, u) hmem hpb
    rw [hxeq, inputLo_append, inputHi_append]

lemma findPreimage_mem_keyHalves {log : QueryLog} {u L R : Digest}
    (h : findPreimage log u = some (L, R)) :
    InKeyHalves log L ∧ InKeyHalves log R := by
  unfold findPreimage at h
  cases hfind : log.find? (fun p => p.2 == u) with
  | none => rw [hfind] at h; cases h
  | some p =>
    rw [hfind] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    have hpm := List.mem_of_find?_eq_some hfind
    exact ⟨⟨p, hpm, Or.inl h.1.symm⟩, ⟨p, hpm, Or.inr h.2.symm⟩⟩

lemma findPreimage_mem_log {log : QueryLog} {u L R : Digest}
    (h : findPreimage log u = some (L, R)) :
    (R ++ L, u) ∈ log := by
  unfold findPreimage at h
  cases hfind : log.find? (fun p => p.2 == u) with
  | none => rw [hfind] at h; cases h
  | some p =>
    rw [hfind] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    have hpm := List.mem_of_find?_eq_some hfind
    have hpb : p.2 = u := by simpa using List.find?_some hfind
    rcases p with ⟨px, py⟩
    dsimp only at h hpb
    rw [← h.1, ← h.2, append_inputHi_inputLo, ← hpb]
    exact hpm

/-- Walk down a binary Merkle tree of depth `d` from `cur` following the `d` bits of `idx`
(MSB `d - 1` down to LSB `0`). -/
def walkTreeDown (log : QueryLog) : Nat → Digest → Nat → Option Digest
  | 0, cur, _ => some cur
  | d + 1, cur, idx =>
    match findPreimage log cur with
    | none => none
    | some (L, R) =>
      walkTreeDown log d (if idx.testBit d then R else L) idx

/-- Causal freezing of `walkTreeDown` under `StepNoBackwardHit`. -/
lemma walkTreeDown_cons_of_inKeyHalves (log : QueryLog) (x : CompressionSpec.Domain) (y : Digest)
    (hnb : StepNoBackwardHit log x y) :
    ∀ d cur idx, InKeyHalves log cur →
      walkTreeDown ((x, y) :: log) d cur idx = walkTreeDown log d cur idx := by
  intro d
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih =>
    intro cur idx hcur
    have hne : y ≠ cur := fun heq => hnb.1 (heq ▸ hcur)
    simp only [walkTreeDown, findPreimage_cons_of_ne log x y cur hne]
    cases hfp : findPreimage log cur with
    | none => rfl
    | some lr =>
      rcases lr with ⟨L, R⟩
      have ⟨hL, hR⟩ := findPreimage_mem_keyHalves hfp
      by_cases hb : idx.testBit d = true
      · simp only [hb, ↓reduceIte]; exact ih R idx hR
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact ih L idx hL

/-- Soundness of `walkTreeDown` against `climbPath`: if every step of `climbPath` is in `log`
and `LogNoCollision log`, walking down from the resulting root recovers the exact leaf! -/
def climbPathInLog (log : QueryLog) : Digest → Nat → List Digest → Prop
  | _, _, [] => True
  | cur, idx, sib :: rest =>
    let inp := if idx % 2 = 1 then cur ++ sib else sib ++ cur
    logCache log inp ≠ none ∧ climbPathInLog log (cOfLog log inp) (idx / 2) rest

lemma climbPath_eq_walkTreeDown_step {log : QueryLog} (hnc : LogNoCollision log)
    (_hnodup : (log.map Prod.fst).Nodup) :
    ∀ (sibs : List Digest) (leaf : Digest) (idx : Nat),
      climbPathInLog log leaf idx sibs →
      walkTreeDown log sibs.length (climbPath (cOfLog log) leaf idx sibs) idx = some leaf := by
  intro sibs
  induction sibs with
  | nil => intro leaf idx _; rfl
  | cons sib rest ih =>
    intro leaf idx ⟨hinp, hrest⟩
    have hlen : (sib :: rest).length = rest.length + 1 := rfl
    set inp : CompressionSpec.Domain := if idx % 2 = 1 then leaf ++ sib else sib ++ leaf
    set parent : Digest := cOfLog log inp
    have hclimb : climbPath (cOfLog log) leaf idx (sib :: rest) =
        climbPath (cOfLog log) parent (idx / 2) rest := by
      by_cases hodd : idx % 2 = 1
      · simp only [climbPath, combine, hodd, ↓reduceIte, parent, inp]
      · simp only [climbPath, combine, hodd, ↓reduceIte, parent, inp]
    have hwalkSplit : ∀ (d : Nat) (cur : Digest) (m : Nat),
        walkTreeDown log (d + 1) cur m =
          (walkTreeDown log d cur (m / 2)).bind fun u =>
            (findPreimage log u).map fun lr => if m % 2 = 1 then lr.2 else lr.1 := by
      intro d
      induction d with
      | zero =>
        intro cur m
        simp only [walkTreeDown, Option.bind_some, Nat.testBit_zero]
        cases findPreimage log cur with
        | none => rfl
        | some lr =>
          by_cases hm : m % 2 = 1
          · simp [hm]
          · have hm0 : m % 2 = 0 := by omega
            simp [hm0]
      | succ d ihd =>
        intro cur m
        simp only [walkTreeDown]
        cases findPreimage log cur with
        | none => rfl
        | some lr =>
          have hbit : m.testBit (d + 1) = (m / 2).testBit d := Nat.testBit_succ m d
          rw [hbit]
          exact ihd (if (m / 2).testBit d then lr.2 else lr.1) m
    rw [hlen, hclimb, hwalkSplit, ih parent (idx / 2) hrest, Option.bind_some]
    cases hsome : logCache log inp with
    | none => exact (hinp hsome).elim
    | some y =>
      have hmem : (inp, y) ∈ log := mem_of_logCache_eq_some hsome
      have hy : parent = y := cOfLog_eq_of_logCache_eq_some hsome
      rw [hy]
      by_cases hodd : idx % 2 = 1
      · have hinp' : inp = leaf ++ sib := by simp [inp, hodd]; rfl
        rw [hinp'] at hmem
        rw [findPreimage_eq_of_mem hnc hmem]
        simp [hodd]
      · have hinp' : inp = sib ++ leaf := by simp [inp, hodd]; rfl
        rw [hinp'] at hmem
        rw [findPreimage_eq_of_mem hnc hmem]
        simp [hodd]

/-- Extract the coset pair `(L_q, R_q)` at leaf `q < bfCodeLen (j + 1)` under root `rt` in `log`. -/
def extractCosetPair (log : QueryLog) (j : Nat) (rt : Digest) (q : Nat) :
    Option (Digest × Digest) :=
  (walkTreeDown log (cosetTreeDepth j) rt q).bind (findPreimage log)

lemma extractCosetPair_cons_of_inKeyHalves (log : QueryLog) (x : CompressionSpec.Domain) (y : Digest)
    (hnb : StepNoBackwardHit log x y) (j : Nat) (rt : Digest) (q : Nat)
    (hrt : InKeyHalves log rt) :
    extractCosetPair ((x, y) :: log) j rt q = extractCosetPair log j rt q := by
  unfold extractCosetPair
  rw [walkTreeDown_cons_of_inKeyHalves log x y hnb (cosetTreeDepth j) rt q hrt]
  have hwalkMem : ∀ d cur idx u, InKeyHalves log cur →
      walkTreeDown log d cur idx = some u → InKeyHalves log u := by
    intro d
    induction d with
    | zero =>
      intro cur idx u hcur hw
      simp only [walkTreeDown, Option.some.injEq] at hw
      exact hw ▸ hcur
    | succ d ihd =>
      intro cur idx u hcur hw
      simp only [walkTreeDown] at hw
      cases hfp : findPreimage log cur with
      | none => rw [hfp] at hw; cases hw
      | some lr =>
        rw [hfp] at hw
        have ⟨hL, hR⟩ := findPreimage_mem_keyHalves hfp
        by_cases hb : idx.testBit d = true
        · simp only [hb, ↓reduceIte] at hw; exact ihd lr.2 idx u hR hw
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hw; exact ihd lr.1 idx u hL hw
  cases hw : walkTreeDown log (cosetTreeDepth j) rt q with
  | none => rfl
  | some u =>
    simp only [Option.bind_some]
    have hu : InKeyHalves log u := hwalkMem (cosetTreeDepth j) rt q u hrt hw
    have hne : y ≠ u := fun heq => hnb.1 (heq ▸ hu)
    exact findPreimage_cons_of_ne log x y u hne

/-- Soundness of `extractCosetPair`: if `(L, R)` is hashed and climbed to `rt` using entries in `log`,
then `extractCosetPair log j rt q = some (L, R)`. -/
lemma extractCosetPair_of_climbPath {log : QueryLog} (hnc : LogNoCollision log)
    (hnodup : (log.map Prod.fst).Nodup) (j : Nat) (rt L R : Digest) (q : Nat)
    (sibs : List Digest) (hlen : sibs.length = cosetTreeDepth j)
    (hleafIn : logCache log (R ++ L) ≠ none)
    (hpathIn : climbPathInLog log (combine (cOfLog log) L R) q sibs)
    (hclimb : climbPath (cOfLog log) (combine (cOfLog log) L R) q sibs = rt) :
    extractCosetPair log j rt q = some (L, R) := by
  unfold extractCosetPair
  rw [← hlen, ← hclimb, climbPath_eq_walkTreeDown_step hnc hnodup sibs _ q hpathIn, Option.bind_some]
  cases hsome : logCache log (R ++ L) with
  | none => exact (hleafIn hsome).elim
  | some leaf =>
    have hmem : (R ++ L, leaf) ∈ log := mem_of_logCache_eq_some hsome
    have hcomb : combine (cOfLog log) L R = leaf := cOfLog_eq_of_logCache_eq_some hsome
    rw [hcomb]
    exact findPreimage_eq_of_mem hnc hmem

private lemma bfCodeLen_step (j : Nat) (hj : j < 4) : bfCodeLen j = 2 * bfCodeLen (j + 1) := by
  unfold bfCodeLen; interval_cases j <;> decide

/-- Extract the full level-`j` codeword `Fin (bfCodeLen j) → GF256` committed under `rt` in `log`.
Unbuilt leaves default to `0`. -/
noncomputable def extractCosetWord (log : QueryLog) (j : Nat) (_hj : j < 4) (rt : Digest) :
    Fin (bfCodeLen j) → GF256 := fun i =>
  let half := bfCodeLen (j + 1)
  if i.val < half then
    match extractCosetPair log j rt i.val with
    | some (L, _) => digestToGF L
    | none => 0
  else
    match extractCosetPair log j rt (i.val - half) with
    | some (_, R) => digestToGF R
    | none => 0

lemma extractCosetWord_cons_of_inKeyHalves (log : QueryLog) (x : CompressionSpec.Domain) (y : Digest)
    (hnb : StepNoBackwardHit log x y) (j : Nat) (hj : j < 4) (rt : Digest)
    (hrt : InKeyHalves log rt) :
    extractCosetWord ((x, y) :: log) j hj rt = extractCosetWord log j hj rt := by
  funext i
  unfold extractCosetWord
  dsimp only
  split_ifs
  · rw [extractCosetPair_cons_of_inKeyHalves log x y hnb j rt i.val hrt]
  · rw [extractCosetPair_cons_of_inKeyHalves log x y hnb j rt (i.val - bfCodeLen (j + 1)) hrt]

lemma extractCosetWord_of_pair {log : QueryLog} {j : Nat} (hj : j < 4) {rt L R : Digest}
    {q : Nat} (hq : q < bfCodeLen (j + 1))
    (hpair : extractCosetPair log j rt q = some (L, R)) :
    extractCosetWord log j hj rt ⟨q, by
      have := bfCodeLen_step j hj; omega⟩ = digestToGF L ∧
    extractCosetWord log j hj rt ⟨q + bfCodeLen (j + 1), by
      have := bfCodeLen_step j hj; omega⟩ = digestToGF R := by
  constructor
  · unfold extractCosetWord; simp [hq, hpair]
  · unfold extractCosetWord
    have hnot : ¬ (q + bfCodeLen (j + 1) < bfCodeLen (j + 1)) := by omega
    simp [hnot, hpair]

/-! ## 4. Deterministic Fiat–Shamir Transcript Unwinding -/

/-- Inverse of `fsInitTag`: recovers `mask < 65536` from `fsInitTag mask`. -/
def maskOfTag (d : Digest) : Option Nat :=
  let base : Nat := 0x43414E4F50590000
  if base ≤ d.toNat ∧ d.toNat < base + 65536 then some (d.toNat - base) else none

lemma maskOfTag_fsInitTag (mask : Nat) (hm : mask < 65536) :
    maskOfTag (fsInitTag mask) = some mask := by
  unfold maskOfTag fsInitTag
  have hlt : 0x43414E4F50590000 + mask < 2 ^ 256 := by omega
  have htoNat : (BitVec.ofNat 256 (0x43414E4F50590000 + mask)).toNat =
      0x43414E4F50590000 + mask := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [htoNat]
  have hcond : 0x43414E4F50590000 ≤ 0x43414E4F50590000 + mask ∧
      0x43414E4F50590000 + mask < 0x43414E4F50590000 + 65536 := by omega
  simp [hcond]

lemma maskOfTag_eq_some_iff (d : Digest) (mask : Nat) :
    maskOfTag d = some mask ↔ mask < 65536 ∧ d = fsInitTag mask := by
  constructor
  · intro h
    unfold maskOfTag at h
    dsimp only at h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      refine ⟨by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      unfold fsInitTag
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro ⟨hm, rfl⟩
    exact maskOfTag_fsInitTag mask hm

lemma maskOfTag_eq_none_of_not_domainTag {d : Digest} (h : ¬ IsDomainTag d) :
    maskOfTag d = none := by
  cases hm : maskOfTag d with
  | none => rfl
  | some mask =>
    have ⟨hlt, heq⟩ := (maskOfTag_eq_some_iff d mask).mp hm
    exact (h (Or.inl ⟨mask, hlt, heq⟩)).elim

/-- Strictly increasing list of cap indices `v ∈ Fin 16` whose bit is set in `mask`. -/
def capsOfMask (mask : Nat) : List (Fin 16) :=
  (List.finRange 16).filter fun v => mask.testBit v.val

private lemma testBit_add_two_pow_of_lt {acc k i : Nat} (hacc : acc < 2 ^ k) :
    (acc + 2 ^ k).testBit i = (decide (i = k) || acc.testBit i) := by
  by_cases hik : i = k
  · subst hik
    simp only [decide_true, Bool.true_or]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : (acc + 2 ^ i) / 2 ^ i = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hacc]
    rw [hdiv]; decide
  · simp only [hik, decide_false, Bool.false_or]
    by_cases hlt : i < k
    · rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have heven : 2 ^ (k - i) % 2 = 0 := by
        have hk1 : k - i = (k - i - 1) + 1 := by omega
        rw [hk1, pow_succ]; omega
      have hdiv : (acc + 2 ^ k) / 2 ^ i = acc / 2 ^ i + 2 ^ (k - i) := by
        rw [hpow, mul_comm (2 ^ i), Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      rw [hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
      have hmod : (acc / 2 ^ i + 2 ^ (k - i)) % 2 = (acc / 2 ^ i) % 2 := by omega
      rw [hmod]
    · have hgt : k + 1 ≤ i := by omega
      have hpow : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hgt
      have h1 : acc + 2 ^ k < 2 ^ i := by rw [pow_succ] at hpow; omega
      have h2 : acc < 2 ^ i := by omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private lemma foldl_add_two_pow_lt_and_testBit :
    ∀ (l : List (Fin 16)) (acc : Nat),
      acc < 2 ^ 16 →
      l.Pairwise (fun a b : Fin 16 => a.val < b.val) →
      (∀ w ∈ l, acc < 2 ^ w.val) →
      (l.foldl (fun a (w : Fin 16) => a + 2 ^ w.val) acc < 2 ^ 16) ∧
      ∀ v : Fin 16,
        (l.foldl (fun a (w : Fin 16) => a + 2 ^ w.val) acc).testBit v.val =
        (acc.testBit v.val || l.any (fun w => w == v)) := by
  intro l
  induction l with
  | nil => intro acc hlt _ _; exact ⟨hlt, fun v => by simp⟩
  | cons w tl ih =>
    intro acc _ hpw hacc
    rw [List.pairwise_cons] at hpw
    have hw_lt : acc < 2 ^ w.val := hacc w List.mem_cons_self
    have hacc' : acc + 2 ^ w.val < 2 ^ 16 := by
      have hle : 2 ^ w.val + 2 ^ w.val ≤ 2 ^ 16 := by
        rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by omega) w.isLt
      omega
    have htl_lt : ∀ u ∈ tl, acc + 2 ^ w.val < 2 ^ u.val := by
      intro u hu
      have hwu : w.val + 1 ≤ u.val := hpw.1 u hu
      have hle : 2 ^ w.val + 2 ^ w.val ≤ 2 ^ u.val := by
        rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by omega) hwu
      omega
    obtain ⟨hlt', htb⟩ := ih (acc + 2 ^ w.val) hacc' hpw.2 htl_lt
    refine ⟨hlt', fun v => ?_⟩
    simp only [List.foldl_cons, List.any_cons, htb v, testBit_add_two_pow_of_lt hw_lt]
    by_cases hvw : w = v
    · subst hvw; simp
    · have hvne : v.val ≠ w.val := fun h => hvw (Fin.ext h.symm)
      have hbeq : (w == v) = false := beq_false_of_ne hvw
      simp [hvne, hbeq]

private lemma touchedCaps_pairwise (positions : Positions) :
    (touchedCaps positions).Pairwise (fun a b : Fin 16 => a.val < b.val) := by
  unfold touchedCaps
  exact List.Pairwise.filter _ (by decide)

lemma capsOfMask_touchedMask (positions : Positions) :
    capsOfMask (touchedMask positions) = touchedCaps positions := by
  have hres := (foldl_add_two_pow_lt_and_testBit (touchedCaps positions) 0 (by decide)
    (touchedCaps_pairwise positions) (fun w _ => Nat.two_pow_pos w.val)).2
  unfold capsOfMask touchedMask
  conv_rhs => unfold touchedCaps
  apply List.filter_congr
  intro v _
  rw [hres v, Nat.zero_testBit, Bool.false_or]
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨w, hwf, hweq⟩
    rw [beq_iff_eq] at hweq; subst hweq
    exact (List.mem_filter.mp hwf).2
  · intro h
    exact ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, h⟩, beq_self_eq_true v⟩

lemma capsOfMask_length_le (mask : Nat) : (capsOfMask mask).length ≤ 16 := by
  unfold capsOfMask
  exact (List.length_filter_le _ _).trans (by simp)

lemma touchedMask_lt (positions : Positions) : touchedMask positions < 65536 := by
  unfold touchedMask
  exact (foldl_add_two_pow_lt_and_testBit (touchedCaps positions) 0 (by decide)
    (touchedCaps_pairwise positions) (fun w _ => Nat.two_pow_pos w.val)).1

/-- Unwind a Fiat–Shamir left-child chain from digest `u` back to `fsInitTag mask`.
Returns `(mask, rt, absorbed, outs)` where:
- `absorbed` lists the absorbed right-hand digests in chronological order `[d_0, d_1, ...]`,
- `outs` lists the intermediate outputs `[st_init, o_0, o_1, ..., u]` (`outs.length = absorbed.length + 1`). -/
def unwindLeft (log : QueryLog) : Nat → Digest →
    Option (Nat × Digest × List Digest × List Digest)
  | 0, _ => none
  | fuel + 1, u =>
    match findPreimage log u with
    | none => none
    | some (L, R) =>
      match maskOfTag L with
      | some mask => some (mask, R, [], [u])
      | none =>
        match unwindLeft log fuel L with
        | none => none
        | some (mask, rt, absorbed, outs) =>
          some (mask, rt, absorbed ++ [R], outs ++ [u])

lemma unwindLeft_cons_of_inKeyHalves (log : QueryLog) (x : CompressionSpec.Domain) (y : Digest)
    (hnb : StepNoBackwardHit log x y) :
    ∀ fuel u, InKeyHalves log u →
      unwindLeft ((x, y) :: log) fuel u = unwindLeft log fuel u := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro u hu
    have hne : y ≠ u := fun heq => hnb.1 (heq ▸ hu)
    simp only [unwindLeft, findPreimage_cons_of_ne log x y u hne]
    cases hfp : findPreimage log u with
    | none => rfl
    | some lr =>
      rcases lr with ⟨L, R⟩
      dsimp only
      cases maskOfTag L with
      | some mask => rfl
      | none =>
        have ⟨hL, _⟩ := findPreimage_mem_keyHalves hfp
        rw [ih L hL]

/-- If `unwindLeft log fuel u = some (mask, rt, absorbed, outs)`, then `rt` and every absorbed
digest lie in `keyHalves log`. -/
lemma unwindLeft_rt_inKeyHalves {log : QueryLog} :
    ∀ {fuel u mask rt absorbed outs},
      unwindLeft log fuel u = some (mask, rt, absorbed, outs) →
      InKeyHalves log rt ∧ ∀ d ∈ absorbed, InKeyHalves log d := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [unwindLeft] at h
  | succ fuel ih =>
    intro u mask rt absorbed outs h
    simp only [unwindLeft] at h
    cases hfp : findPreimage log u with
    | none => rw [hfp] at h; cases h
    | some lr =>
      rcases lr with ⟨L, R⟩
      rw [hfp] at h
      dsimp only at h
      have ⟨_, hR⟩ := findPreimage_mem_keyHalves hfp
      cases hm : maskOfTag L with
      | some m =>
        rw [hm] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl, _⟩
        exact ⟨hR, by simp⟩
      | none =>
        rw [hm] at h
        cases hu : unwindLeft log fuel L with
        | none => rw [hu] at h; cases h
        | some res =>
          rcases res with ⟨m', rt', abs', outs'⟩
          rw [hu] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          have ⟨hrt, habs⟩ := ih hu
          refine ⟨hrt, fun d hd => ?_⟩
          rw [List.mem_append] at hd
          rcases hd with h1 | h2
          · exact habs d h1
          · simp only [List.mem_singleton] at h2; exact h2 ▸ hR

/-- Exactness of `unwindLeft` on a single `combine` step when `LogStructGood log`. -/
lemma unwindLeft_step {log : QueryLog} (hg : LogStructGood log)
    {fuel : Nat} {L R u : Digest}
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hmem : (R ++ L, u) ∈ log)
    (hL_not_tag : ¬ IsDomainTag L)
    (hprev : unwindLeft log fuel L = some (mask, rt, absorbed, outs)) :
    unwindLeft log (fuel + 1) u = some (mask, rt, absorbed ++ [R], outs ++ [u]) := by
  have hnc := logStructGood_noCollision hg
  simp only [unwindLeft, findPreimage_eq_of_mem hnc hmem,
    maskOfTag_eq_none_of_not_domainTag hL_not_tag, hprev]

lemma unwindLeft_init {log : QueryLog} (hg : LogStructGood log)
    {fuel : Nat} {mask : Nat} (hm : mask < 65536) {rt st0 : Digest}
    (hmem : (rt ++ fsInitTag mask, st0) ∈ log) :
    unwindLeft log (fuel + 1) st0 = some (mask, rt, [], [st0]) := by
  have hnc := logStructGood_noCollision hg
  simp only [unwindLeft, findPreimage_eq_of_mem hnc hmem, maskOfTag_fsInitTag mask hm]

/-- Exactness of `unwindLeft` on `foldl (combine (cOfLog log))`. -/
def foldlInLog (log : QueryLog) : Digest → List Digest → Prop
  | _, [] => True
  | st, d :: rest => logCache log (d ++ st) ≠ none ∧ foldlInLog log (cOfLog log (d ++ st)) rest

lemma unwindLeft_foldl {log : QueryLog} (hg : LogStructGood log) :
    ∀ (ds : List Digest) (fuel : Nat) (st : Digest)
      (mask : Nat) (rt : Digest) (absorbed outs : List Digest),
      (∀ p ∈ log, ¬ IsDomainTag p.2) →
      (∃ x, (x, st) ∈ log) →
      unwindLeft log fuel st = some (mask, rt, absorbed, outs) →
      foldlInLog log st ds →
      ∃ outs', outs'.length = ds.length ∧
        unwindLeft log (fuel + ds.length) (ds.foldl (combine (cOfLog log)) st) =
          some (mask, rt, absorbed ++ ds, outs ++ outs') := by
  intro ds
  induction ds with
  | nil =>
    intro fuel st mask rt absorbed outs _ _ hu _
    exact ⟨[], rfl, by simpa using hu⟩
  | cons d rest ih =>
    intro fuel st mask rt absorbed outs hnotags ⟨xst, hstmem⟩ hu ⟨hdin, hrestin⟩
    cases hsome : logCache log (d ++ st) with
    | none => exact (hdin hsome).elim
    | some st0 =>
      let st' : Digest := st0
      have hsome' : logCache log (d ++ st) = some st' := hsome
      have hmem' : (d ++ st, st') ∈ log := mem_of_logCache_eq_some hsome'
      have hcomb : combine (cOfLog log) st d = st' := cOfLog_eq_of_logCache_eq_some hsome'
      have hst_not_tag : ¬ IsDomainTag st := hnotags (xst, st) hstmem
      have hu' : unwindLeft log (fuel + 1) st' =
          some (mask, rt, absorbed ++ [d], outs ++ [st']) :=
        unwindLeft_step hg hmem' hst_not_tag hu
      have hrestin' : foldlInLog log st' rest := hcomb ▸ hrestin
      obtain ⟨outs', hlen', hrec⟩ := ih (fuel + 1) st' mask rt (absorbed ++ [d]) (outs ++ [st'])
        hnotags ⟨d ++ st, hmem'⟩ hu' hrestin'
      refine ⟨st' :: outs', by simp [hlen'], ?_⟩
      simp only [List.foldl_cons, List.length_cons, hcomb]
      have hfuel : fuel + (rest.length + 1) = (fuel + 1) + rest.length := by omega
      rw [hfuel, hrec]
      simp [List.append_assoc]

/-- Increasing `fuel` preserves any `some` result of `unwindLeft`. -/
lemma unwindLeft_mono {log : QueryLog} :
    ∀ {f1 f2 : Nat} {u res}, f1 ≤ f2 → unwindLeft log f1 u = some res →
      unwindLeft log f2 u = some res := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ h; simp [unwindLeft] at h
  | succ f1 ih =>
    intro f2 u res hle h
    cases f2 with
    | zero => omega
    | succ f2 =>
      simp only [unwindLeft] at h ⊢
      cases hfp : findPreimage log u with
      | none => rw [hfp] at h; cases h
      | some lr =>
        rcases lr with ⟨L, R⟩
        rw [hfp] at h
        dsimp only at h ⊢
        cases hm : maskOfTag L with
        | some m => rw [hm] at h; exact h
        | none =>
          rw [hm] at h
          cases hu : unwindLeft log f1 L with
          | none => rw [hu] at h; cases h
          | some r =>
            rw [hu] at h
            rw [ih (by omega) hu]
            exact h

/-- `outs` returned by `unwindLeft` always has length `absorbed.length + 1` and ends with `u`. -/
lemma unwindLeft_outs_length {log : QueryLog} :
    ∀ {fuel u mask rt absorbed outs},
      unwindLeft log fuel u = some (mask, rt, absorbed, outs) →
      outs.length = absorbed.length + 1 ∧ outs.getLast? = some u := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [unwindLeft] at h
  | succ fuel ih =>
    intro u mask rt absorbed outs h
    simp only [unwindLeft] at h
    cases hfp : findPreimage log u with
    | none => rw [hfp] at h; cases h
    | some lr =>
      rcases lr with ⟨L, R⟩
      rw [hfp] at h
      dsimp only at h
      cases hm : maskOfTag L with
      | some m =>
        rw [hm] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, rfl, rfl⟩
        simp
      | none =>
        rw [hm] at h
        cases hu : unwindLeft log fuel L with
        | none => rw [hu] at h; cases h
        | some res =>
          rcases res with ⟨m', rt', abs', outs'⟩
          rw [hu] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, rfl, rfl⟩
          have ⟨hlen, _⟩ := ih hu
          refine ⟨by simp [hlen], ?_⟩
          simp

end CommitGolfCandidate.CanopyROMTrace
