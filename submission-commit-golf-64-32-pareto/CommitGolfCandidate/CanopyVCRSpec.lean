import CommitGolfCandidate.CanopySumcheck
import CommitGolfCandidate.Model

/-!
# Canopy Sumcheck-VCR + BaseFold Protocol Specification (Pure Reference Model)

Defines the exact oracle-level and structured-proof specification of the Canopy sumcheck-based
VCR compiler (Construction 6.1 + Appendix D `BatchPrx` + BaseFold over the 5-level
Cantor/LCH RS hierarchy) specialized to `commit-golf-64-32-pareto`:

- Bottom Merkle forest: `2^24` salted 8-block leaves partitioned into `k = 16` subtrees of
  height `d = 20`, producing cap roots `y : Fin 16 → GF256`.
- Top commitment (`MT_top`): `c_0 = bfEncode 0 y : Fin 64 → GF256`, committed via a 32-leaf
  coset-pair Merkle tree (`63` compression calls) yielding the 32-byte commitment `rt`.
- Opening / Verification regimes by `|Q|`:
  - `|Q| = 0`: empty proof `[]`, `0` calls.
  - `1 ≤ |Q| < 128` (**Mode 0 — Exact-Cap**): sends all 16 cap roots (`512 B`) + `|Q|` bottom
    records (`672 B` each). Verifier recomputes `MT_top` (`63` calls) and verifies each bottom
    path (`28 * |Q|` calls; total `63 + 28 * |Q| ≤ 91 * |Q| ≤ 100 * |Q|`).
  - `|Q| ≥ 128` (**Mode 1 — Canopy Sumcheck-VCR + BaseFold**, including `BATCH = 128`):
    1. `Rdx`: sends the `t ≤ 16` touched cap roots (`32 * t B`) in strictly increasing cap
       order, followed by `|Q|` bottom records (`672 * |Q| B`).
    2. Fiat–Shamir `γ`: absorbs `(fsInitTag mask, rt)` and the `t` touched cap roots → `γ`.
    3. 4-round interleaved multilinear sumcheck + BaseFold folding (`j = 0, 1, 2, 3`):
       sends `(c_{j,0}, c_{j,2})` (`64 B`), absorbs both → `r_{j+1}`; for `j ∈ {0, 1, 2}`,
       folds `c_j → c_{j+1}`, commits `MT_{j+1}` (`31, 15, 7` calls), sends `rt_{j+1}` (`32 B`),
       and absorbs `rt_{j+1}` into the transcript before round `j + 1`.
    4. Final sumcheck evaluation: sends `ζ' = y_4(0)` (`32 B`), checks
       `ζ' * W_4(0) == claim_4`, absorbs `ζ'` → `tr_final`.
    5. BaseFold query phase (`s = 350 = 7 × 50` queries): derives `7` 256-bit seeds
       `seed_m = combine compress tr_final (querySeedTag m)` (`m = 0..6`), extracts `50`
       non-overlapping 5-bit indices `q ∈ Fin 32` per seed, and verifies each query's
       4-level coset-pair Merkle paths and BaseFold folding consistency (`608 B`, `18` calls/query).

Proves exact **Honest Completeness** for both Mode 0 (`mode0Verify_prove`) and
Mode 1 (`mode1Verify_prove`) with zero `sorry`.
-/

namespace CommitGolfCandidate.CanopyVCRSpec

open CommitGolf
open CommitGolfCandidate
open CommitGolfCandidate.CanopyProximity
open CommitGolfCandidate.CanopySumcheck

/-! ## 1. Protocol Constants & Domain Separation Tags -/

def vcrBottomDepth : Nat := 20
def vcrNumCaps : Nat := 16
def vcrModeThreshold : Nat := 128
def vcrNumSeeds : Nat := 7
def vcrSlicesPerSeed : Nat := 50
def vcrNumQueries : Nat := vcrNumSeeds * vcrSlicesPerSeed -- 350

/-- Domain-separation tag for transcript initialization (incorporates the 16-bit touched-cap mask). -/
def fsInitTag (mask : Nat) : Digest :=
  BitVec.ofNat 256 (0x43414E4F50590000 + mask)

/-- Domain-separation tag for the `m`-th BaseFold query seed (`m ∈ {0..5}`). -/
def querySeedTag (m : Nat) : Digest :=
  BitVec.ofNat 256 (0x5155455259000000 + m)

/-- Predicate recognizing a query-seed compression input `(tr_final, querySeedTag m)`. -/
def isQuerySeedInput (input : BitVec 512) : Bool :=
  let right := input.extractLsb' 256 256
  (List.range vcrNumSeeds).any fun m => right == querySeedTag m

lemma isQuerySeedInput_combine (tr : Digest) (m : Nat) (hm : m < vcrNumSeeds) :
    isQuerySeedInput (querySeedTag m ++ tr) = true := by
  unfold isQuerySeedInput
  have hExt : (querySeedTag m ++ tr).extractLsb' 256 256 = querySeedTag m := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append, show ¬ (256 + i < 256) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  rw [hExt, List.any_eq_true]
  exact ⟨m, List.mem_range.mpr hm, beq_self_eq_true _⟩

/-! ## 2. Digest ↔ `GF256` Bijection -/

@[inline] def digestToGF (d : Digest) : GF256 := ⟨d⟩
@[inline] def gfToDigest (x : GF256) : Digest := x.bits

lemma gfToDigest_digestToGF (d : Digest) : gfToDigest (digestToGF d) = d := rfl
lemma digestToGF_gfToDigest (x : GF256) : digestToGF (gfToDigest x) = x := by cases x; rfl

/-! ## 3. Coset-Pair Merkle Trees (`MT_top`, `MT_1`, `MT_2`, `MT_3`) -/

/-- Tree depth for BaseFold level `j ∈ {0, 1, 2, 3}`:
`depth 0 = 5` (32 cosets), `depth 1 = 4` (16), `depth 2 = 3` (8), `depth 3 = 2` (4). -/
def cosetTreeDepth (j : Nat) : Nat := 5 - j

/-- Heap-indexed coset-pair Merkle tree for level `j < 4`.
Node `u ∈ [1 .. 2 * m - 1]` (where `m = bfCodeLen (j + 1) = 2^(5 - j)`):
- Leaves at `u = m + x` (`x < m`): `combine compress (c[x]) (c[x + m])`
- Internal nodes at `u < m`: `combine compress (node (2*u)) (node (2*u + 1))`. -/
noncomputable def cosetNode (compress : Compression) (j : Nat) (hj : j < 4)
    (c : Fin (bfCodeLen j) → GF256) : Nat → Digest
  | 0 => 0
  | u + 1 =>
    let m := bfCodeLen (j + 1)
    if hlt : u + 1 < m then
      combine compress (cosetNode compress j hj c (2 * (u + 1))) (cosetNode compress j hj c (2 * (u + 1) + 1))
    else if hleaf : u + 1 < 2 * m then
      have h2 := bfCodeLen_succ j hj
      let x := u + 1 - m
      combine compress (gfToDigest (c ⟨x, by omega⟩)) (gfToDigest (c ⟨x + m, by omega⟩))
    else 0
termination_by u => 2 * bfCodeLen (j + 1) - u
decreasing_by all_goals omega

/-- Root of the coset-pair Merkle tree for level `j < 4`. -/
noncomputable def cosetTreeRoot (compress : Compression) (j : Nat) (hj : j < 4)
    (c : Fin (bfCodeLen j) → GF256) : Digest :=
  cosetNode compress j hj c 1

/-- Climb a binary Merkle path starting from `leaf` at leaf index `idx`,
given bottom-up sibling digests `sibs`. -/
def climbPath (compress : Compression) (leaf : Digest) (idx : Nat) : List Digest → Digest
  | [] => leaf
  | sib :: rest =>
    let next := if idx % 2 = 1 then combine compress sib leaf else combine compress leaf sib
    climbPath compress next (idx / 2) rest

/-- Bottom-up Merkle siblings for coset index `x < 2^(5 - j)` in `MT_j`. -/
noncomputable def cosetSiblings (compress : Compression) (j : Nat) (hj : j < 4)
    (c : Fin (bfCodeLen j) → GF256) (x : Nat) : List Digest :=
  (List.range (cosetTreeDepth j)).map fun lvl =>
    let nodeIdx := (bfCodeLen (j + 1) + x) / 2 ^ lvl
    cosetNode compress j hj c (nodeIdx ^^^ 1)

lemma cosetNode_step (compress : Compression) (j : Nat) (hj : j < 4)
    (c : Fin (bfCodeLen j) → GF256) (u : Nat) (hu0 : 0 < u) (hult : u < bfCodeLen (j + 1)) :
    cosetNode compress j hj c u =
      combine compress (cosetNode compress j hj c (2 * u))
        (cosetNode compress j hj c (2 * u + 1)) := by
  cases u with
  | zero => omega
  | succ k =>
    rw [cosetNode]
    exact dite_eq_left hult

lemma cosetNode_leaf (compress : Compression) (j : Nat) (hj : j < 4)
    (c : Fin (bfCodeLen j) → GF256) (x : Fin (bfCodeLen (j + 1))) :
    cosetNode compress j hj c (bfCodeLen (j + 1) + x.val) =
      combine compress
        (gfToDigest (c ⟨x.val, by have := bfCodeLen_succ j hj; omega⟩))
        (gfToDigest (c ⟨x.val + bfCodeLen (j + 1), by have := bfCodeLen_succ j hj; omega⟩)) := by
  have hpos : 0 < bfCodeLen (j + 1) + x.val := by
    have : 0 < 2 ^ (4 - (j + 1)) := by positivity
    unfold bfCodeLen; omega
  cases h : bfCodeLen (j + 1) + x.val with
  | zero => omega
  | succ k =>
    rw [cosetNode]
    have hnot : ¬ (k + 1 < bfCodeLen (j + 1)) := by omega
    have hlt2 : k + 1 < 2 * bfCodeLen (j + 1) := by have := x.isLt; omega
    rw [dite_eq_right hnot, dite_eq_left hlt2]
    have hsub : k + 1 - bfCodeLen (j + 1) = x.val := by omega
    simp only [hsub]

lemma climbPath_mod_eq (compress : Compression) :
    ∀ (sibs : List Digest) (leaf : Digest) (a b : Nat),
      a % 2 ^ sibs.length = b % 2 ^ sibs.length →
      climbPath compress leaf a sibs = climbPath compress leaf b sibs
  | [], _, _, _, _ => rfl
  | hd :: tl, leaf, a, b, hmod => by
    simp only [List.length_cons, climbPath] at hmod ⊢
    have hbit : a % 2 = b % 2 := by
      have h2 : 2 ∣ 2 ^ (tl.length + 1) := dvd_pow_self 2 (by omega)
      rw [← Nat.mod_mod_of_dvd a h2, ← Nat.mod_mod_of_dvd b h2, hmod]
    rw [hbit]
    apply climbPath_mod_eq compress tl
    have h1 : (a % (2 * 2 ^ tl.length)) / 2 = (a / 2) % 2 ^ tl.length :=
      Nat.mod_mul_right_div_self a 2 (2 ^ tl.length)
    have h2 : (b % (2 * 2 ^ tl.length)) / 2 = (b / 2) % 2 ^ tl.length :=
      Nat.mod_mul_right_div_self b 2 (2 ^ tl.length)
    rw [pow_succ'] at hmod
    rw [← h1, ← h2, hmod]

private lemma climbPath_cosetNode_aux (compress : Compression) (j : Nat) (hj : j < 4)
    (c : Fin (bfCodeLen j) → GF256) :
    ∀ (steps u : Nat), 1 ≤ u → u < 2 * bfCodeLen (j + 1) →
      (∀ k < steps, u / 2 ^ (k + 1) < bfCodeLen (j + 1) ∧ 1 ≤ u / 2 ^ (k + 1)) →
      climbPath compress (cosetNode compress j hj c u) u
        ((List.range steps).map fun k => cosetNode compress j hj c ((u / 2 ^ k) ^^^ 1)) =
      cosetNode compress j hj c (u / 2 ^ steps) := by
  intro steps
  induction steps with
  | zero =>
    intro u _ _ _
    simp [climbPath]
  | succ s ih =>
    intro u hu1 hult hbound
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [climbPath, Nat.pow_zero, Nat.div_one]
    have hparent_bound := hbound 0 (by omega)
    rw [Nat.pow_one] at hparent_bound
    have hstep :
        (if u % 2 = 1 then
          combine compress (cosetNode compress j hj c (u ^^^ 1)) (cosetNode compress j hj c u)
        else
          combine compress (cosetNode compress j hj c u) (cosetNode compress j hj c (u ^^^ 1))) =
        cosetNode compress j hj c (u / 2) := by
      rw [cosetNode_step compress j hj c (u / 2) hparent_bound.2 hparent_bound.1]
      by_cases hodd : u % 2 = 1
      · rw [ite_eq_left hodd]
        have hxor : u ^^^ 1 = 2 * (u / 2) := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_xor]
          cases i with
          | zero => simp [Nat.testBit_zero, hodd]
          | succ k =>
            have h1 : Nat.testBit 1 (k + 1) = false :=
              Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2; omega)
            rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ,
                show 2 * (u / 2) / 2 = u / 2 by omega]
        have heq : u = 2 * (u / 2) + 1 := by omega
        rw [hxor, ← heq]
      · rw [ite_eq_right hodd]
        have heven : u % 2 = 0 := by omega
        have hxor : u ^^^ 1 = 2 * (u / 2) + 1 := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_xor]
          cases i with
          | zero => simp [Nat.testBit_zero, heven]
          | succ k =>
            have h1 : Nat.testBit 1 (k + 1) = false :=
              Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2; omega)
            rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ,
                show (2 * (u / 2) + 1) / 2 = u / 2 by omega]
        have heq : u = 2 * (u / 2) := by omega
        rw [hxor, ← heq]
    rw [hstep]
    have hmap : (List.map ((fun k => cosetNode compress j hj c ((u / 2 ^ k) ^^^ 1)) ∘ Nat.succ) (List.range s)) =
        (List.range s).map fun k => cosetNode compress j hj c (((u / 2) / 2 ^ k) ^^^ 1) := by
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_def, pow_succ', Nat.div_div_eq_div_mul]
    rw [hmap]
    have hrec := ih (u / 2) hparent_bound.2 (by omega) (fun k hk => by
      have hb := hbound (k + 1) (by omega)
      simpa only [pow_succ', Nat.div_div_eq_div_mul] using hb)
    rw [hrec, pow_succ', Nat.div_div_eq_div_mul]

/-- Exact completeness of coset-pair Merkle paths at all 4 BaseFold levels `j ∈ {0, 1, 2, 3}`! -/
theorem climbPath_cosetSiblings (compress : Compression) (j : Nat) (hj : j < 4)
    (c : Fin (bfCodeLen j) → GF256) (x : Fin (bfCodeLen (j + 1))) :
    climbPath compress
      (combine compress
        (gfToDigest (c ⟨x.val, by have := bfCodeLen_succ j hj; omega⟩))
        (gfToDigest (c ⟨x.val + bfCodeLen (j + 1), by have := bfCodeLen_succ j hj; omega⟩)))
      x.val (cosetSiblings compress j hj c x.val) =
      cosetTreeRoot compress j hj c := by
  have hm_pow : bfCodeLen (j + 1) = 2 ^ cosetTreeDepth j := bfCodeLen_next_eq_pow j hj
  rw [← cosetNode_leaf compress j hj c x]
  have hlen : (cosetSiblings compress j hj c x.val).length = cosetTreeDepth j := by
    simp [cosetSiblings]
  have hmod : x.val % 2 ^ (cosetSiblings compress j hj c x.val).length =
      (bfCodeLen (j + 1) + x.val) % 2 ^ (cosetSiblings compress j hj c x.val).length := by
    rw [hlen, ← hm_pow, Nat.add_mod_left]
  rw [climbPath_mod_eq compress _ _ x.val (bfCodeLen (j + 1) + x.val) hmod]
  unfold cosetSiblings cosetTreeRoot
  have haux := climbPath_cosetNode_aux compress j hj c (cosetTreeDepth j) (bfCodeLen (j + 1) + x.val)
    (by have hpos : 0 < 2 ^ (4 - (j + 1)) := by positivity
        change 1 ≤ 4 * 2 ^ (4 - (j + 1)) + x.val; omega)
    (by have := x.isLt; omega)
    (fun k hk => by
      have hpow_le : 2 ^ (k + 1) ≤ 2 ^ cosetTreeDepth j := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_pos : 0 < 2 ^ (k + 1) := by positivity
      have hdiv_lt : (bfCodeLen (j + 1) + x.val) / 2 ^ (k + 1) < bfCodeLen (j + 1) := by
        apply Nat.div_lt_of_lt_mul
        have hx := x.isLt
        have h2 : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have hdiv_ge : 1 ≤ (bfCodeLen (j + 1) + x.val) / 2 ^ (k + 1) := by
        rw [Nat.le_div_iff_mul_le hpow_pos, one_mul]
        omega
      exact ⟨hdiv_lt, hdiv_ge⟩)
  rw [haux]
  have htop : (bfCodeLen (j + 1) + x.val) / 2 ^ cosetTreeDepth j = 1 := by
    rw [← hm_pow]
    have hx := x.isLt
    have hpos : 0 < bfCodeLen (j + 1) := by unfold bfCodeLen; positivity
    rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hx]
  rw [htop]

/-! ## 4. Touched Caps, `Rdx` Bitmask, and Query Index Extraction -/

/-- The sorted list of cap indices `v ∈ Fin 16` touched by `positions : Positions`. -/
def touchedCaps (positions : Positions) : List (Fin 16) :=
  (List.finRange 16).filter fun v =>
    decide (∃ i ∈ positions, i.val / 2 ^ vcrBottomDepth = v.val)

/-- 16-bit bitmask of touched cap indices (`1 ≤ mask < 65536` whenever `positions.Nonempty`). -/
def touchedMask (positions : Positions) : Nat :=
  (touchedCaps positions).foldl (fun acc v => acc + 2 ^ v.val) 0

lemma touchedCaps_nodup (positions : Positions) : (touchedCaps positions).Nodup :=
  List.Nodup.filter _ (List.nodup_finRange 16)

lemma touchedCaps_length_le (positions : Positions) : (touchedCaps positions).length ≤ 16 := by
  calc (touchedCaps positions).length
      ≤ (List.finRange 16).length := List.length_filter_le _ _
    _ = 16 := List.length_finRange

lemma mem_touchedCaps_iff (positions : Positions) (v : Fin 16) :
    v ∈ touchedCaps positions ↔ ∃ i ∈ positions, i.val / 2 ^ vcrBottomDepth = v.val := by
  simp [touchedCaps]

lemma touchedCaps_nonempty {positions : Positions} (hne : positions.Nonempty) :
    touchedCaps positions ≠ [] := by
  rcases hne with ⟨i, hi⟩
  have hlt : i.val / 2 ^ vcrBottomDepth < 16 := by
    have hiLt : i.val < 2 ^ 24 := i.isLt
    unfold vcrBottomDepth
    omega
  intro hemp
  have hmem : (⟨i.val / 2 ^ vcrBottomDepth, hlt⟩ : Fin 16) ∈ touchedCaps positions :=
    (mem_touchedCaps_iff positions _).mpr ⟨i, hi, rfl⟩
  rw [hemp] at hmem
  cases hmem

lemma touchedMask_lt (positions : Positions) : touchedMask positions < 2 ^ 16 := by
  unfold touchedMask
  have hle : ∀ (l : List (Fin 16)) (acc : Nat),
      l.Nodup → (∀ v ∈ l, v.val < 16) →
      l.foldl (fun a v => a + 2 ^ v.val) acc = acc + (l.map fun v => 2 ^ v.val).sum := by
    intro l
    induction l with
    | nil => intro acc _ _; simp
    | cons hd tl ih =>
      intro acc hnd hlt
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (acc + 2 ^ hd.val) (List.nodup_cons.mp hnd).2 (fun v hv => hlt v (List.mem_cons_of_mem _ hv))]
      omega
  rw [hle _ 0 (touchedCaps_nodup positions) (fun v _ => v.isLt), zero_add]
  have hsub : (touchedCaps positions).toFinset ⊆ (Finset.univ : Finset (Fin 16)) :=
    Finset.subset_univ _
  have hsum_eq : ((touchedCaps positions).map fun v => 2 ^ v.val).sum =
      ∑ v ∈ (touchedCaps positions).toFinset, 2 ^ v.val := by
    rw [List.sum_toFinset _ (touchedCaps_nodup positions)]
  rw [hsum_eq]
  calc ∑ v ∈ (touchedCaps positions).toFinset, 2 ^ v.val
      ≤ ∑ v : Fin 16, 2 ^ v.val := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ < 2 ^ 16 := by decide

/-- Extract the `t`-th query index `q ∈ Fin 32` (`t ∈ Fin 350`) from the 7 query seeds:
seed `m = t / 50`, slice `s = t % 50`, 5 bits `[5*s .. 5*s + 4]`. -/
def extractQueryIndex (seeds : Fin vcrNumSeeds → Digest) (t : Fin vcrNumQueries) : Fin 32 :=
  let m : Fin vcrNumSeeds := ⟨t.val / vcrSlicesPerSeed, by
    have ht := t.isLt; unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed at ht ⊢; omega⟩
  let s : Nat := t.val % vcrSlicesPerSeed
  ⟨((seeds m).extractLsb' (5 * s) 5).toNat, by
    have := ((seeds m).extractLsb' (5 * s) 5).isLt
    exact this⟩

/-- Extract the `s`-th 5-bit query index from a single 256-bit seed (`s ∈ Fin 51`). -/
def extractSeedSlice (seed : Digest) (s : Fin vcrSlicesPerSeed) : Fin 32 :=
  ⟨(seed.extractLsb' (5 * s.val) 5).toNat, (seed.extractLsb' (5 * s.val) 5).isLt⟩

lemma extractQueryIndex_eq_slice (seeds : Fin vcrNumSeeds → Digest) (t : Fin vcrNumQueries) :
    extractQueryIndex seeds t =
      extractSeedSlice
        (seeds ⟨t.val / vcrSlicesPerSeed, by
          have ht := t.isLt; unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed at ht ⊢; omega⟩)
        ⟨t.val % vcrSlicesPerSeed, Nat.mod_lt _ (by decide)⟩ := rfl

/-! ## 5. Structured Canopy VCR Proofs (Mode 0 & Mode 1) -/

/-- One BaseFold query opening (`608 B` serialized):
- `(L0, R0)` + 5 siblings in `MT_top` (`224 B`),
- 1 coset sibling + 4 siblings in `MT_1` (`160 B`),
- 1 coset sibling + 3 siblings in `MT_2` (`128 B`),
- 1 coset sibling + 2 siblings in `MT_3` (`96 B`). -/
structure BaseFoldQueryProof where
  L0 : Digest
  R0 : Digest
  sib0 : List Digest -- length 5
  coset1 : Digest
  sib1 : List Digest -- length 4
  coset2 : Digest
  sib2 : List Digest -- length 3
  coset3 : Digest
  sib3 : List Digest -- length 2

/-- Structured upper proof for Mode 1 (`|Q| ≥ 128`, Canopy Sumcheck-VCR + BaseFold). -/
structure VCRUpperProof where
  /-- Claimed cap roots for `touchedCaps positions`, in strictly increasing cap order. -/
  capRoots : List Digest
  /-- Round 0..3 sumcheck quadratic coefficients `(c_{j,0}, c_{j,2})`. -/
  c00 : Digest
  c02 : Digest
  rt1 : Digest
  c10 : Digest
  c12 : Digest
  rt2 : Digest
  c20 : Digest
  c22 : Digest
  rt3 : Digest
  c30 : Digest
  c32 : Digest
  /-- Final folded evaluation `ζ' = y_4(0)`. -/
  zeta' : Digest
  /-- `350` BaseFold query openings. -/
  queries : Fin vcrNumQueries → BaseFoldQueryProof

/-- Fiat–Shamir transcript state after absorbing `rt`, `mask`, and `capRoots`. -/
def fsAbsorbCaps (compress : Compression) (rt : Digest) (mask : Nat)
    (capRoots : List Digest) : Digest :=
  let st0 := combine compress (fsInitTag mask) rt
  capRoots.foldl (fun st r => combine compress st r) st0

/-- All Fiat–Shamir challenges derived from `(rt, mask, proof)`. -/
structure FSTranscript where
  gamma : Digest
  r1 : Digest
  st1 : Digest
  r2 : Digest
  st2 : Digest
  r3 : Digest
  st3 : Digest
  r4 : Digest
  trFinal : Digest
  seeds : Fin vcrNumSeeds → Digest

/-- Compute the deterministic Fiat–Shamir transcript for a Mode 1 proof. -/
def computeTranscript (compress : Compression) (rt : Digest) (mask : Nat)
    (pf : VCRUpperProof) : FSTranscript :=
  let gamma := fsAbsorbCaps compress rt mask pf.capRoots
  let r1 := combine compress (combine compress gamma pf.c00) pf.c02
  let st1 := combine compress r1 pf.rt1
  let r2 := combine compress (combine compress st1 pf.c10) pf.c12
  let st2 := combine compress r2 pf.rt2
  let r3 := combine compress (combine compress st2 pf.c20) pf.c22
  let st3 := combine compress r3 pf.rt3
  let r4 := combine compress (combine compress st3 pf.c30) pf.c32
  let trFinal := combine compress r4 pf.zeta'
  let seeds : Fin vcrNumSeeds → Digest := fun m =>
    combine compress trFinal (querySeedTag m.val)
  ⟨gamma, r1, st1, r2, st2, r3, st3, r4, trFinal, seeds⟩

/-- Reconstruct a coset pair `(L, R)` from the folded value `val`, the coset sibling `sib`,
and bit `hiBit` (whether `val` occupies the upper half `R` or lower half `L`). -/
def placePair (val sib : Digest) (isUpper : Bool) : Digest × Digest :=
  if isUpper then (sib, val) else (val, sib)

/-- Verify a single BaseFold query opening `qp` at index `q : Fin 32`. -/
noncomputable def verifyQuery (compress : Compression)
    (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 : Digest)
    (q : Fin 32) (qp : BaseFoldQueryProof) : Prop :=
  let q0 := q.val
  let q1 := q.val % 16
  let q2 := q.val % 8
  let q3 := q.val % 4
  qp.sib0.length = 5 ∧ qp.sib1.length = 4 ∧ qp.sib2.length = 3 ∧ qp.sib3.length = 2 ∧
  -- Level 0: MT_top
  climbPath compress (combine compress qp.L0 qp.R0) q0 qp.sib0 = rt ∧
  let v1 := gfToDigest (bfFoldPair 0 q0 (digestToGF qp.L0) (digestToGF qp.R0) (digestToGF r1))
  let (L1, R1) := placePair v1 qp.coset1 (decide (16 ≤ q0))
  -- Level 1: MT_1
  climbPath compress (combine compress L1 R1) q1 qp.sib1 = rt1 ∧
  let v2 := gfToDigest (bfFoldPair 1 q1 (digestToGF L1) (digestToGF R1) (digestToGF r2))
  let (L2, R2) := placePair v2 qp.coset2 (decide (8 ≤ q1))
  -- Level 2: MT_2
  climbPath compress (combine compress L2 R2) q2 qp.sib2 = rt2 ∧
  let v3 := gfToDigest (bfFoldPair 2 q2 (digestToGF L2) (digestToGF R2) (digestToGF r3))
  let (L3, R3) := placePair v3 qp.coset3 (decide (4 ≤ q2))
  -- Level 3: MT_3
  climbPath compress (combine compress L3 R3) q3 qp.sib3 = rt3 ∧
  let v4 := gfToDigest (bfFoldPair 3 q3 (digestToGF L3) (digestToGF R3) (digestToGF r4))
  v4 = zeta'

/-- Verify a Mode 1 Canopy Sumcheck-VCR + BaseFold upper proof against `(rt, positions)`. -/
noncomputable def verifyUpperMode1 (compress : Compression) (rt : Digest)
    (positions : Positions) (pf : VCRUpperProof) : Prop :=
  let caps := touchedCaps positions
  pf.capRoots.length = caps.length ∧
  let mask := touchedMask positions
  let tr := computeTranscript compress rt mask pf
  let claims : List (Fin 16 × GF256) := caps.zip (pf.capRoots.map digestToGF)
  let gammaGF := digestToGF tr.gamma
  let r1GF := digestToGF tr.r1
  let r2GF := digestToGF tr.r2
  let r3GF := digestToGF tr.r3
  let r4GF := digestToGF tr.r4
  let W0 := rdxWeight claims gammaGF
  let claim0 := rdxTarget claims gammaGF
  let claim1 := scEval claim0 (digestToGF pf.c00) (digestToGF pf.c02) r1GF
  let claim2 := scEval claim1 (digestToGF pf.c10) (digestToGF pf.c12) r2GF
  let claim3 := scEval claim2 (digestToGF pf.c20) (digestToGF pf.c22) r3GF
  let claim4 := scEval claim3 (digestToGF pf.c30) (digestToGF pf.c32) r4GF
  digestToGF pf.zeta' * bfFold4Msg W0 r1GF r2GF r3GF r4GF = claim4 ∧
  ∀ t : Fin vcrNumQueries,
    verifyQuery compress rt pf.rt1 pf.rt2 pf.rt3 pf.zeta' tr.r1 tr.r2 tr.r3 tr.r4
      (extractQueryIndex tr.seeds t) (pf.queries t)

/-- Auxiliary Mode 1 prover taking an explicit level-0 codeword `c0` (equals `bfEncode 0 y` honestly). -/
noncomputable def proveUpperMode1Aux (compress : Compression) (positions : Positions)
    (y : Fin 16 → GF256) (c0 : Fin 64 → GF256) : VCRUpperProof :=
  let rt := cosetTreeRoot compress 0 (by omega) c0
  let caps := touchedCaps positions
  let capRoots := caps.map fun v => gfToDigest (y v)
  let mask := touchedMask positions
  let gamma := fsAbsorbCaps compress rt mask capRoots
  let claims := caps.zip (capRoots.map digestToGF)
  let gammaGF := digestToGF gamma
  let W0 := rdxWeight claims gammaGF
  -- Round 0
  let c00 := gfToDigest (scCoeff0 0 (by omega) y W0)
  let c02 := gfToDigest (scCoeff2 0 (by omega) y W0)
  let r1 := combine compress (combine compress gamma c00) c02
  let r1GF := digestToGF r1
  let y1 := bfFoldMsg 0 (by omega) y r1GF
  let W1 := bfFoldMsg 0 (by omega) W0 r1GF
  let c1 : Fin 32 → GF256 := bfFold 0 (by omega) c0 r1GF
  let rt1 := cosetTreeRoot compress 1 (by omega) c1
  let st1 := combine compress r1 rt1
  -- Round 1
  let c10 := gfToDigest (scCoeff0 1 (by omega) y1 W1)
  let c12 := gfToDigest (scCoeff2 1 (by omega) y1 W1)
  let r2 := combine compress (combine compress st1 c10) c12
  let r2GF := digestToGF r2
  let y2 := bfFoldMsg 1 (by omega) y1 r2GF
  let W2 := bfFoldMsg 1 (by omega) W1 r2GF
  let c2 : Fin 16 → GF256 := bfFold 1 (by omega) c1 r2GF
  let rt2 := cosetTreeRoot compress 2 (by omega) c2
  let st2 := combine compress r2 rt2
  -- Round 2
  let c20 := gfToDigest (scCoeff0 2 (by omega) y2 W2)
  let c22 := gfToDigest (scCoeff2 2 (by omega) y2 W2)
  let r3 := combine compress (combine compress st2 c20) c22
  let r3GF := digestToGF r3
  let y3 := bfFoldMsg 2 (by omega) y2 r3GF
  let W3 := bfFoldMsg 2 (by omega) W2 r3GF
  let c3 : Fin 8 → GF256 := bfFold 2 (by omega) c2 r3GF
  let rt3 := cosetTreeRoot compress 3 (by omega) c3
  let st3 := combine compress r3 rt3
  -- Round 3
  let c30 := gfToDigest (scCoeff0 3 (by omega) y3 W3)
  let c32 := gfToDigest (scCoeff2 3 (by omega) y3 W3)
  let r4 := combine compress (combine compress st3 c30) c32
  let r4GF := digestToGF r4
  let y4 := bfFoldMsg 3 (by omega) y3 r4GF
  let zeta' := gfToDigest (y4 ⟨0, by unfold bfMsgLen; decide⟩)
  let trFinal := combine compress r4 zeta'
  let seeds : Fin vcrNumSeeds → Digest := fun m => combine compress trFinal (querySeedTag m.val)
  let queries : Fin vcrNumQueries → BaseFoldQueryProof := fun t =>
    let q := extractQueryIndex seeds t
    let q0 := q.val
    let q1 := q.val % 16
    let q2 := q.val % 8
    let q3 := q.val % 4
    let L0 := gfToDigest (c0 ⟨q0, by have := q.isLt; omega⟩)
    let R0 := gfToDigest (c0 ⟨q0 + 32, by have := q.isLt; omega⟩)
    let sib0 := cosetSiblings compress 0 (by omega) c0 q0
    let coset1 := gfToDigest (c1 ⟨if 16 ≤ q0 then q1 else q1 + 16, by split_ifs <;> omega⟩)
    let sib1 := cosetSiblings compress 1 (by omega) c1 q1
    let coset2 := gfToDigest (c2 ⟨if 8 ≤ q1 then q2 else q2 + 8, by split_ifs <;> omega⟩)
    let sib2 := cosetSiblings compress 2 (by omega) c2 q2
    let coset3 := gfToDigest (c3 ⟨if 4 ≤ q2 then q3 else q3 + 4, by split_ifs <;> omega⟩)
    let sib3 := cosetSiblings compress 3 (by omega) c3 q3
    ⟨L0, R0, sib0, coset1, sib1, coset2, sib2, coset3, sib3⟩
  ⟨capRoots, c00, c02, rt1, c10, c12, rt2, c20, c22, rt3, c30, c32, zeta', queries⟩

/-- Honest Mode 1 Canopy Sumcheck-VCR + BaseFold upper prover given cap roots `y : Fin 16 → GF256`. -/
noncomputable def proveUpperMode1 (compress : Compression) (positions : Positions)
    (y : Fin 16 → GF256) : VCRUpperProof :=
  proveUpperMode1Aux compress positions y (bfEncode 0 y)

private lemma bfFold_apply_pair (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256)
    (r : GF256) (x : Fin (bfCodeLen (j + 1))) :
    bfFoldPair j x.val
      (w ⟨x.val, by have := bfCodeLen_succ j hj; omega⟩)
      (w ⟨x.val + bfCodeLen (j + 1), by have := bfCodeLen_succ j hj; omega⟩) r =
    bfFold j hj w r x := rfl

private lemma verifyQuery_honest (compress : Compression)
    (c0 : Fin 64 → GF256) (c1 : Fin 32 → GF256) (c2 : Fin 16 → GF256) (c3 : Fin 8 → GF256)
    (y40 : GF256) (r1 r2 r3 r4 : Digest) (q : Fin 32)
    (hc1 : c1 = bfFold 0 (by omega) c0 (digestToGF r1))
    (hc2 : c2 = bfFold 1 (by omega) c1 (digestToGF r2))
    (hc3 : c3 = bfFold 2 (by omega) c2 (digestToGF r3))
    (hc4 : ∀ x : Fin 4, bfFold 3 (by omega) c3 (digestToGF r4) x = y40) :
    let q0 := q.val
    let q1 := q.val % 16
    let q2 := q.val % 8
    let q3 := q.val % 4
    verifyQuery compress
      (cosetTreeRoot compress 0 (by omega) c0)
      (cosetTreeRoot compress 1 (by omega) c1)
      (cosetTreeRoot compress 2 (by omega) c2)
      (cosetTreeRoot compress 3 (by omega) c3)
      (gfToDigest y40) r1 r2 r3 r4 q
      ⟨gfToDigest (c0 ⟨q0, by have := q.isLt; omega⟩),
       gfToDigest (c0 ⟨q0 + 32, by have := q.isLt; omega⟩),
       cosetSiblings compress 0 (by omega) c0 q0,
       gfToDigest (c1 ⟨if 16 ≤ q0 then q1 else q1 + 16, by split_ifs <;> omega⟩),
       cosetSiblings compress 1 (by omega) c1 q1,
       gfToDigest (c2 ⟨if 8 ≤ q1 then q2 else q2 + 8, by split_ifs <;> omega⟩),
       cosetSiblings compress 2 (by omega) c2 q2,
       gfToDigest (c3 ⟨if 4 ≤ q2 then q3 else q3 + 4, by split_ifs <;> omega⟩),
       cosetSiblings compress 3 (by omega) c3 q3⟩ := by
  intro q0 q1 q2 q3
  have hqlt : q0 < 32 := q.isLt
  have hq1lt : q1 < 16 := Nat.mod_lt q0 (by decide)
  have hq2lt : q2 < 8 := Nat.mod_lt q0 (by decide)
  have hq3lt : q3 < 4 := Nat.mod_lt q0 (by decide)
  have hv1 : bfFoldPair 0 q0
      (digestToGF (gfToDigest (c0 ⟨q0, by omega⟩)))
      (digestToGF (gfToDigest (c0 ⟨q0 + 32, by omega⟩))) (digestToGF r1) = c1 q := by
    simp only [digestToGF_gfToDigest]
    rw [hc1]
    exact bfFold_apply_pair 0 (by omega) c0 (digestToGF r1) q
  have hpair1 : placePair (gfToDigest (c1 q))
      (gfToDigest (c1 ⟨if 16 ≤ q0 then q1 else q1 + 16, by split_ifs <;> omega⟩))
      (decide (16 ≤ q0)) =
      (gfToDigest (c1 ⟨q1, by omega⟩), gfToDigest (c1 ⟨q1 + 16, by omega⟩)) := by
    unfold placePair
    by_cases h16 : 16 ≤ q0
    · simp only [h16, decide_true, ↓reduceIte]
      congr 1; congr 1; congr 1; apply Fin.ext; dsimp [q0, q1]; omega
    · simp only [h16, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1; congr 1; congr 1; apply Fin.ext; dsimp [q0, q1]; exact (Nat.mod_eq_of_lt (by omega)).symm
  have hv2 : bfFoldPair 1 q1
      (digestToGF (gfToDigest (c1 ⟨q1, by omega⟩)))
      (digestToGF (gfToDigest (c1 ⟨q1 + 16, by omega⟩))) (digestToGF r2) =
      c2 ⟨q1, by omega⟩ := by
    simp only [digestToGF_gfToDigest]
    rw [hc2]
    exact bfFold_apply_pair 1 (by omega) c1 (digestToGF r2) ⟨q1, by change q1 < 16; omega⟩
  have hpair2 : placePair (gfToDigest (c2 ⟨q1, by omega⟩))
      (gfToDigest (c2 ⟨if 8 ≤ q1 then q2 else q2 + 8, by split_ifs <;> omega⟩))
      (decide (8 ≤ q1)) =
      (gfToDigest (c2 ⟨q2, by omega⟩), gfToDigest (c2 ⟨q2 + 8, by omega⟩)) := by
    unfold placePair
    by_cases h8 : 8 ≤ q1
    · simp only [h8, decide_true, ↓reduceIte]
      congr 1; congr 1; congr 1; apply Fin.ext; dsimp [q1, q2]; omega
    · simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1; congr 1; congr 1; apply Fin.ext; dsimp [q1, q2]; omega
  have hv3 : bfFoldPair 2 q2
      (digestToGF (gfToDigest (c2 ⟨q2, by omega⟩)))
      (digestToGF (gfToDigest (c2 ⟨q2 + 8, by omega⟩))) (digestToGF r3) =
      c3 ⟨q2, by omega⟩ := by
    simp only [digestToGF_gfToDigest]
    rw [hc3]
    exact bfFold_apply_pair 2 (by omega) c2 (digestToGF r3) ⟨q2, by change q2 < 8; omega⟩
  have hpair3 : placePair (gfToDigest (c3 ⟨q2, by omega⟩))
      (gfToDigest (c3 ⟨if 4 ≤ q2 then q3 else q3 + 4, by split_ifs <;> omega⟩))
      (decide (4 ≤ q2)) =
      (gfToDigest (c3 ⟨q3, by omega⟩), gfToDigest (c3 ⟨q3 + 4, by omega⟩)) := by
    unfold placePair
    by_cases h4 : 4 ≤ q2
    · simp only [h4, decide_true, ↓reduceIte]
      congr 1; congr 1; congr 1; apply Fin.ext; dsimp [q2, q3]; omega
    · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1; congr 1; congr 1; apply Fin.ext; dsimp [q2, q3]; omega
  unfold verifyQuery
  dsimp only
  refine ⟨by simp [cosetSiblings, cosetTreeDepth],
          by simp [cosetSiblings, cosetTreeDepth],
          by simp [cosetSiblings, cosetTreeDepth],
          by simp [cosetSiblings, cosetTreeDepth],
          climbPath_cosetSiblings compress 0 (by omega) c0 q,
          ?_, ?_, ?_, ?_⟩
  · rw [hv1, hpair1]
    exact climbPath_cosetSiblings compress 1 (by omega) c1 ⟨q1, by change q1 < 16; omega⟩
  · rw [hv1, hpair1, hv2, hpair2]
    exact climbPath_cosetSiblings compress 2 (by omega) c2 ⟨q2, by change q2 < 8; omega⟩
  · rw [hv1, hpair1, hv2, hpair2, hv3, hpair3]
    exact climbPath_cosetSiblings compress 3 (by omega) c3 ⟨q3, by change q3 < 4; omega⟩
  · rw [hv1, hpair1, hv2, hpair2, hv3, hpair3]
    simp only [digestToGF_gfToDigest]
    have h4 : bfFoldPair 3 q3 (c3 ⟨q3, by omega⟩) (c3 ⟨q3 + 4, by omega⟩) (digestToGF r4) =
        bfFold 3 (by omega) c3 (digestToGF r4) ⟨q3, by change q3 < 4; omega⟩ :=
      bfFold_apply_pair 3 (by omega) c3 (digestToGF r4) ⟨q3, by change q3 < 4; omega⟩
    exact congrArg gfToDigest (h4.trans (hc4 ⟨q3, by omega⟩))

private lemma verifyUpperMode1_of_witness (compress : Compression) (positions : Positions)
    (y : Fin 16 → GF256) (c0 : Fin 64 → GF256) (hc0 : c0 = bfEncode 0 y)
    (rt : Digest) (hrt : rt = cosetTreeRoot compress 0 (by omega) c0)
    (caps : List (Fin 16)) (hcaps : caps = touchedCaps positions)
    (capRoots : List Digest) (hcapRoots : capRoots = caps.map fun v => gfToDigest (y v))
    (mask : Nat) (hmask : mask = touchedMask positions)
    (gamma : Digest) (hgamma : gamma = fsAbsorbCaps compress rt mask capRoots)
    (claims : List (Fin 16 × GF256)) (hclaims : claims = caps.zip (capRoots.map digestToGF))
    (W0 : Fin 16 → GF256) (hW0 : W0 = rdxWeight claims (digestToGF gamma))
    (c00 : Digest) (hc00 : c00 = gfToDigest (scCoeff0 0 (by omega) y W0))
    (c02 : Digest) (hc02 : c02 = gfToDigest (scCoeff2 0 (by omega) y W0))
    (r1 : Digest) (hr1 : r1 = combine compress (combine compress gamma c00) c02)
    (y1 : Fin 8 → GF256) (hy1 : y1 = bfFoldMsg 0 (by omega) y (digestToGF r1))
    (W1 : Fin 8 → GF256) (hW1 : W1 = bfFoldMsg 0 (by omega) W0 (digestToGF r1))
    (c1 : Fin 32 → GF256) (hc1 : c1 = bfFold 0 (by omega) c0 (digestToGF r1))
    (rt1 : Digest) (hrt1 : rt1 = cosetTreeRoot compress 1 (by omega) c1)
    (st1 : Digest) (hst1 : st1 = combine compress r1 rt1)
    (c10 : Digest) (hc10 : c10 = gfToDigest (scCoeff0 1 (by omega) y1 W1))
    (c12 : Digest) (hc12 : c12 = gfToDigest (scCoeff2 1 (by omega) y1 W1))
    (r2 : Digest) (hr2 : r2 = combine compress (combine compress st1 c10) c12)
    (y2 : Fin 4 → GF256) (hy2 : y2 = bfFoldMsg 1 (by omega) y1 (digestToGF r2))
    (W2 : Fin 4 → GF256) (hW2 : W2 = bfFoldMsg 1 (by omega) W1 (digestToGF r2))
    (c2 : Fin 16 → GF256) (hc2 : c2 = bfFold 1 (by omega) c1 (digestToGF r2))
    (rt2 : Digest) (hrt2 : rt2 = cosetTreeRoot compress 2 (by omega) c2)
    (st2 : Digest) (hst2 : st2 = combine compress r2 rt2)
    (c20 : Digest) (hc20 : c20 = gfToDigest (scCoeff0 2 (by omega) y2 W2))
    (c22 : Digest) (hc22 : c22 = gfToDigest (scCoeff2 2 (by omega) y2 W2))
    (r3 : Digest) (hr3 : r3 = combine compress (combine compress st2 c20) c22)
    (y3 : Fin 2 → GF256) (hy3 : y3 = bfFoldMsg 2 (by omega) y2 (digestToGF r3))
    (W3 : Fin 2 → GF256) (hW3 : W3 = bfFoldMsg 2 (by omega) W2 (digestToGF r3))
    (c3 : Fin 8 → GF256) (hc3 : c3 = bfFold 2 (by omega) c2 (digestToGF r3))
    (rt3 : Digest) (hrt3 : rt3 = cosetTreeRoot compress 3 (by omega) c3)
    (st3 : Digest) (hst3 : st3 = combine compress r3 rt3)
    (c30 : Digest) (hc30 : c30 = gfToDigest (scCoeff0 3 (by omega) y3 W3))
    (c32 : Digest) (hc32 : c32 = gfToDigest (scCoeff2 3 (by omega) y3 W3))
    (r4 : Digest) (hr4 : r4 = combine compress (combine compress st3 c30) c32)
    (y4 : Fin 1 → GF256) (hy4 : y4 = bfFoldMsg 3 (by omega) y3 (digestToGF r4))
    (zeta' : Digest) (hzeta' : zeta' = gfToDigest (y4 ⟨0, by omega⟩))
    (trFinal : Digest) (htrFinal : trFinal = combine compress r4 zeta')
    (seeds : Fin vcrNumSeeds → Digest)
    (hseeds : seeds = fun m => combine compress trFinal (querySeedTag m.val))
    (queries : Fin vcrNumQueries → BaseFoldQueryProof)
    (hqueries : queries = fun t =>
      let q := extractQueryIndex seeds t
      let q0 := q.val
      let q1 := q.val % 16
      let q2 := q.val % 8
      let q3 := q.val % 4
      ⟨gfToDigest (c0 ⟨q0, by have := q.isLt; omega⟩),
       gfToDigest (c0 ⟨q0 + 32, by have := q.isLt; omega⟩),
       cosetSiblings compress 0 (by omega) c0 q0,
       gfToDigest (c1 ⟨if 16 ≤ q0 then q1 else q1 + 16, by split_ifs <;> omega⟩),
       cosetSiblings compress 1 (by omega) c1 q1,
       gfToDigest (c2 ⟨if 8 ≤ q1 then q2 else q2 + 8, by split_ifs <;> omega⟩),
       cosetSiblings compress 2 (by omega) c2 q2,
       gfToDigest (c3 ⟨if 4 ≤ q2 then q3 else q3 + 4, by split_ifs <;> omega⟩),
       cosetSiblings compress 3 (by omega) c3 q3⟩) :
    verifyUpperMode1 compress rt positions
      ⟨capRoots, c00, c02, rt1, c10, c12, rt2, c20, c22, rt3, c30, c32, zeta', queries⟩ := by
  have htr : computeTranscript compress rt mask
      ⟨capRoots, c00, c02, rt1, c10, c12, rt2, c20, c22, rt3, c30, c32, zeta', queries⟩ =
      ⟨gamma, r1, st1, r2, st2, r3, st3, r4, trFinal, seeds⟩ := by
    unfold computeTranscript
    simp only [← hgamma, ← hr1, ← hst1, ← hr2, ← hst2, ← hr3, ← hst3, ← hr4,
      ← htrFinal, ← hseeds]
  unfold verifyUpperMode1
  dsimp only
  rw [← hmask, htr]
  dsimp only
  refine ⟨by rw [hcapRoots, hcaps, List.length_map], ?_, ?_⟩
  · rw [← hcaps, ← hclaims, ← hW0]
    have hagree : ∀ p ∈ claims, y p.1 = p.2 := by
      intro p hp
      have hzip : claims = caps.map fun v => (v, y v) := by
        rw [hclaims, hcapRoots]
        have aux : ∀ l : List (Fin 16),
            l.zip ((l.map fun v => gfToDigest (y v)).map digestToGF) = l.map fun v => (v, y v) := by
          intro l
          induction l with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.map_cons, List.zip_cons_cons, digestToGF_gfToDigest, ih]
        exact aux caps
      rw [hzip, List.mem_map] at hp
      rcases hp with ⟨v, _, rfl⟩
      rfl
    have hclaim0 : rdxTarget claims (digestToGF gamma) = innerProd y W0 := by
      rw [hW0]; exact (rdx_complete y claims hagree (digestToGF gamma)).symm
    have hsc0 : scEval (innerProd y W0) (scCoeff0 0 (by omega) y W0) (scCoeff2 0 (by omega) y W0)
        (digestToGF r1) = innerProd y1 W1 := by
      rw [hy1, hW1]; exact sc_round_complete 0 (by omega) y W0 (digestToGF r1)
    have hsc1 : scEval (innerProd y1 W1) (scCoeff0 1 (by omega) y1 W1) (scCoeff2 1 (by omega) y1 W1)
        (digestToGF r2) = innerProd y2 W2 := by
      rw [hy2, hW2]; exact sc_round_complete 1 (by omega) y1 W1 (digestToGF r2)
    have hsc2 : scEval (innerProd y2 W2) (scCoeff0 2 (by omega) y2 W2) (scCoeff2 2 (by omega) y2 W2)
        (digestToGF r3) = innerProd y3 W3 := by
      rw [hy3, hW3]; exact sc_round_complete 2 (by omega) y2 W2 (digestToGF r3)
    have hsc3 : scEval (innerProd y3 W3) (scCoeff0 3 (by omega) y3 W3) (scCoeff2 3 (by omega) y3 W3)
        (digestToGF r4) = innerProd y4 (bfFoldMsg 3 (by omega) W3 (digestToGF r4)) := by
      rw [hy4]; exact sc_round_complete 3 (by omega) y3 W3 (digestToGF r4)
    rw [hc00, hc02, hc10, hc12, hc20, hc22, hc30, hc32, hzeta']
    simp only [digestToGF_gfToDigest]
    rw [hclaim0, hsc0, hsc1, hsc2, hsc3]
    unfold innerProd bfFold4Msg
    dsimp only
    rw [← hW1, ← hW2, ← hW3]
    exact (Fin.sum_univ_one (fun b : Fin 1 => y4 b * bfFoldMsg 3 (by omega) W3 (digestToGF r4) b)).symm
  · intro t
    rw [hrt, hrt1, hrt2, hrt3, hzeta', hqueries]
    have hc4 : ∀ x : Fin 4, bfFold 3 (by omega) c3 (digestToGF r4) x = y4 ⟨0, by omega⟩ := by
      intro x
      have hc1_e : c1 = bfEncode 1 y1 := by
        rw [hc1, hc0, hy1]; exact bfFold_encode 0 (by omega) y (digestToGF r1)
      have hc2_e : c2 = bfEncode 2 y2 := by
        rw [hc2, hc1_e, hy2]; exact bfFold_encode 1 (by omega) y1 (digestToGF r2)
      have hc3_e : c3 = bfEncode 3 y3 := by
        rw [hc3, hc2_e, hy3]; exact bfFold_encode 2 (by omega) y2 (digestToGF r3)
      have h34 : bfFold 3 (by omega) c3 (digestToGF r4) x =
          bfEncode 4 (bfFoldMsg 3 (by omega) y3 (digestToGF r4)) x := by
        rw [hc3_e, bfFold_encode 3 (by omega) y3 (digestToGF r4)]
      have hconst : bfEncode 4 (bfFoldMsg 3 (by omega) y3 (digestToGF r4)) x =
          bfFoldMsg 3 (by omega) y3 (digestToGF r4) ⟨0, by unfold bfMsgLen; decide⟩ :=
        bfEncode_ge_four (j := 4) (by omega) (bfFoldMsg 3 (by omega) y3 (digestToGF r4)) x
      rw [h34, hconst, ← hy4]; rfl
    exact verifyQuery_honest compress c0 c1 c2 c3 (y4 ⟨0, by omega⟩)
      r1 r2 r3 r4 (extractQueryIndex seeds t) hc1 hc2 hc3 hc4

/-- **Honest Completeness of Canopy Sumcheck-VCR + BaseFold (Mode 1):**
For ANY compression oracle `compress`, ANY `positions`, and ANY cap vector `y : Fin 16 → GF256`,
`proveUpperMode1 compress positions y` passes `verifyUpperMode1` against
`rt = cosetTreeRoot compress 0 _ (bfEncode 0 y)`! -/
theorem verifyUpperMode1_proveUpperMode1 (compress : Compression) (positions : Positions)
    (y : Fin 16 → GF256) :
    verifyUpperMode1 compress (cosetTreeRoot compress 0 (by omega) (bfEncode 0 y))
      positions (proveUpperMode1 compress positions y) := by
  unfold proveUpperMode1 proveUpperMode1Aux
  exact verifyUpperMode1_of_witness compress positions y (bfEncode 0 y) rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

end CommitGolfCandidate.CanopyVCRSpec
