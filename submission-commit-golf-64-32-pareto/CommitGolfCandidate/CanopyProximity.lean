import CommitGolfCandidate.CanopyBaseFoldRS

/-!
# BaseFold Proximity Gap, No-Cancellation, and 4-Level Query Soundness

Proves the complete elementary BaseFold soundness theorem for the 5-level Cantor/LCH
additive RS hierarchy (`CanopyBaseFoldRS.lean`):

1. **Proximity Gap Lemma (`proximity_gap_pair`):**
   At each level `j ∈ {0, 1, 2, 3}` with proximity radius `e = bfRadius (j + 1) = 2^(3 - j)`
   satisfying `3 * e < d_min(RS_{j+1})`: if a word `w : Fin (bfCodeLen j) → GF256` has
   no codeword within correlated coset-pair distance `e`, then at most `e + 1` challenges
   `r : GF256` fold `w` within Hamming distance `e` of `RS_{j+1}`.

2. **No-Cancellation Lemma (`no_cancellation_pair`):**
   If `w` has a (necessarily unique) codeword `bfEncode j m` within coset-pair distance `e`,
   then at most `e` challenges `r : GF256` cause any corrupted coset pair to fold to the
   same value as `bfEncode j m`.

3. **4-Level BaseFold Query Soundness (`basefold_query_soundness`):**
   Given committed words `c_0, c_1, c_2, c_3`, final constant `ζ'`, and challenges
   `r_1, r_2, r_3, r_4`, define per-level bad challenge sets `bfBadChallenge j hj c_j`
   depending **strictly only on `c_j`** of size at most `bfRadius (j + 1) + 1`
   (`9, 5, 3, 2` for `j = 0, 1, 2, 3`). If `r_{j+1} ∉ bfBadChallenge j hj c_j` for all
   `j < 4` and strictly more than `24` of the `32` query indices pass all 4 folding checks,
   then there exists a unique `m_0 : Fin 16 → GF256` such that:
   - `hammingDist c_0 (bfEncode 0 m_0) ≤ 16`, and
   - `bfFold4Msg m_0 r_1 r_2 r_3 r_4 = ζ'`.
-/

namespace CommitGolfCandidate.CanopyProximity

open CommitGolfCandidate

/-- Helper in characteristic 2: `a + b = 0 → a = b`. -/
lemma gf_eq_of_add_eq_zero {a b : GF256} (h : a + b = 0) : a = b := by
  calc a = a + (b + b) := by rw [GF256.add_self, add_zero]
    _ = (a + b) + b := by rw [add_assoc]
    _ = b := by rw [h, zero_add]

/-- Proximity radius at BaseFold level `j ∈ {0, 1, 2, 3, 4}`:
`e_j = 2^(4 - j) = 16, 8, 4, 2, 1`. -/
def bfRadius (j : Nat) : Nat := bfMsgLen j

lemma bfRadius_three_lt_mds (j : Nat) (_hj : j ≤ 4) :
    3 * bfRadius j < bfCodeLen j - bfMsgLen j + 1 := by
  unfold bfRadius bfCodeLen bfMsgLen
  have hpos : 0 < 2 ^ (4 - j) := by positivity
  omega

lemma bfRadius_succ_double (j : Nat) (hj : j < 4) :
    bfRadius j = 2 * bfRadius (j + 1) := by
  unfold bfRadius bfMsgLen
  rw [show 4 - j = (4 - (j + 1)) + 1 by omega, pow_succ']

/-- Left/right un-twiddled half-level projections of a level-`j` word `w`:
`u1[x] = L + R`, `u0[x] = L + t_j[x] * u1[x]`. -/
noncomputable def untwiddleR (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256) :
    Fin (bfCodeLen (j + 1)) → GF256 :=
  fun x =>
    w ⟨x.val, by have := bfCodeLen_succ j hj; omega⟩ +
    w ⟨x.val + bfCodeLen (j + 1), by have := bfCodeLen_succ j hj; omega⟩

noncomputable def untwiddleL (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256) :
    Fin (bfCodeLen (j + 1)) → GF256 :=
  fun x =>
    w ⟨x.val, by have := bfCodeLen_succ j hj; omega⟩ +
    bfTwiddle j x.val * untwiddleR j hj w x

lemma bfFold_eq_untwiddle (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256) (r : GF256)
    (x : Fin (bfCodeLen (j + 1))) :
    bfFold j hj w r x = untwiddleL j hj w x + r * (untwiddleL j hj w x + untwiddleR j hj w x) := rfl

lemma untwiddleR_encode (j : Nat) (hj : j < 4) (m : Fin (bfMsgLen j) → GF256) :
    untwiddleR j hj (bfEncode j m) = bfEncode (j + 1) (splitHalfR hj m) := by
  funext x
  unfold untwiddleR
  have h2 := bfCodeLen_succ j hj
  rw [bfEncode_step_lo hj m ⟨x.val, by omega⟩ x.isLt]
  have hnot : ¬ (x.val + bfCodeLen (j + 1) < bfCodeLen (j + 1)) := by omega
  have hsublt : x.val + bfCodeLen (j + 1) - bfCodeLen (j + 1) < bfCodeLen (j + 1) := by
    have := x.isLt; omega
  rw [bfEncode_step_hi hj m ⟨x.val + bfCodeLen (j + 1), by omega⟩ hnot hsublt]
  have hsub : x.val + bfCodeLen (j + 1) - bfCodeLen (j + 1) = x.val := by omega
  simp only [hsub]
  have hfin : (⟨x.val, x.isLt⟩ : Fin (bfCodeLen (j + 1))) = x := Fin.ext rfl
  simp only [hfin]
  rw [← add_assoc, GF256.add_self, zero_add]

lemma untwiddleL_encode (j : Nat) (hj : j < 4) (m : Fin (bfMsgLen j) → GF256) :
    untwiddleL j hj (bfEncode j m) = bfEncode (j + 1) (splitHalfL hj m) := by
  funext x
  unfold untwiddleL
  rw [untwiddleR_encode j hj m]
  have h2 := bfCodeLen_succ j hj
  rw [bfEncode_step_lo hj m ⟨x.val, by omega⟩ x.isLt]
  have hfin : (⟨x.val, x.isLt⟩ : Fin (bfCodeLen (j + 1))) = x := Fin.ext rfl
  simp only [hfin, add_assoc, GF256.add_self, add_zero]

/-- Reconstruct a level-`j` message from its left and right level-`(j+1)` halves. -/
def joinHalves {j : Nat} (hj : j < 4)
    (mL mR : Fin (bfMsgLen (j + 1)) → GF256) : Fin (bfMsgLen j) → GF256 :=
  fun i =>
    if hi : i.val < bfMsgLen (j + 1) then
      mL ⟨i.val, hi⟩
    else
      mR ⟨i.val - bfMsgLen (j + 1), by
        have hlt := i.isLt
        unfold bfMsgLen at hlt hi ⊢
        have hpow : 2 ^ (4 - j) = 2 * 2 ^ (4 - (j + 1)) := by
          rw [show 4 - j = (4 - (j + 1)) + 1 by omega, pow_succ']
        omega⟩

lemma splitHalfL_joinHalves {j : Nat} (hj : j < 4)
    (mL mR : Fin (bfMsgLen (j + 1)) → GF256) :
    splitHalfL hj (joinHalves hj mL mR) = mL := by
  funext i
  unfold splitHalfL joinHalves
  simp [i.isLt]

lemma splitHalfR_joinHalves {j : Nat} (hj : j < 4)
    (mL mR : Fin (bfMsgLen (j + 1)) → GF256) :
    splitHalfR hj (joinHalves hj mL mR) = mR := by
  funext i
  unfold splitHalfR joinHalves
  have hnot : ¬ (i.val + bfMsgLen (j + 1) < bfMsgLen (j + 1)) := by omega
  rw [dite_eq_right hnot]
  congr 1
  apply Fin.ext
  dsimp
  omega

/-- Set of corrupted coset pairs `x : Fin (bfCodeLen (j + 1))` where `w` differs from `bfEncode j m`
at either `x` or `x + n_{j+1}`. -/
noncomputable def pairDiffSet (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256)
    (m : Fin (bfMsgLen j) → GF256) : Finset (Fin (bfCodeLen (j + 1))) :=
  Finset.univ.filter fun x =>
    w ⟨x.val, by have := bfCodeLen_succ j hj; omega⟩ ≠
      bfEncode j m ⟨x.val, by have := bfCodeLen_succ j hj; omega⟩ ∨
    w ⟨x.val + bfCodeLen (j + 1), by have := bfCodeLen_succ j hj; omega⟩ ≠
      bfEncode j m ⟨x.val + bfCodeLen (j + 1), by have := bfCodeLen_succ j hj; omega⟩

noncomputable def pairDist (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256)
    (m : Fin (bfMsgLen j) → GF256) : Nat :=
  (pairDiffSet j hj w m).card

lemma mem_pairDiffSet_iff_untwiddle (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256)
    (m : Fin (bfMsgLen j) → GF256) (x : Fin (bfCodeLen (j + 1))) :
    x ∈ pairDiffSet j hj w m ↔
      untwiddleL j hj w x ≠ bfEncode (j + 1) (splitHalfL hj m) x ∨
      untwiddleR j hj w x ≠ bfEncode (j + 1) (splitHalfR hj m) x := by
  have h2 := bfCodeLen_succ j hj
  simp only [pairDiffSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hL_eq : untwiddleL j hj (bfEncode j m) x = bfEncode (j + 1) (splitHalfL hj m) x :=
    congrFun (untwiddleL_encode j hj m) x
  have hR_eq : untwiddleR j hj (bfEncode j m) x = bfEncode (j + 1) (splitHalfR hj m) x :=
    congrFun (untwiddleR_encode j hj m) x
  rw [← hL_eq, ← hR_eq, ← not_and_or, ← not_and_or]
  apply not_congr
  constructor
  · rintro ⟨hlo, hhi⟩
    have hR : untwiddleR j hj w x = untwiddleR j hj (bfEncode j m) x := by
      unfold untwiddleR; rw [hlo, hhi]
    have hL : untwiddleL j hj w x = untwiddleL j hj (bfEncode j m) x := by
      unfold untwiddleL; rw [hlo, hR]
    exact ⟨hL, hR⟩
  · rintro ⟨hL, hR⟩
    have hlo : w ⟨x.val, by omega⟩ = bfEncode j m ⟨x.val, by omega⟩ := by
      unfold untwiddleL at hL
      rw [hR] at hL
      exact add_right_cancel hL
    have hhi : w ⟨x.val + bfCodeLen (j + 1), by omega⟩ =
        bfEncode j m ⟨x.val + bfCodeLen (j + 1), by omega⟩ := by
      unfold untwiddleR at hR
      rw [hlo] at hR
      exact add_left_cancel hR
    exact ⟨hlo, hhi⟩

lemma hammingDist_le_two_mul_pairDist (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256)
    (m : Fin (bfMsgLen j) → GF256) :
    hammingDist w (bfEncode j m) ≤ 2 * pairDist j hj w m := by
  have h2 := bfCodeLen_succ j hj
  unfold hammingDist pairDist
  let loSet := (pairDiffSet j hj w m).image (fun x : Fin (bfCodeLen (j + 1)) =>
    (⟨x.val, by omega⟩ : Fin (bfCodeLen j)))
  let hiSet := (pairDiffSet j hj w m).image (fun x : Fin (bfCodeLen (j + 1)) =>
    (⟨x.val + bfCodeLen (j + 1), by omega⟩ : Fin (bfCodeLen j)))
  have hsub : (Finset.univ.filter fun idx : Fin (bfCodeLen j) => w idx ≠ bfEncode j m idx) ⊆
      loSet ∪ hiSet := by
    intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    simp only [Finset.mem_union, Finset.mem_image, loSet, hiSet]
    by_cases hlo : idx.val < bfCodeLen (j + 1)
    · left
      refine ⟨⟨idx.val, hlo⟩, ?_, Fin.ext rfl⟩
      simp only [pairDiffSet, Finset.mem_filter, Finset.mem_univ, true_and]
      left
      exact hidx
    · right
      have hsublt : idx.val - bfCodeLen (j + 1) < bfCodeLen (j + 1) := by have := idx.isLt; omega
      refine ⟨⟨idx.val - bfCodeLen (j + 1), hsublt⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [pairDiffSet, Finset.mem_filter, Finset.mem_univ, true_and]
      right
      have heq : (⟨idx.val - bfCodeLen (j + 1) + bfCodeLen (j + 1), by omega⟩ : Fin (bfCodeLen j)) = idx :=
        Fin.ext (by dsimp; omega)
      simpa only [heq] using hidx
  calc (Finset.univ.filter fun idx : Fin (bfCodeLen j) => w idx ≠ bfEncode j m idx).card
      ≤ (loSet ∪ hiSet).card := Finset.card_le_card hsub
    _ ≤ loSet.card + hiSet.card := Finset.card_union_le _ _
    _ ≤ (pairDiffSet j hj w m).card + (pairDiffSet j hj w m).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (pairDiffSet j hj w m).card := by omega

/-- Unique decoding within `bfRadius j` at every level `j ≤ 4`. -/
theorem unique_decoding (j : Nat) (hj : j ≤ 4) (w : Fin (bfCodeLen j) → GF256)
    (m₁ m₂ : Fin (bfMsgLen j) → GF256)
    (h1 : hammingDist w (bfEncode j m₁) ≤ bfRadius j)
    (h2 : hammingDist w (bfEncode j m₂) ≤ bfRadius j) :
    m₁ = m₂ := by
  by_contra hne
  have hmds := bfEncode_mds j hj m₁ m₂ hne
  have htri := hammingDist_triangle (bfEncode j m₁) w (bfEncode j m₂)
  rw [hammingDist_symm (bfEncode j m₁) w] at htri
  have hrad := bfRadius_three_lt_mds j hj
  omega

/-- Unique decoding within `pairDist ≤ bfRadius (j + 1)`. -/
theorem unique_pair_decoding (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256)
    (m₁ m₂ : Fin (bfMsgLen j) → GF256)
    (h1 : pairDist j hj w m₁ ≤ bfRadius (j + 1))
    (h2 : pairDist j hj w m₂ ≤ bfRadius (j + 1)) :
    m₁ = m₂ := by
  apply unique_decoding j (by omega) w m₁ m₂
  · calc hammingDist w (bfEncode j m₁) ≤ 2 * pairDist j hj w m₁ := hammingDist_le_two_mul_pairDist j hj w m₁
      _ ≤ 2 * bfRadius (j + 1) := by omega
      _ = bfRadius j := (bfRadius_succ_double j hj).symm
  · calc hammingDist w (bfEncode j m₂) ≤ 2 * pairDist j hj w m₂ := hammingDist_le_two_mul_pairDist j hj w m₂
      _ ≤ 2 * bfRadius (j + 1) := by omega
      _ = bfRadius j := (bfRadius_succ_double j hj).symm

/-- **10-line Proximity Gap Lemma (`3 * e < d_min`):**
If `S : Finset GF256` has size `> bfRadius (j + 1) + 1` and every `r ∈ S` folds `w` within
Hamming distance `bfRadius (j + 1)` of `RS_{j+1}`, then there exists `m : Fin (bfMsgLen j) → GF256`
with `pairDist j hj w m ≤ bfRadius (j + 1)`. -/
theorem proximity_gap_pair (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256)
    (S : Finset GF256)
    (hS : ∀ r ∈ S, ∃ m' : Fin (bfMsgLen (j + 1)) → GF256,
      hammingDist (bfFold j hj w r) (bfEncode (j + 1) m') ≤ bfRadius (j + 1))
    (hcard : bfRadius (j + 1) + 1 < S.card) :
    ∃ m : Fin (bfMsgLen j) → GF256, pairDist j hj w m ≤ bfRadius (j + 1) := by
  have hge2 : 1 < S.card := by
    have hpos : 0 < bfRadius (j + 1) := by unfold bfRadius bfMsgLen; positivity
    omega
  obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp hge2
  obtain ⟨m₁, hm₁⟩ := hS r₁ hr₁
  obtain ⟨m₂, hm₂⟩ := hS r₂ hr₂
  have hdiff_ne : r₁ + r₂ ≠ 0 := fun h0 => hne (gf_eq_of_add_eq_zero h0)
  let invD : GF256 := (r₁ + r₂)⁻¹
  let mDiff : Fin (bfMsgLen (j + 1)) → GF256 := fun i => invD * (m₁ i + m₂ i)
  let mL : Fin (bfMsgLen (j + 1)) → GF256 := fun i => m₁ i + r₁ * mDiff i
  let mR : Fin (bfMsgLen (j + 1)) → GF256 := fun i => mL i + mDiff i
  let mStar : Fin (bfMsgLen j) → GF256 := joinHalves hj mL mR
  refine ⟨mStar, ?_⟩
  have hmL_eq : splitHalfL hj mStar = mL := splitHalfL_joinHalves hj mL mR
  have hmR_eq : splitHalfR hj mStar = mR := splitHalfR_joinHalves hj mL mR
  let u0 := untwiddleL j hj w
  let u1 := untwiddleR j hj w
  let cL := bfEncode (j + 1) mL
  let cR := bfEncode (j + 1) mR
  let c1 := bfEncode (j + 1) m₁
  let c2 := bfEncode (j + 1) m₂
  have hcL_eq : ∀ x, cL x = c1 x + r₁ * (invD * (c1 x + c2 x)) := by
    intro x
    change bfEncode (j + 1) (fun i => m₁ i + r₁ * (invD * (m₁ i + m₂ i))) x = _
    rw [bfEncode_add, bfEncode_smul, bfEncode_smul, bfEncode_add]
  have hcR_eq : ∀ x, cR x = cL x + invD * (c1 x + c2 x) := by
    intro x
    change bfEncode (j + 1) (fun i => mL i + mDiff i) x = _
    rw [bfEncode_add]
    change cL x + bfEncode (j + 1) (fun i => invD * (m₁ i + m₂ i)) x = _
    rw [bfEncode_smul, bfEncode_add]
  let B := pairDiffSet j hj w mStar
  have hB_le_2e : B.card ≤ 2 * bfRadius (j + 1) := by
    let E1 := Finset.univ.filter fun x : Fin (bfCodeLen (j + 1)) => bfFold j hj w r₁ x ≠ c1 x
    let E2 := Finset.univ.filter fun x : Fin (bfCodeLen (j + 1)) => bfFold j hj w r₂ x ≠ c2 x
    have hsub : B ⊆ E1 ∪ E2 := by
      intro x hx
      rw [mem_pairDiffSet_iff_untwiddle, hmL_eq, hmR_eq] at hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E1, E2]
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨heq1, heq2⟩
      rw [bfFold_eq_untwiddle] at heq1 heq2
      have hsum : (r₁ + r₂) * (u0 x + u1 x) = c1 x + c2 x := by
        calc (r₁ + r₂) * (u0 x + u1 x)
            = 0 + (r₁ * (u0 x + u1 x) + r₂ * (u0 x + u1 x)) := by rw [zero_add, add_mul]
          _ = (u0 x + u0 x) + (r₁ * (u0 x + u1 x) + r₂ * (u0 x + u1 x)) := by rw [GF256.add_self]
          _ = (u0 x + r₁ * (u0 x + u1 x)) + (u0 x + r₂ * (u0 x + u1 x)) := by ring
          _ = c1 x + c2 x := by rw [heq1, heq2]
      have hu_diff : u0 x + u1 x = invD * (c1 x + c2 x) := by
        calc u0 x + u1 x = invD * ((r₁ + r₂) * (u0 x + u1 x)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hdiff_ne, one_mul]
          _ = invD * (c1 x + c2 x) := by rw [hsum]
      have hu0 : u0 x = cL x := by
        rw [hcL_eq x, ← hu_diff, ← heq1, add_assoc, GF256.add_self, add_zero]
      have hu1 : u1 x = cR x := by
        rw [hcR_eq x, ← hu_diff, ← hu0, ← add_assoc, GF256.add_self, zero_add]
      rcases hx with hxL | hxR
      · exact hxL hu0
      · exact hxR hu1
    calc B.card ≤ (E1 ∪ E2).card := Finset.card_le_card hsub
      _ ≤ E1.card + E2.card := Finset.card_union_le _ _
      _ ≤ bfRadius (j + 1) + bfRadius (j + 1) := Nat.add_le_add hm₁ hm₂
      _ = 2 * bfRadius (j + 1) := by omega
  -- Every r ∈ S must have closest codeword equal to bfFoldMsg j hj mStar r!
  have hall_close : ∀ r ∈ S,
      hammingDist (bfFold j hj w r) (bfEncode (j + 1) (bfFoldMsg j hj mStar r)) ≤ bfRadius (j + 1) := by
    intro r hr
    obtain ⟨m_r, hm_r⟩ := hS r hr
    have hdist_star : hammingDist (bfFold j hj w r) (bfEncode (j + 1) (bfFoldMsg j hj mStar r)) ≤ B.card := by
      unfold hammingDist
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_contra hxB
      rw [mem_pairDiffSet_iff_untwiddle, hmL_eq, hmR_eq] at hxB
      push Not at hxB
      rcases hxB with ⟨hu0, hu1⟩
      apply hx
      rw [← bfFold_encode j hj mStar r, bfFold_eq_untwiddle, bfFold_eq_untwiddle,
          untwiddleL_encode, untwiddleR_encode, hmL_eq, hmR_eq, hu0, hu1]
    have hm_eq : m_r = bfFoldMsg j hj mStar r := by
      by_contra hne_m
      have hmds := bfEncode_mds (j + 1) (by omega) m_r (bfFoldMsg j hj mStar r) hne_m
      have htri := hammingDist_triangle (bfEncode (j + 1) m_r) (bfFold j hj w r)
        (bfEncode (j + 1) (bfFoldMsg j hj mStar r))
      rw [hammingDist_symm (bfEncode (j + 1) m_r) (bfFold j hj w r)] at htri
      have hrad := bfRadius_three_lt_mds (j + 1) (by omega)
      omega
    rw [← hm_eq]
    exact hm_r
  -- Double-count pairs (x, r) ∈ B × S where bfFold j hj w r x = bfFold j hj (bfEncode j mStar) r x
  change B.card ≤ bfRadius (j + 1)
  by_contra hgt
  push Not at hgt
  let agree (x : Fin (bfCodeLen (j + 1))) (r : GF256) : Prop :=
    bfFold j hj w r x = bfEncode (j + 1) (bfFoldMsg j hj mStar r) x
  haveI : DecidablePred (fun p : Fin (bfCodeLen (j + 1)) × GF256 => agree p.1 p.2) := by
    intro p; exact Classical.propDecidable _
  -- Upper bound: for each x ∈ B, at most 1 value of r ∈ S satisfies agree x r
  have hrow_le_1 : ∀ x ∈ B, (S.filter fun r => agree x r).card ≤ 1 := by
    intro x hx
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    have hfa := ha.2
    have hfb := hb.2
    unfold agree at hfa hfb
    rw [← bfFold_encode j hj mStar a, bfFold_eq_untwiddle, bfFold_eq_untwiddle,
        untwiddleL_encode, untwiddleR_encode, hmL_eq, hmR_eq] at hfa
    rw [← bfFold_encode j hj mStar b, bfFold_eq_untwiddle, bfFold_eq_untwiddle,
        untwiddleL_encode, untwiddleR_encode, hmL_eq, hmR_eq] at hfb
    have hdL : u0 x + cL x = a * ((u0 x + cL x) + (u1 x + cR x)) := by
      apply gf_eq_of_add_eq_zero
      have hadd := congrArg (fun z => z + (cL x + a * (cL x + cR x))) hfa
      rw [GF256.add_self] at hadd
      calc (u0 x + cL x) + a * ((u0 x + cL x) + (u1 x + cR x))
          = (u0 x + a * (u0 x + u1 x)) + (cL x + a * (cL x + cR x)) := by ring
        _ = 0 := hadd
    have hdR : u0 x + cL x = b * ((u0 x + cL x) + (u1 x + cR x)) := by
      apply gf_eq_of_add_eq_zero
      have hadd := congrArg (fun z => z + (cL x + b * (cL x + cR x))) hfb
      rw [GF256.add_self] at hadd
      calc (u0 x + cL x) + b * ((u0 x + cL x) + (u1 x + cR x))
          = (u0 x + b * (u0 x + u1 x)) + (cL x + b * (cL x + cR x)) := by ring
        _ = 0 := hadd
    have hcoeff_ne : (u0 x + cL x) + (u1 x + cR x) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hdL
      have hu0_eq : u0 x = cL x := gf_eq_of_add_eq_zero hdL
      rw [hdL, zero_add] at h0
      have hu1_eq : u1 x = cR x := gf_eq_of_add_eq_zero h0
      rw [mem_pairDiffSet_iff_untwiddle, hmL_eq, hmR_eq] at hx
      rcases hx with hneL | hneR
      · exact hneL hu0_eq
      · exact hneR hu1_eq
    have hab : a * ((u0 x + cL x) + (u1 x + cR x)) = b * ((u0 x + cL x) + (u1 x + cR x)) :=
      hdL.symm.trans hdR
    exact mul_right_cancel₀ hcoeff_ne hab
  -- Lower bound: for each r ∈ S, at least B.card - bfRadius (j + 1) elements x ∈ B satisfy agree x r
  have hcol_ge : ∀ r ∈ S, B.card - bfRadius (j + 1) ≤ (B.filter fun x => agree x r).card := by
    intro r hr
    have hdist := hall_close r hr
    have hpart := Finset.card_filter_add_card_filter_not (s := B) (p := fun x => agree x r)
    have hdisagree : (B.filter fun x => ¬ agree x r).card ≤ bfRadius (j + 1) := by
      calc (B.filter fun x => ¬ agree x r).card
          ≤ (Finset.univ.filter fun x => ¬ agree x r).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))
        _ = hammingDist (bfFold j hj w r) (bfEncode (j + 1) (bfFoldMsg j hj mStar r)) := rfl
        _ ≤ bfRadius (j + 1) := hdist
    omega
  -- Double-counting via ∑_{r ∈ S} ∑_{x ∈ B} indicator
  have hdouble :
      (∑ r ∈ S, (B.filter fun x => agree x r).card) =
      (∑ x ∈ B, (S.filter fun r => agree x r).card) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hlo : S.card * (B.card - bfRadius (j + 1)) ≤ ∑ r ∈ S, (B.filter fun x => agree x r).card := by
    calc S.card * (B.card - bfRadius (j + 1))
        = ∑ _r ∈ S, (B.card - bfRadius (j + 1)) := by simp [Finset.sum_const]
      _ ≤ ∑ r ∈ S, (B.filter fun x => agree x r).card := Finset.sum_le_sum hcol_ge
  have hhi : ∑ x ∈ B, (S.filter fun r => agree x r).card ≤ B.card := by
    calc ∑ x ∈ B, (S.filter fun r => agree x r).card
        ≤ ∑ _x ∈ B, 1 := Finset.sum_le_sum hrow_le_1
      _ = B.card := by simp
  have hprod : S.card * (B.card - bfRadius (j + 1)) ≤ B.card := by omega
  set t := B.card - bfRadius (j + 1)
  have ht1 : 1 ≤ t := by omega
  have hB_eq : B.card = bfRadius (j + 1) + t := by omega
  have hge_s : (bfRadius (j + 1) + 2) * t ≤ S.card * t := Nat.mul_le_mul_right t (by omega)
  have hlt_prod : bfRadius (j + 1) + t < (bfRadius (j + 1) + 2) * t := by
    have h1 : bfRadius (j + 1) ≤ bfRadius (j + 1) * t :=
      Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  omega

/-- **No-Cancellation Lemma:**
For any level-`j` word `w` and message `m`, the set of challenges `r : GF256` where some
corrupted coset pair `x ∈ pairDiffSet j hj w m` cancels upon folding has size at most
`pairDist j hj w m`. -/
noncomputable def cancelBadSet (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256)
    (m : Fin (bfMsgLen j) → GF256) : Finset GF256 :=
  Finset.univ.filter fun r =>
    ∃ x ∈ pairDiffSet j hj w m,
      bfFold j hj w r x = bfEncode (j + 1) (bfFoldMsg j hj m r) x

theorem card_cancelBadSet_le (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256)
    (m : Fin (bfMsgLen j) → GF256) :
    (cancelBadSet j hj w m).card ≤ pairDist j hj w m := by
  classical
  let u0 := untwiddleL j hj w
  let u1 := untwiddleR j hj w
  let cL := bfEncode (j + 1) (splitHalfL hj m)
  let cR := bfEncode (j + 1) (splitHalfR hj m)
  let rootOf (x : Fin (bfCodeLen (j + 1))) : GF256 :=
    (u0 x + cL x) * ((u0 x + cL x) + (u1 x + cR x))⁻¹
  have hsub : cancelBadSet j hj w m ⊆ (pairDiffSet j hj w m).image rootOf := by
    intro r hr
    simp only [cancelBadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases hr with ⟨x, hx, hfold⟩
    simp only [Finset.mem_image]
    refine ⟨x, hx, ?_⟩
    rw [← bfFold_encode j hj m r, bfFold_eq_untwiddle, bfFold_eq_untwiddle,
        untwiddleL_encode, untwiddleR_encode] at hfold
    have h2 : u0 x + cL x = r * ((u0 x + cL x) + (u1 x + cR x)) := by
      apply gf_eq_of_add_eq_zero
      have hadd := congrArg (fun z => z + (cL x + r * (cL x + cR x))) hfold
      rw [GF256.add_self] at hadd
      calc (u0 x + cL x) + r * ((u0 x + cL x) + (u1 x + cR x))
          = (u0 x + r * (u0 x + u1 x)) + (cL x + r * (cL x + cR x)) := by ring
        _ = 0 := hadd
    have hcoeff_ne : (u0 x + cL x) + (u1 x + cR x) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h2
      have hu0_eq : u0 x = cL x := gf_eq_of_add_eq_zero h2
      rw [h2, zero_add] at h0
      have hu1_eq : u1 x = cR x := gf_eq_of_add_eq_zero h0
      rw [mem_pairDiffSet_iff_untwiddle] at hx
      rcases hx with hneL | hneR
      · exact hneL hu0_eq
      · exact hneR hu1_eq
    set d := (u0 x + cL x) + (u1 x + cR x)
    show (u0 x + cL x) * d⁻¹ = r
    calc (u0 x + cL x) * d⁻¹
        = (r * d) * d⁻¹ := by rw [h2]
      _ = r * (d * d⁻¹) := by rw [mul_assoc]
      _ = r := by rw [mul_inv_cancel₀ hcoeff_ne, mul_one]
  calc (cancelBadSet j hj w m).card
      ≤ ((pairDiffSet j hj w m).image rootOf).card := Finset.card_le_card hsub
    _ ≤ (pairDiffSet j hj w m).card := Finset.card_image_le

/-- The per-round BaseFold bad challenge set `bfBadChallenge j hj c_j : Finset GF256`,
which depends **strictly only on `c_j`** (already committed before `r_{j+1}` is sampled!). -/
noncomputable def bfBadChallenge (j : Nat) (hj : j < 4)
    (w : Fin (bfCodeLen j) → GF256) : Finset GF256 := by
  classical
  exact if h : ∃ m : Fin (bfMsgLen j) → GF256, pairDist j hj w m ≤ bfRadius (j + 1) then
    cancelBadSet j hj w (Classical.choose h)
  else
    Finset.univ.filter fun r =>
      ∃ m' : Fin (bfMsgLen (j + 1)) → GF256,
        hammingDist (bfFold j hj w r) (bfEncode (j + 1) m') ≤ bfRadius (j + 1)

theorem card_bfBadChallenge_le (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256) :
    (bfBadChallenge j hj w).card ≤ bfRadius (j + 1) + 1 := by
  classical
  unfold bfBadChallenge
  split_ifs with h
  · have hdist := Classical.choose_spec h
    have hle := card_cancelBadSet_le j hj w (Classical.choose h)
    omega
  · by_contra hgt
    push Not at hgt
    have hex := proximity_gap_pair j hj w
      (Finset.univ.filter fun r => ∃ m', hammingDist (bfFold j hj w r) (bfEncode (j + 1) m') ≤ bfRadius (j + 1))
      (by intro r hr; exact (Finset.mem_filter.mp hr).2)
      hgt
    exact h hex

/-- 4-round MLE evaluation of a 16-element vector `m : Fin 16 → GF256` at `(r1, r2, r3, r4)`. -/
noncomputable def bfFold4Msg (m : Fin 16 → GF256) (r1 r2 r3 r4 : GF256) : GF256 :=
  let m1 := bfFoldMsg 0 (by omega) m r1
  let m2 := bfFoldMsg 1 (by omega) m1 r2
  let m3 := bfFoldMsg 2 (by omega) m2 r3
  let m4 := bfFoldMsg 3 (by omega) m3 r4
  m4 ⟨0, by unfold bfMsgLen; decide⟩

/-- A query `q : Fin 32` passes all 4 BaseFold folding consistency checks on `(c0, c1, c2, c3, ζ')`
at challenges `(r1, r2, r3, r4)`. -/
def bfQueryPasses
    (c0 : Fin 64 → GF256) (c1 : Fin 32 → GF256) (c2 : Fin 16 → GF256) (c3 : Fin 8 → GF256)
    (zeta' : GF256) (r1 r2 r3 r4 : GF256) (q : Fin 32) : Prop :=
  let q0 : Fin 32 := q
  let q1 : Fin 16 := ⟨q.val % 16, Nat.mod_lt _ (by decide)⟩
  let q2 : Fin 8 := ⟨q.val % 8, Nat.mod_lt _ (by decide)⟩
  let q3 : Fin 4 := ⟨q.val % 4, Nat.mod_lt _ (by decide)⟩
  bfFold 0 (by omega) c0 r1 q0 = c1 q0 ∧
  bfFold 1 (by omega) c1 r2 q1 = c2 q1 ∧
  bfFold 2 (by omega) c2 r3 q2 = c3 q2 ∧
  bfFold 3 (by omega) c3 r4 q3 = zeta'

/-- One backward-induction step at level `j ∈ {0, 1, 2, 3}` using the bad-projection set `BadIdx`. -/
private lemma basefold_step (j : Nat) (hj : j < 4)
    (w : Fin (bfCodeLen j) → GF256)
    (wNext : Fin (bfCodeLen (j + 1)) → GF256)
    (r : GF256)
    (mNext : Fin (bfMsgLen (j + 1)) → GF256)
    (badNext : Finset (Fin (bfCodeLen (j + 1))))
    (hbad_card : badNext.card ≤ bfRadius (j + 1))
    (hD_next : ∀ x, wNext x ≠ bfEncode (j + 1) mNext x → x ∈ badNext)
    (hF_next : ∀ x, bfFold j hj w r x ≠ wNext x → x ∈ badNext)
    (hr_good : r ∉ bfBadChallenge j hj w) :
    ∃ m : Fin (bfMsgLen j) → GF256,
      pairDist j hj w m ≤ bfRadius (j + 1) ∧
      bfFoldMsg j hj m r = mNext ∧
      pairDiffSet j hj w m ⊆ badNext := by
  classical
  have hfold_bad : ∀ x, bfFold j hj w r x ≠ bfEncode (j + 1) mNext x → x ∈ badNext := by
    intro x hne
    by_cases hw : wNext x = bfEncode (j + 1) mNext x
    · exact hF_next x (by rw [hw]; exact hne)
    · exact hD_next x hw
  have hfold_dist : hammingDist (bfFold j hj w r) (bfEncode (j + 1) mNext) ≤ bfRadius (j + 1) := by
    calc hammingDist (bfFold j hj w r) (bfEncode (j + 1) mNext)
        ≤ badNext.card := by
          unfold hammingDist
          apply Finset.card_le_card
          intro x hx
          exact hfold_bad x (Finset.mem_filter.mp hx).2
      _ ≤ bfRadius (j + 1) := hbad_card
  have hex : ∃ m : Fin (bfMsgLen j) → GF256, pairDist j hj w m ≤ bfRadius (j + 1) := by
    by_contra hno
    apply hr_good
    unfold bfBadChallenge
    rw [dite_eq_right hno]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, mNext, hfold_dist⟩
  set m := Classical.choose hex
  have hm_dist : pairDist j hj w m ≤ bfRadius (j + 1) := Classical.choose_spec hex
  have hr_nocancel : r ∉ cancelBadSet j hj w m := by
    intro hc
    apply hr_good
    unfold bfBadChallenge
    rw [dite_eq_left hex]
    exact hc
  have hfold_eq : bfFoldMsg j hj m r = mNext := by
    by_contra hne
    have hmds := bfEncode_mds (j + 1) (by omega) (bfFoldMsg j hj m r) mNext hne
    have htri := hammingDist_triangle (bfEncode (j + 1) (bfFoldMsg j hj m r)) (bfFold j hj w r)
      (bfEncode (j + 1) mNext)
    have hfold_c : hammingDist (bfEncode (j + 1) (bfFoldMsg j hj m r)) (bfFold j hj w r) ≤
        pairDist j hj w m := by
      rw [← bfFold_encode j hj m r]
      unfold hammingDist pairDist
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_contra hxP
      rw [mem_pairDiffSet_iff_untwiddle] at hxP
      push Not at hxP
      apply hx
      rw [bfFold_eq_untwiddle, bfFold_eq_untwiddle, untwiddleL_encode, untwiddleR_encode,
          hxP.1, hxP.2]
    have hrad := bfRadius_three_lt_mds (j + 1) (by omega)
    omega
  have hP_sub : pairDiffSet j hj w m ⊆ badNext := by
    intro x hx
    apply hfold_bad x
    rw [← hfold_eq]
    intro heq
    apply hr_nocancel
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, x, hx, heq⟩
  exact ⟨m, hm_dist, hfold_eq, hP_sub⟩

/-- Helper: cardinality bound on fibers of `q ↦ q % m` over `Fin 32` when `m ∣ 32`. -/
private lemma card_badProj_mul_le (K : Finset (Fin 32)) (m : Nat) (hm : 0 < m) (hdvd : m ∣ 32) :
    (32 / m) * (Finset.univ.filter fun y : Fin m =>
      ∀ q : Fin 32, q.val % m = y.val → q ∈ K).card ≤ K.card := by
  let B := Finset.univ.filter fun y : Fin m => ∀ q : Fin 32, q.val % m = y.val → q ∈ K
  let fib (y : Fin m) : Finset (Fin 32) := Finset.univ.filter fun q : Fin 32 => q.val % m = y.val
  have hfib_card : ∀ y : Fin m, (fib y).card = 32 / m := by
    intro y
    let g : Fin (32 / m) → Fin 32 := fun k =>
      ⟨k.val * m + y.val, by
        have hk := k.isLt
        have hy := y.isLt
        have hmul : (32 / m) * m = 32 := Nat.div_mul_cancel hdvd
        nlinarith⟩
    have hbij : fib y = Finset.univ.image g := by
      ext q
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hmod
        refine ⟨⟨q.val / m, ?_⟩, ?_⟩
        · have hq := q.isLt
          have hmul : (32 / m) * m = 32 := Nat.div_mul_cancel hdvd
          exact Nat.div_lt_of_lt_mul (by nlinarith)
        · apply Fin.ext
          dsimp [g]
          have := Nat.div_add_mod q.val m
          linarith
      · rintro ⟨k, rfl⟩
        dsimp [g]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt y.isLt]
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro k1 k2 h
      have hv : k1.val * m + y.val = k2.val * m + y.val := congrArg Fin.val h
      apply Fin.ext
      nlinarith
  have hdisj : Set.PairwiseDisjoint (B : Set (Fin m)) fib := by
    intro y1 _ y2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [fib, Finset.mem_filter] at h1 h2
    exact hne (Fin.ext (h1.2.symm.trans h2.2))
  have hsub : B.biUnion fib ⊆ K := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    rcases hq with ⟨y, hyB, hqy⟩
    exact (Finset.mem_filter.mp hyB).2 q (Finset.mem_filter.mp hqy).2
  calc (32 / m) * B.card
      = ∑ _y ∈ B, (32 / m) := by simp [Finset.sum_const, mul_comm]
    _ = ∑ y ∈ B, (fib y).card := Finset.sum_congr rfl fun y _ => (hfib_card y).symm
    _ = (B.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ K.card := Finset.card_le_card hsub

/-- Helper: lift `pairDiffSet j hj w m ⊆ B_next` to `∀ y, w y ≠ bfEncode j m y → y ∈ B_curr`. -/
private lemma lift_pairDiff_to_badProj
    (K : Finset (Fin 32)) (j : Nat) (hj : j < 4)
    (w : Fin (bfCodeLen j) → GF256) (m : Fin (bfMsgLen j) → GF256)
    (hsub : pairDiffSet j hj w m ⊆
      Finset.univ.filter fun x : Fin (bfCodeLen (j + 1)) =>
        ∀ q : Fin 32, q.val % bfCodeLen (j + 1) = x.val → q ∈ K) :
    ∀ y : Fin (bfCodeLen j), w y ≠ bfEncode j m y →
      y ∈ Finset.univ.filter fun z : Fin (bfCodeLen j) =>
        ∀ q : Fin 32, q.val % bfCodeLen j = z.val → q ∈ K := by
  have h2 := bfCodeLen_succ j hj
  have hpos : 0 < bfCodeLen (j + 1) := by unfold bfCodeLen; positivity
  intro y hne
  let x : Fin (bfCodeLen (j + 1)) := ⟨y.val % bfCodeLen (j + 1), Nat.mod_lt _ hpos⟩
  have hxP : x ∈ pairDiffSet j hj w m := by
    unfold pairDiffSet
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    by_cases hlt : y.val < bfCodeLen (j + 1)
    · left
      have heq : (⟨x.val, by omega⟩ : Fin (bfCodeLen j)) = y :=
        Fin.ext (by dsimp [x]; exact Nat.mod_eq_of_lt hlt)
      simpa only [heq] using hne
    · right
      have hylt := y.isLt
      have hmod : y.val % bfCodeLen (j + 1) = y.val - bfCodeLen (j + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have heq : (⟨x.val + bfCodeLen (j + 1), by omega⟩ : Fin (bfCodeLen j)) = y :=
        Fin.ext (by dsimp [x]; omega)
      simpa only [heq] using hne
  have hxB := (Finset.mem_filter.mp (hsub hxP)).2
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ y, fun q hq => hxB q ?_⟩
  have hdvd : bfCodeLen (j + 1) ∣ bfCodeLen j := ⟨2, by omega⟩
  rw [← Nat.mod_mod_of_dvd q.val hdvd, hq]

/-- **Main 4-Level BaseFold Query Soundness Theorem:**
If all 4 challenges avoid their respective per-commitment bad sets `bfBadChallenge j hj c_j`
(sizes `≤ 9, 5, 3, 2` respectively!) AND strictly more than `24` of the `32` query indices pass
all 4 folding checks, then there exists a unique `m0 : Fin 16 → GF256` such that:
1. `hammingDist c0 (bfEncode 0 m0) ≤ 16` (`= bfRadius 0`), and
2. `bfFold4Msg m0 r1 r2 r3 r4 = zeta'`. -/
theorem basefold_query_soundness
    (c0 : Fin 64 → GF256) (c1 : Fin 32 → GF256) (c2 : Fin 16 → GF256) (c3 : Fin 8 → GF256)
    (zeta' : GF256) (r1 r2 r3 r4 : GF256)
    (hr1 : r1 ∉ bfBadChallenge 0 (by omega) c0)
    (hr2 : r2 ∉ bfBadChallenge 1 (by omega) c1)
    (hr3 : r3 ∉ bfBadChallenge 2 (by omega) c2)
    (hr4 : r4 ∉ bfBadChallenge 3 (by omega) c3)
    [DecidablePred (bfQueryPasses c0 c1 c2 c3 zeta' r1 r2 r3 r4)]
    (hpass : 24 < (Finset.univ.filter fun q : Fin 32 =>
      bfQueryPasses c0 c1 c2 c3 zeta' r1 r2 r3 r4 q).card) :
    ∃ m0 : Fin 16 → GF256,
      hammingDist c0 (bfEncode 0 m0) ≤ 16 ∧ bfFold4Msg m0 r1 r2 r3 r4 = zeta' := by
  classical
  let K := Finset.univ.filter fun q : Fin 32 => ¬ bfQueryPasses c0 c1 c2 c3 zeta' r1 r2 r3 r4 q
  have hK_card : K.card ≤ 7 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 32)))
      (p := fun q => bfQueryPasses c0 c1 c2 c3 zeta' r1 r2 r3 r4 q)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    have hK_eq : K.card = (Finset.univ.filter fun q : Fin 32 =>
        ¬ bfQueryPasses c0 c1 c2 c3 zeta' r1 r2 r3 r4 q).card := by
      rfl
    have hP_gt : 24 < (Finset.univ.filter fun q : Fin 32 =>
        bfQueryPasses c0 c1 c2 c3 zeta' r1 r2 r3 r4 q).card := by
      convert hpass
    omega
  let B4 : Finset (Fin 4) := Finset.univ.filter fun y => ∀ q : Fin 32, q.val % 4 = y.val → q ∈ K
  let B3 : Finset (Fin 8) := Finset.univ.filter fun y => ∀ q : Fin 32, q.val % 8 = y.val → q ∈ K
  let B2 : Finset (Fin 16) := Finset.univ.filter fun y => ∀ q : Fin 32, q.val % 16 = y.val → q ∈ K
  let B1 : Finset (Fin 32) := Finset.univ.filter fun y => ∀ q : Fin 32, q.val % 32 = y.val → q ∈ K
  have hB4_card : B4.card ≤ 1 := by
    have h := card_badProj_mul_le K 4 (by decide) (by decide)
    change (32 / 4) * B4.card ≤ K.card at h
    omega
  have hB3_card : B3.card ≤ 2 := by
    have h := card_badProj_mul_le K 8 (by decide) (by decide)
    change (32 / 8) * B3.card ≤ K.card at h
    omega
  have hB2_card : B2.card ≤ 4 := by
    have h := card_badProj_mul_le K 16 (by decide) (by decide)
    change (32 / 16) * B2.card ≤ K.card at h
    omega
  have hB1_card : B1.card ≤ 8 := by
    have h := card_badProj_mul_le K 32 (by decide) (by decide)
    change (32 / 32) * B1.card ≤ K.card at h
    omega
  -- Level 3 -> 4
  let m4 : Fin (bfMsgLen 4) → GF256 := fun _ => zeta'
  let c4 : Fin (bfCodeLen 4) → GF256 := fun _ => zeta'
  have hc4_enc : ∀ x, c4 x = bfEncode 4 m4 x := fun x => by
    rw [bfEncode_ge_four (by omega)]
  obtain ⟨m3, _, hm3_fold, hP3_sub⟩ :=
    basefold_step 3 (by omega) c3 c4 r4 m4 B4 hB4_card
      (fun x hne => absurd (hc4_enc x) hne)
      (fun x hne => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun q hq => ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, fun hp => hne ?_⟩
        have hqx : (⟨q.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = x := Fin.ext hq
        simpa only [hqx] using hp.2.2.2)
      hr4
  have hD3 := lift_pairDiff_to_badProj K 3 (by omega) c3 m3 hP3_sub
  -- Level 2 -> 3
  obtain ⟨m2, _, hm2_fold, hP2_sub⟩ :=
    basefold_step 2 (by omega) c2 c3 r3 m3 B3 hB3_card hD3
      (fun x hne => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun q hq => ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, fun hp => hne ?_⟩
        have hqx : (⟨q.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = x := Fin.ext hq
        simpa only [hqx] using hp.2.2.1)
      hr3
  have hD2 := lift_pairDiff_to_badProj K 2 (by omega) c2 m2 hP2_sub
  -- Level 1 -> 2
  obtain ⟨m1, _, hm1_fold, hP1_sub⟩ :=
    basefold_step 1 (by omega) c1 c2 r2 m2 B2 hB2_card hD2
      (fun x hne => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun q hq => ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, fun hp => hne ?_⟩
        have hqx : (⟨q.val % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = x := Fin.ext hq
        simpa only [hqx] using hp.2.1)
      hr2
  have hD1 := lift_pairDiff_to_badProj K 1 (by omega) c1 m1 hP1_sub
  -- Level 0 -> 1
  obtain ⟨m0, hm0_pair, hm0_fold, _⟩ :=
    basefold_step 0 (by omega) c0 c1 r1 m1 B1 hB1_card hD1
      (fun x hne => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun q hq => ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, fun hp => hne ?_⟩
        have hqx : q = x := Fin.ext (by simpa [Nat.mod_eq_of_lt q.isLt] using hq)
        simpa only [hqx] using hp.1)
      hr1
  refine ⟨m0, ?_, ?_⟩
  · calc hammingDist c0 (bfEncode 0 m0)
        ≤ 2 * pairDist 0 (by omega) c0 m0 := hammingDist_le_two_mul_pairDist 0 (by omega) c0 m0
      _ ≤ 2 * bfRadius (0 + 1) := Nat.mul_le_mul_left 2 hm0_pair
      _ = 16 := rfl
  · dsimp only [bfFold4Msg]
    rw [hm0_fold, hm1_fold, hm2_fold, hm3_fold]

end CommitGolfCandidate.CanopyProximity
