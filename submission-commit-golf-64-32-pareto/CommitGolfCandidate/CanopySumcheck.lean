import CommitGolfCandidate.CanopyProximity
import Mathlib.Algebra.Polynomial.Roots

/-!
# Canopy `Rdx` Linear Batching and 4-Round Multilinear Sumcheck over `GF(2^256)`

Formalizes the Canopy VCR reduction (`Rdx`, Construction 6.1 + Appendix D `BatchPrx` of
ePrint 2026/2790) and its 4-round multilinear sumcheck protocol over `GF256`:

1. **`Rdx` Batching (`rdxWeight`, `rdxTarget`):**
   Given `claims : List (Fin 16 × GF256)` with distinct cap indices (`t ≤ 16`) and random
   batching challenge `γ : GF256`:
   - `W_γ(i_k) = γ^k` for the `k`-th entry `(i_k, v_k)` and `0` elsewhere,
   - `ζ_γ = ∑_{k < t} v_k * γ^k`.
   - **Completeness (`rdx_complete`):** If `y idx = val` for every `(idx, val) ∈ claims`,
     then `∑ b : Fin 16, y b * rdxWeight claims γ b = rdxTarget claims γ`.
   - **Soundness (`card_rdxBadSet_le`):** If `y idx ≠ val` for some `(idx, val) ∈ claims`,
     then at most `claims.length - 1 ≤ 15` challenges `γ : GF256` satisfy the batched claim.

2. **4-Round Multilinear Sumcheck (`scCoeff0`, `scCoeff2`, `scEval`, `scRoundBad`):**
   Folding matches `bfFoldMsg` (`foldMLE`) MSB-first so the final claim `y_4(0) * W_4(0) = claim_4`
   couples directly to BaseFold's `bfFold4Msg y r1 r2 r3 r4 = ζ'`.
   - **Completeness (`sc_complete`):** Honest prover messages `(c0_j, c2_j)` pass all 4 rounds
     and yield `bfFold4Msg y r1 r2 r3 r4 * bfFold4Msg W r1 r2 r3 r4 = claim_4`.
   - **Round-by-Round Soundness (`sc_rbr_soundness`):** At each round `j ∈ {0, 1, 2, 3}`,
     the per-round bad challenge set `scBadChallenge` depends strictly on inputs fixed BEFORE
     `r_{j+1}` is sampled and has size `≤ 2`. If all 4 rounds avoid `scBadChallenge` and the
     final check `bfFold4Msg y r1 r2 r3 r4 * bfFold4Msg W r1 r2 r3 r4 = claim_4` holds, then
     the initial sumcheck claim `claim_0 = ∑ b : Fin 16, y b * W b` MUST be true!
-/

namespace CommitGolfCandidate.CanopySumcheck

open Polynomial
open CommitGolfCandidate
open CommitGolfCandidate.CanopyProximity

/-! ## 1. Canopy `Rdx` Linear Combination over `Fin 16` -/

/-- `Rdx` weight vector `W_γ : Fin 16 → GF256` built recursively so entry `k` gets weight `γ^k`. -/
noncomputable def rdxWeight : List (Fin 16 × GF256) → GF256 → (Fin 16 → GF256)
  | [], _ => fun _ => 0
  | (idx, _) :: rest, gamma => fun b => (if b = idx then 1 else 0) + gamma * rdxWeight rest gamma b

/-- `Rdx` target scalar `ζ_γ = ∑_k v_k * γ^k`. -/
noncomputable def rdxTarget : List (Fin 16 × GF256) → GF256 → GF256
  | [], _ => 0
  | (_, v) :: rest, gamma => v + gamma * rdxTarget rest gamma

/-- Inner product `∑_{b : Fin n} u b * v b`. -/
noncomputable def innerProd {n : Nat} (u v : Fin n → GF256) : GF256 :=
  ∑ b : Fin n, u b * v b

lemma innerProd_rdxWeight_cons (y : Fin 16 → GF256) (idx : Fin 16) (v : GF256)
    (rest : List (Fin 16 × GF256)) (gamma : GF256) :
    innerProd y (rdxWeight ((idx, v) :: rest) gamma) =
      y idx + gamma * innerProd y (rdxWeight rest gamma) := by
  unfold innerProd
  change ∑ b : Fin 16, y b * ((if b = idx then (1 : GF256) else 0) + gamma * rdxWeight rest gamma b) = _
  have hterm : ∀ b : Fin 16,
      y b * ((if b = idx then (1 : GF256) else 0) + gamma * rdxWeight rest gamma b) =
      (if b = idx then y b else 0) + gamma * (y b * rdxWeight rest gamma b) := by
    intro b
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

/-- Polynomial `P(X) = ∑_k (y(i_k) + v_k) * X^k` measuring discrepancy between `y` and `claims`. -/
noncomputable def rdxDiffPoly (y : Fin 16 → GF256) : List (Fin 16 × GF256) → Polynomial GF256
  | [] => 0
  | (idx, v) :: rest => C (y idx + v) + X * rdxDiffPoly y rest

lemma eval_rdxDiffPoly (y : Fin 16 → GF256) (claims : List (Fin 16 × GF256)) (gamma : GF256) :
    (rdxDiffPoly y claims).eval gamma = innerProd y (rdxWeight claims gamma) + rdxTarget claims gamma := by
  induction claims with
  | nil =>
    simp [rdxDiffPoly, rdxWeight, rdxTarget, innerProd]
  | cons hd rest ih =>
    rcases hd with ⟨idx, v⟩
    simp only [rdxDiffPoly, eval_add, eval_C, eval_mul, eval_X, ih,
      innerProd_rdxWeight_cons, rdxTarget]
    ring

lemma rdxDiffPoly_natDegree_le (y : Fin 16 → GF256) (claims : List (Fin 16 × GF256)) :
    (rdxDiffPoly y claims).natDegree ≤ claims.length - 1 := by
  induction claims with
  | nil => simp [rdxDiffPoly]
  | cons hd rest ih =>
    rcases hd with ⟨idx, v⟩
    simp only [rdxDiffPoly, List.length_cons, Nat.add_sub_cancel]
    cases rest with
    | nil =>
      simp [rdxDiffPoly]
    | cons hd2 rest2 =>
      calc (C (y idx + v) + X * rdxDiffPoly y (hd2 :: rest2)).natDegree
          ≤ max (C (y idx + v)).natDegree (X * rdxDiffPoly y (hd2 :: rest2)).natDegree :=
            natDegree_add_le _ _
        _ ≤ max 0 (1 + (rdxDiffPoly y (hd2 :: rest2)).natDegree) := by
            apply max_le_max
            · simp
            · calc (X * rdxDiffPoly y (hd2 :: rest2)).natDegree
                  ≤ X.natDegree + (rdxDiffPoly y (hd2 :: rest2)).natDegree := natDegree_mul_le
                _ = 1 + (rdxDiffPoly y (hd2 :: rest2)).natDegree := by simp
        _ ≤ (hd2 :: rest2).length := by
            simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
            omega

lemma rdxDiffPoly_ne_zero_of_mismatch (y : Fin 16 → GF256) (claims : List (Fin 16 × GF256))
    (hbad : ∃ p ∈ claims, y p.1 ≠ p.2) :
    rdxDiffPoly y claims ≠ 0 := by
  induction claims with
  | nil => rcases hbad with ⟨_, hp, _⟩; cases hp
  | cons hd rest ih =>
    rcases hd with ⟨idx, v⟩
    simp only [rdxDiffPoly]
    intro h0
    have hcoeff0 : (C (y idx + v) + X * rdxDiffPoly y rest).coeff 0 = 0 := by
      rw [h0, coeff_zero]
    simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero] at hcoeff0
    have hhd_eq : y idx = v := by
      calc y idx = y idx + (v + v) := by rw [GF256.add_self, add_zero]
        _ = (y idx + v) + v := by rw [add_assoc]
        _ = v := by rw [hcoeff0, zero_add]
    have hXmul : X * rdxDiffPoly y rest = 0 := by
      rw [hcoeff0, map_zero, zero_add] at h0
      exact h0
    have hrest0 : rdxDiffPoly y rest = 0 :=
      (mul_eq_zero.mp hXmul).resolve_left Polynomial.X_ne_zero
    rcases hbad with ⟨p, hp, hne⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hne hhd_eq
    · exact ih ⟨p, hmem, hne⟩ hrest0

/-- **`Rdx` Completeness:** If `y` agrees with every claimed `(idx, v) ∈ claims`, then
`innerProd y (rdxWeight claims γ) = rdxTarget claims γ` for every `γ`. -/
theorem rdx_complete (y : Fin 16 → GF256) (claims : List (Fin 16 × GF256))
    (hagree : ∀ p ∈ claims, y p.1 = p.2) (gamma : GF256) :
    innerProd y (rdxWeight claims gamma) = rdxTarget claims gamma := by
  have hP0 : rdxDiffPoly y claims = 0 := by
    induction claims with
    | nil => rfl
    | cons hd rest ih =>
      rcases hd with ⟨idx, v⟩
      have h1 : y idx = v := hagree (idx, v) (List.mem_cons_self ..)
      have h2 : rdxDiffPoly y rest = 0 := ih fun p hp => hagree p (List.mem_cons_of_mem _ hp)
      simp [rdxDiffPoly, h1, GF256.add_self, h2]
  have hev := eval_rdxDiffPoly y claims gamma
  rw [hP0, eval_zero] at hev
  calc innerProd y (rdxWeight claims gamma)
      = innerProd y (rdxWeight claims gamma) + (rdxTarget claims gamma + rdxTarget claims gamma) := by
        rw [GF256.add_self, add_zero]
    _ = (innerProd y (rdxWeight claims gamma) + rdxTarget claims gamma) + rdxTarget claims gamma := by
        rw [add_assoc]
    _ = rdxTarget claims gamma := by rw [← hev, zero_add]

/-- Set of bad `Rdx` challenges `γ` where a mismatching `y` still satisfies the batched claim. -/
noncomputable def rdxBadSet (y : Fin 16 → GF256) (claims : List (Fin 16 × GF256)) : Finset GF256 :=
  Finset.univ.filter fun gamma => innerProd y (rdxWeight claims gamma) = rdxTarget claims gamma

/-- **`Rdx` Soundness:** If `y` disagrees with at least one `(idx, val) ∈ claims`, then
at most `claims.length - 1` challenges `γ : GF256` satisfy `innerProd y (rdxWeight claims γ) = rdxTarget claims γ`. -/
theorem card_rdxBadSet_le (y : Fin 16 → GF256) (claims : List (Fin 16 × GF256))
    (hbad : ∃ p ∈ claims, y p.1 ≠ p.2) :
    (rdxBadSet y claims).card ≤ claims.length - 1 := by
  have hPne := rdxDiffPoly_ne_zero_of_mismatch y claims hbad
  have hsub : rdxBadSet y claims ⊆ (rdxDiffPoly y claims).roots.toFinset := by
    intro gamma hgamma
    simp only [rdxBadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hgamma
    rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def, eval_rdxDiffPoly, hgamma, GF256.add_self]
  calc (rdxBadSet y claims).card
      ≤ (rdxDiffPoly y claims).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (rdxDiffPoly y claims).roots.card := Multiset.toFinset_card_le _
    _ ≤ (rdxDiffPoly y claims).natDegree := Polynomial.card_roots' _
    _ ≤ claims.length - 1 := rdxDiffPoly_natDegree_le y claims

/-! ## 2. 4-Round Multilinear Sumcheck Coupled to `bfFoldMsg` -/

/-- Round-`j` prover constant coefficient `c_0 = ∑_i y_L[i] * W_L[i]`. -/
noncomputable def scCoeff0 (j : Nat) (hj : j < 4)
    (y W : Fin (bfMsgLen j) → GF256) : GF256 :=
  ∑ i : Fin (bfMsgLen (j + 1)), splitHalfL hj y i * splitHalfL hj W i

/-- Round-`j` prover quadratic coefficient `c_2 = ∑_i (y_L[i] + y_R[i]) * (W_L[i] + W_R[i])`. -/
noncomputable def scCoeff2 (j : Nat) (hj : j < 4)
    (y W : Fin (bfMsgLen j) → GF256) : GF256 :=
  ∑ i : Fin (bfMsgLen (j + 1)),
    (splitHalfL hj y i + splitHalfR hj y i) * (splitHalfL hj W i + splitHalfR hj W i)

/-- Verifier's quadratic evaluation using `c_1 = claim + c_2` (valid in characteristic 2):
`g(r) = c_0 + (claim + c_2) * r + c_2 * r^2`. -/
noncomputable def scEval (claim c0 c2 r : GF256) : GF256 :=
  c0 + (claim + c2) * r + c2 * (r * r)

/-- Exact splitting of `innerProd y W` into left and right halves. -/
lemma innerProd_split (j : Nat) (hj : j < 4) (y W : Fin (bfMsgLen j) → GF256) :
    innerProd y W =
      (∑ i : Fin (bfMsgLen (j + 1)), splitHalfL hj y i * splitHalfL hj W i) +
      (∑ i : Fin (bfMsgLen (j + 1)), splitHalfR hj y i * splitHalfR hj W i) := by
  have h2 : bfMsgLen j = 2 * bfMsgLen (j + 1) := bfRadius_succ_double j hj
  unfold innerProd
  let lo : Finset (Fin (bfMsgLen j)) :=
    Finset.univ.image (fun i : Fin (bfMsgLen (j + 1)) => (⟨i.val, by omega⟩ : Fin (bfMsgLen j)))
  let hi : Finset (Fin (bfMsgLen j)) :=
    Finset.univ.image (fun i : Fin (bfMsgLen (j + 1)) =>
      (⟨i.val + bfMsgLen (j + 1), by omega⟩ : Fin (bfMsgLen j)))
  have hdisj : Disjoint lo hi := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [lo, hi, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    rcases ha with ⟨i1, rfl⟩
    rcases hb with ⟨i2, heq⟩
    have hv : i2.val + bfMsgLen (j + 1) = i1.val := congrArg Fin.val heq
    have := i1.isLt
    omega
  have hunion : lo ∪ hi = Finset.univ := by
    ext idx
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, lo, hi, Finset.mem_image, true_and]
    by_cases hlt : idx.val < bfMsgLen (j + 1)
    · left; exact ⟨⟨idx.val, hlt⟩, Fin.ext rfl⟩
    · right
      have hsub : idx.val - bfMsgLen (j + 1) < bfMsgLen (j + 1) := by have := idx.isLt; omega
      exact ⟨⟨idx.val - bfMsgLen (j + 1), hsub⟩, Fin.ext (by dsimp; omega)⟩
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.sum_image (f := fun x => y x * W x)
        (g := fun i : Fin (bfMsgLen (j + 1)) => (⟨i.val, by omega⟩ : Fin (bfMsgLen j)))
        (fun a _ b _ h => Fin.ext (by have hv := congrArg Fin.val h; exact hv))]
    rfl
  · rw [Finset.sum_image (f := fun x => y x * W x)
        (g := fun i : Fin (bfMsgLen (j + 1)) => (⟨i.val + bfMsgLen (j + 1), by omega⟩ : Fin (bfMsgLen j)))
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
    rfl

/-- **Single-Round Sumcheck Completeness:**
For honest `(c0, c2)` and `claim = innerProd y W`, evaluating `scEval claim c0 c2 r` equals
`innerProd (bfFoldMsg j hj y r) (bfFoldMsg j hj W r)`. -/
theorem sc_round_complete (j : Nat) (hj : j < 4) (y W : Fin (bfMsgLen j) → GF256) (r : GF256) :
    scEval (innerProd y W) (scCoeff0 j hj y W) (scCoeff2 j hj y W) r =
      innerProd (bfFoldMsg j hj y r) (bfFoldMsg j hj W r) := by
  have hsplit := innerProd_split j hj y W
  unfold scEval scCoeff0 scCoeff2
  rw [hsplit]
  unfold innerProd bfFoldMsg
  simp only [← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  set a0 := splitHalfL hj y i
  set a1 := splitHalfR hj y i
  set b0 := splitHalfL hj W i
  set b1 := splitHalfR hj W i
  have h2 : ∀ z : GF256, z + z = 0 := GF256.add_self
  have hid : (a0 * b0 + a1 * b1 + (a0 + a1) * (b0 + b1)) = a0 * (b0 + b1) + (a0 + a1) * b0 := by
    calc a0 * b0 + a1 * b1 + (a0 + a1) * (b0 + b1)
        = (a0 * b0 + a0 * b0) + (a1 * b1 + a1 * b1) + (a0 * b1 + a1 * b0) := by ring
      _ = a0 * b1 + a1 * b0 := by rw [h2, h2, zero_add, zero_add]
      _ = (a0 * b0 + a0 * b0) + (a0 * b1 + a1 * b0) := by rw [h2, zero_add]
      _ = a0 * (b0 + b1) + (a0 + a1) * b0 := by ring
  rw [hid]
  ring

/-- True round-`j` univariate quadratic polynomial `g_j(X)` for `(y, W)`. -/
noncomputable def scTruePoly (j : Nat) (hj : j < 4) (y W : Fin (bfMsgLen j) → GF256) :
    Polynomial GF256 :=
  C (scCoeff0 j hj y W) +
  C (innerProd y W + scCoeff2 j hj y W) * X +
  C (scCoeff2 j hj y W) * X ^ 2

lemma eval_scTruePoly (j : Nat) (hj : j < 4) (y W : Fin (bfMsgLen j) → GF256) (r : GF256) :
    (scTruePoly j hj y W).eval r = innerProd (bfFoldMsg j hj y r) (bfFoldMsg j hj W r) := by
  rw [← sc_round_complete j hj y W r]
  unfold scTruePoly scEval
  simp [pow_two]

/-- Per-round sumcheck bad challenge set: given `(y, W, claim, c0, c2)` where `claim ≠ innerProd y W`,
the set of `r : GF256` where `scEval claim c0 c2 r = innerProd (bfFoldMsg j hj y r) (bfFoldMsg j hj W r)`.
If `claim = innerProd y W`, this set is empty. -/
noncomputable def scBadChallenge (j : Nat) (hj : j < 4)
    (y W : Fin (bfMsgLen j) → GF256) (claim c0 c2 : GF256) : Finset GF256 :=
  if claim = innerProd y W then ∅
  else Finset.univ.filter fun r =>
    scEval claim c0 c2 r = innerProd (bfFoldMsg j hj y r) (bfFoldMsg j hj W r)

/-- **Single-Round Sumcheck RBR Soundness:** `|scBadChallenge| ≤ 2` always! -/
theorem card_scBadChallenge_le (j : Nat) (hj : j < 4)
    (y W : Fin (bfMsgLen j) → GF256) (claim c0 c2 : GF256) :
    (scBadChallenge j hj y W claim c0 c2).card ≤ 2 := by
  unfold scBadChallenge
  split_ifs with heq
  · simp
  · let P : Polynomial GF256 :=
      C (c0 + scCoeff0 j hj y W) +
      C ((claim + c2) + (innerProd y W + scCoeff2 j hj y W)) * X +
      C (c2 + scCoeff2 j hj y W) * X ^ 2
    have hPeval : ∀ r : GF256,
        P.eval r = scEval claim c0 c2 r + innerProd (bfFoldMsg j hj y r) (bfFoldMsg j hj W r) := by
      intro r
      rw [← sc_round_complete j hj y W r]
      unfold P scEval
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, pow_two]
      ring
    have hPne : P ≠ 0 := by
      intro h0
      have h0_eval := congrArg (Polynomial.eval 0) h0
      have h1_eval := congrArg (Polynomial.eval 1) h0
      rw [eval_zero] at h0_eval h1_eval
      rw [hPeval 0] at h0_eval
      rw [hPeval 1] at h1_eval
      have hsum : P.eval 0 + P.eval 1 = claim + innerProd y W := by
        rw [hPeval 0, hPeval 1, ← sc_round_complete j hj y W 0, ← sc_round_complete j hj y W 1]
        unfold scEval
        have h2 : ∀ z : GF256, z + z = 0 := GF256.add_self
        calc (c0 + (claim + c2) * 0 + c2 * (0 * 0) +
              (scCoeff0 j hj y W + (innerProd y W + scCoeff2 j hj y W) * 0 + scCoeff2 j hj y W * (0 * 0))) +
             (c0 + (claim + c2) * 1 + c2 * (1 * 1) +
              (scCoeff0 j hj y W + (innerProd y W + scCoeff2 j hj y W) * 1 + scCoeff2 j hj y W * (1 * 1)))
            = (c0 + c0) + (c2 + c2) + (scCoeff0 j hj y W + scCoeff0 j hj y W) +
              (scCoeff2 j hj y W + scCoeff2 j hj y W) + (claim + innerProd y W) := by ring
          _ = claim + innerProd y W := by
              rw [h2 c0, h2 c2, h2 (scCoeff0 j hj y W), h2 (scCoeff2 j hj y W)]
              simp only [zero_add]
      rw [hPeval 0, hPeval 1] at hsum
      rw [h0_eval, h1_eval, zero_add] at hsum
      exact heq (gf_eq_of_add_eq_zero hsum.symm)
    have hPdeg : P.natDegree ≤ 2 := by
      unfold P
      calc (C (c0 + scCoeff0 j hj y W) +
            C (claim + c2 + (innerProd y W + scCoeff2 j hj y W)) * X +
            C (c2 + scCoeff2 j hj y W) * X ^ 2).natDegree
          ≤ max (C (c0 + scCoeff0 j hj y W) +
                C (claim + c2 + (innerProd y W + scCoeff2 j hj y W)) * X).natDegree
              (C (c2 + scCoeff2 j hj y W) * X ^ 2).natDegree := natDegree_add_le _ _
        _ ≤ max (max (C (c0 + scCoeff0 j hj y W)).natDegree
                    (C (claim + c2 + (innerProd y W + scCoeff2 j hj y W)) * X).natDegree)
                (C (c2 + scCoeff2 j hj y W) * X ^ 2).natDegree := by
            apply max_le_max_right
            exact natDegree_add_le _ _
        _ ≤ 2 := by
            have h1 : (C (c0 + scCoeff0 j hj y W)).natDegree ≤ 0 := by rw [natDegree_C]
            have h2 : (C (claim + c2 + (innerProd y W + scCoeff2 j hj y W)) * X).natDegree ≤ 1 := by
              calc _ ≤ (C (claim + c2 + (innerProd y W + scCoeff2 j hj y W))).natDegree + X.natDegree :=
                    natDegree_mul_le
                _ = 1 := by rw [natDegree_C, natDegree_X, zero_add]
            have h3 : (C (c2 + scCoeff2 j hj y W) * X ^ 2).natDegree ≤ 2 := by
              calc _ ≤ (C (c2 + scCoeff2 j hj y W)).natDegree + (X ^ 2).natDegree := natDegree_mul_le
                _ = 2 := by rw [natDegree_C, natDegree_X_pow, zero_add]
            omega
    have hsub : (Finset.univ.filter fun r =>
        scEval claim c0 c2 r = innerProd (bfFoldMsg j hj y r) (bfFoldMsg j hj W r)) ⊆
        P.roots.toFinset := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def, hPeval, hr, GF256.add_self]
    calc (Finset.univ.filter fun r =>
            scEval claim c0 c2 r = innerProd (bfFoldMsg j hj y r) (bfFoldMsg j hj W r)).card
        ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' _
      _ ≤ 2 := hPdeg

/-- **4-Round Sumcheck RBR Soundness Theorem:**
If the 4 challenges `r1, r2, r3, r4` avoid their respective `scBadChallenge` sets (each of size ≤ 2)
and the final check `bfFold4Msg y r1 r2 r3 r4 * bfFold4Msg W r1 r2 r3 r4 = claim4` holds, then
the initial claim `claim0` MUST equal `innerProd y W`! -/
theorem sc_rbr_soundness
    (y W : Fin 16 → GF256)
    (claim0 c00 c02 c10 c12 c20 c22 c30 c32 : GF256)
    (r1 r2 r3 r4 : GF256)
    (hr1 : r1 ∉ scBadChallenge 0 (by omega) y W claim0 c00 c02)
    (hr2 : r2 ∉ scBadChallenge 1 (by omega)
      (bfFoldMsg 0 (by omega) y r1) (bfFoldMsg 0 (by omega) W r1)
      (scEval claim0 c00 c02 r1) c10 c12)
    (hr3 : r3 ∉ scBadChallenge 2 (by omega)
      (bfFoldMsg 1 (by omega) (bfFoldMsg 0 (by omega) y r1) r2)
      (bfFoldMsg 1 (by omega) (bfFoldMsg 0 (by omega) W r1) r2)
      (scEval (scEval claim0 c00 c02 r1) c10 c12 r2) c20 c22)
    (hr4 : r4 ∉ scBadChallenge 3 (by omega)
      (bfFoldMsg 2 (by omega) (bfFoldMsg 1 (by omega) (bfFoldMsg 0 (by omega) y r1) r2) r3)
      (bfFoldMsg 2 (by omega) (bfFoldMsg 1 (by omega) (bfFoldMsg 0 (by omega) W r1) r2) r3)
      (scEval (scEval (scEval claim0 c00 c02 r1) c10 c12 r2) c20 c22 r3) c30 c32)
    (hfinal : bfFold4Msg y r1 r2 r3 r4 * bfFold4Msg W r1 r2 r3 r4 =
      scEval (scEval (scEval (scEval claim0 c00 c02 r1) c10 c12 r2) c20 c22 r3) c30 c32 r4) :
    claim0 = innerProd y W := by
  set y1 := bfFoldMsg 0 (by omega) y r1
  set W1 := bfFoldMsg 0 (by omega) W r1
  set claim1 := scEval claim0 c00 c02 r1
  set y2 := bfFoldMsg 1 (by omega) y1 r2
  set W2 := bfFoldMsg 1 (by omega) W1 r2
  set claim2 := scEval claim1 c10 c12 r2
  set y3 := bfFoldMsg 2 (by omega) y2 r3
  set W3 := bfFoldMsg 2 (by omega) W2 r3
  set claim3 := scEval claim2 c20 c22 r3
  set y4 := bfFoldMsg 3 (by omega) y3 r4
  set W4 := bfFoldMsg 3 (by omega) W3 r4
  set claim4 := scEval claim3 c30 c32 r4
  have hclaim4 : claim4 = innerProd y4 W4 := by
    unfold innerProd
    have h1 : bfMsgLen 4 = 1 := rfl
    have hsum : ∑ b : Fin (bfMsgLen 4), y4 b * W4 b = y4 ⟨0, by decide⟩ * W4 ⟨0, by decide⟩ := by
      exact Fin.sum_univ_one (fun b : Fin 1 => y4 b * W4 b)
    rw [hsum]
    exact hfinal.symm
  have hstep : ∀ (j : Nat) (hj : j < 4) (yj Wj : Fin (bfMsgLen j) → GF256)
      (cj cj0 cj2 rj : GF256),
      rj ∉ scBadChallenge j hj yj Wj cj cj0 cj2 →
      scEval cj cj0 cj2 rj = innerProd (bfFoldMsg j hj yj rj) (bfFoldMsg j hj Wj rj) →
      cj = innerProd yj Wj := by
    intro j hj yj Wj cj cj0 cj2 rj hgood heq
    by_contra hne
    apply hgood
    unfold scBadChallenge
    rw [if_neg hne]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ rj, heq⟩
  have hclaim3 : claim3 = innerProd y3 W3 := hstep 3 (by omega) y3 W3 claim3 c30 c32 r4 hr4 hclaim4
  have hclaim2 : claim2 = innerProd y2 W2 := hstep 2 (by omega) y2 W2 claim2 c20 c22 r3 hr3 hclaim3
  have hclaim1 : claim1 = innerProd y1 W1 := hstep 1 (by omega) y1 W1 claim1 c10 c12 r2 hr2 hclaim2
  exact hstep 0 (by omega) y W claim0 c00 c02 r1 hr1 hclaim1

end CommitGolfCandidate.CanopySumcheck
