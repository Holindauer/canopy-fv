import CommitGolfCandidate.CanopyField
import Mathlib.Algebra.Polynomial.Roots

/-! # Foldable Additive Reed–Solomon Hierarchy (`RS[16 → 64]`) over `GF(2^256)`

This module formalizes the 5-level Cantor / Lin–Chung–Han additive Reed–Solomon
code hierarchy used by the Canopy sumcheck-based VCR + BaseFold compiler:

- Level `j = 0`: `k₀ = 16`, `n₀ = 64`, MDS distance `d₀ = 49`, proximity radius `e₀ = 16`
- Level `j = 1`: `k₁ = 8`,  `n₁ = 32`, MDS distance `d₁ = 25`, proximity radius `e₁ = 8`
- Level `j = 2`: `k₂ = 4`,  `n₂ = 16`, MDS distance `d₂ = 13`, proximity radius `e₂ = 4`
- Level `j = 3`: `k₃ = 2`,  `n₃ = 8`,  MDS distance `d₃ = 7`,  proximity radius `e₃ = 2`
- Level `j = 4`: `k₄ = 1`,  `n₄ = 4`,  MDS distance `d₄ = 4`,  proximity radius `e₄ = 1`

Key properties proved here (kernel-checked, zero `sorry`, no `native_decide`):
1. `bfEncode_linear`: `GF256`-linearity of every encoder `bfEncode j`.
2. `bfFold_encode`: exact compatibility between BaseFold codeword folding and
   multilinear extension folding (`bfFold j (bfEncode j msg) r = bfEncode (j+1) (foldMLE msg r)`).
3. `bfEncode_mds`: exact MDS minimum distance `d_min(RS_j) = n_j - k_j + 1` at all 5 levels
   via polynomial degree bounds and root counting (`Polynomial.card_roots'`).
4. `bfEncode_unique_decoding`: at most one codeword within Hamming distance `e_j = 2^(4-j)`. -/

namespace CommitGolfCandidate

open Polynomial

/-- Message length at BaseFold level `j ∈ {0, 1, 2, 3, 4}`: `k_j = 2^(4 - j)`. -/
def bfMsgLen (j : Nat) : Nat := 2 ^ (4 - j)

/-- Block length at BaseFold level `j ∈ {0, 1, 2, 3, 4}`: `n_j = 4 * 2^(4 - j)`. -/
def bfCodeLen (j : Nat) : Nat := 4 * 2 ^ (4 - j)

/-- Proximity radius at BaseFold level `j ∈ {0, 1, 2, 3, 4}`: `e_j = 2^(4 - j)`. -/
def bfRadius (j : Nat) : Nat := 2 ^ (4 - j)

/-- Embed a small natural number `< 2^256` into `GF256`. -/
def gfOfNat (n : Nat) : GF256 := ⟨BitVec.ofNat 256 n⟩

lemma gfOfNat_xor (a b : Nat) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    gfOfNat (a ^^^ b) = gfOfNat a + gfOfNat b := by
  rw [GF256.add_eq]
  unfold gfOfNat GF256.add
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ha hb)]

/-- Small carryless polynomial product on `Nat`, used for fast kernel proofs of
field identities whose degree stays well below `256`. -/
def natPolyMulFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    let cur := if b % 2 = 1 then a else 0
    cur ^^^ ((natPolyMulFuel fuel a (b / 2)) <<< 1)

lemma gf2Poly_natPolyMulFuel (fuel a b : Nat) (hb : b < 2 ^ fuel) :
    gf2Poly (natPolyMulFuel fuel a b) = gf2Poly a * gf2Poly b := by
  induction fuel generalizing b with
  | zero =>
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0
    simp [natPolyMulFuel, gf2Poly_zero]
  | succ fuel ih =>
    unfold natPolyMulFuel
    rw [gf2Poly_xor, gf2Poly_shiftLeft, ih (b / 2) (by
      rw [pow_succ'] at hb
      exact Nat.div_lt_of_lt_mul (by omega))]
    rw [gf2Poly_unfold b]
    have hpow : (X : Polynomial (ZMod 2)) ^ 1 = X := pow_one X
    rw [hpow, mul_add]
    congr 1
    · by_cases hodd : b % 2 = 1
      · simp [hodd]
      · simp [hodd, gf2Poly_zero]
    · ring

lemma gfOfNat_mul_eq_of_natPolyMul (fuel a b c : Nat)
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hc : c < 2 ^ 256)
    (hbf : b < 2 ^ fuel) (heq : natPolyMulFuel fuel a b = c) :
    gfOfNat a * gfOfNat b = gfOfNat c := by
  rw [GF256.mul_eq]
  apply GF256.equivAdjoinRoot.injective
  change GF256.toAdjoinRoot (GF256.mul (gfOfNat a) (gfOfNat b)) = GF256.toAdjoinRoot (gfOfNat c)
  rw [GF256.toAdjoinRoot_mul]
  unfold GF256.toAdjoinRoot gfOfNat
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]
  rw [← map_mul, ← gf2Poly_natPolyMulFuel fuel a b hbf, heq]

/-- Eliminated basis element `e_j` at each folding level `j ∈ {0, 1, 2, 3}`. -/
def bfElimNat : Nat → Nat
  | 0 => 0x1
  | 1 => 0x6
  | 2 => 0x12
  | 3 => 0x102
  | _ => 1

/-- Ordered `F2`-subspace basis for domain `D_j` (`6 - j` elements). -/
def bfBasisNat : Nat → List Nat
  | 0 => [0x20, 0x10, 0x8, 0x4, 0x2, 0x1]
  | 1 => [0x420, 0x110, 0x48, 0x14, 0x6]
  | 2 => [0x154f0, 0x1538, 0x14c, 0x12]
  | 3 => [0x11552f8, 0x1142c, 0x102]
  | _ => [0x10114022c, 0x10002]

/-- Subspace span helper: XOR of basis elements selected by bits of `idx`. -/
def xorSpan : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, idx => (if idx % 2 = 1 then b else 0) ^^^ xorSpan bs (idx / 2)

/-- Domain point `D_j[idx]` as a `Nat` (`< 2^34 < 2^256`). -/
def bfDomainNat (j idx : Nat) : Nat :=
  xorSpan (bfBasisNat j) idx

/-- Domain point `D_j[idx]` in `GF256`. -/
def bfDomain (j idx : Nat) : GF256 :=
  gfOfNat (bfDomainNat j idx)

/-- Twiddle basis generators `t_j` (`5 - j` elements) so `bfTwiddleNat j x = xorSpan ... x`. -/
def bfTwiddleBasisNat : Nat → List Nat
  | 0 => [0x20, 0x10, 0x8, 0x4, 0x2]
  | 1 => [0x1f0, 0x78, 0x1c, 0x6]
  | 2 => [0x17b8, 0x17c, 0x16]
  | _ => [0x1177c, 0x116]

/-- Twiddle `t_j[x]` as a `Nat` (`< 2^17`). -/
def bfTwiddleNat (j x : Nat) : Nat :=
  xorSpan (bfTwiddleBasisNat j) x

/-- Twiddle `t_j[x]` in `GF256`. -/
def bfTwiddle (j x : Nat) : GF256 :=
  gfOfNat (bfTwiddleNat j x)

lemma bfElim_ne_zero (j : Nat) : gfOfNat (bfElimNat j) ≠ 0 := by
  intro h
  have hbits : (gfOfNat (bfElimNat j)).bits.toNat = (0 : GF256).bits.toNat :=
    congrArg (fun z : GF256 => z.bits.toNat) h
  rw [GF256.zero_eq] at hbits
  match j with
  | 0 | 1 | 2 | 3 | _ + 4 =>
    simp [gfOfNat, bfElimNat] at hbits

/-- Kernel-checked basis identities for `e_j * t_j = half_domain_j` and
`t_j * (t_j + 1) = domain_{j+1}` on all basis generators. -/
private lemma bf_basis_elim_mul_twiddle :
    ∀ j < 4, ∀ x < 2 ^ (5 - j),
      natPolyMulFuel 18 (bfElimNat j) (bfTwiddleNat j x) = bfDomainNat j x := by
  decide

private lemma bf_basis_twiddle_quad :
    ∀ j < 4, ∀ x < 2 ^ (5 - j),
      natPolyMulFuel 18 (bfTwiddleNat j x) (bfTwiddleNat j x ^^^ 1) = bfDomainNat (j + 1) x := by
  decide

private lemma bf_domain_second_half :
    ∀ j < 4, ∀ x < 2 ^ (5 - j),
      bfDomainNat j (x + 2 ^ (5 - j)) = bfDomainNat j x ^^^ bfElimNat j := by
  decide

private lemma bf_domain_lt_pow64 :
    ∀ j ≤ 4, ∀ x < bfCodeLen j, bfDomainNat j x < 2 ^ 64 := by
  decide

private lemma bf_twiddle_lt_pow18 :
    ∀ j < 4, ∀ x < 2 ^ (5 - j), bfTwiddleNat j x < 2 ^ 18 := by
  decide

private lemma bf_elim_lt_pow64 : ∀ j < 4, bfElimNat j < 2 ^ 64 := by
  decide

private lemma bf_domainNat_injective_bool :
    ∀ j ≤ 4, ∀ x < bfCodeLen j, ∀ y < bfCodeLen j,
      bfDomainNat j x = bfDomainNat j y → x = y := by
  decide

private lemma pow64_lt_pow256 : (2 ^ 64 : Nat) < 2 ^ 256 :=
  Nat.pow_lt_pow_right (by omega) (by omega)

private lemma pow18_lt_pow256 : (2 ^ 18 : Nat) < 2 ^ 256 :=
  Nat.pow_lt_pow_right (by omega) (by omega)

lemma bfDomain_injective (j : Nat) (hj : j ≤ 4) :
    Function.Injective (fun x : Fin (bfCodeLen j) => bfDomain j x.val) := by
  intro x y hxy
  have hbits : (bfDomain j x.val).bits.toNat = (bfDomain j y.val).bits.toNat :=
    congrArg (fun z : GF256 => z.bits.toNat) hxy
  unfold bfDomain gfOfNat at hbits
  have hx := lt_trans (bf_domain_lt_pow64 j hj x.val x.isLt) pow64_lt_pow256
  have hy := lt_trans (bf_domain_lt_pow64 j hj y.val y.isLt) pow64_lt_pow256
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hbits
  exact Fin.ext (bf_domainNat_injective_bool j hj x.val x.isLt y.val y.isLt hbits)

lemma bfElim_mul_twiddle (j x : Nat) (hj : j < 4) (hx : x < 2 ^ (5 - j)) :
    gfOfNat (bfElimNat j) * bfTwiddle j x = bfDomain j x := by
  apply gfOfNat_mul_eq_of_natPolyMul 18
  · exact lt_trans (bf_elim_lt_pow64 j hj) pow64_lt_pow256
  · exact lt_trans (bf_twiddle_lt_pow18 j hj x hx) pow18_lt_pow256
  · have hcl : x < bfCodeLen j := by
      unfold bfCodeLen
      have : 2 ^ (5 - j) = 2 * 2 ^ (4 - j) := by
        rw [show 5 - j = (4 - j) + 1 by omega, pow_succ']
      omega
    exact lt_trans (bf_domain_lt_pow64 j (by omega) x hcl) pow64_lt_pow256
  · exact bf_twiddle_lt_pow18 j hj x hx
  · exact bf_basis_elim_mul_twiddle j hj x hx

lemma bfTwiddle_eq_div (j x : Nat) (hj : j < 4) (hx : x < 2 ^ (5 - j)) :
    bfTwiddle j x = (gfOfNat (bfElimNat j))⁻¹ * bfDomain j x := by
  have hne := bfElim_ne_zero j
  rw [← bfElim_mul_twiddle j x hj hx, inv_mul_cancel_left₀ hne]

lemma bfTwiddle_quad (j x : Nat) (hj : j < 4) (hx : x < 2 ^ (5 - j)) :
    bfTwiddle j x * (bfTwiddle j x + 1) = bfDomain (j + 1) x := by
  have ht18 := bf_twiddle_lt_pow18 j hj x hx
  have ht1 : bfTwiddleNat j x ^^^ 1 < 2 ^ 18 :=
    Nat.xor_lt_two_pow ht18 (by decide : 1 < 2 ^ 18)
  have h1 : bfTwiddle j x + 1 = gfOfNat (bfTwiddleNat j x ^^^ 1) := by
    have hone : (1 : GF256) = gfOfNat 1 := GF256.one_eq
    have h1lt : (1 : Nat) < 2 ^ 256 := lt_trans (by decide : 1 < 2 ^ 18) pow18_lt_pow256
    unfold bfTwiddle
    rw [hone, ← gfOfNat_xor _ _ (lt_trans ht18 pow18_lt_pow256) h1lt]
  rw [h1]
  apply gfOfNat_mul_eq_of_natPolyMul 18
  · exact lt_trans ht18 pow18_lt_pow256
  · exact lt_trans ht1 pow18_lt_pow256
  · have hcl : x < bfCodeLen (j + 1) := by
      unfold bfCodeLen
      have : 2 ^ (5 - j) = 4 * 2 ^ (4 - (j + 1)) := by
        have hsub : 5 - j = (4 - (j + 1)) + 2 := by omega
        rw [hsub, pow_add]; ring
      omega
    exact lt_trans (bf_domain_lt_pow64 (j + 1) (by omega) x hcl) pow64_lt_pow256
  · exact ht1
  · exact bf_basis_twiddle_quad j hj x hx

lemma bfDomain_second_half (j x : Nat) (hj : j < 4) (hx : x < 2 ^ (5 - j)) :
    bfDomain j (x + 2 ^ (5 - j)) = bfDomain j x + gfOfNat (bfElimNat j) := by
  unfold bfDomain
  rw [bf_domain_second_half j hj x hx]
  have hcl : x < bfCodeLen j := by
    unfold bfCodeLen
    have : 2 ^ (5 - j) = 2 * 2 ^ (4 - j) := by
      rw [show 5 - j = (4 - j) + 1 by omega, pow_succ']
    omega
  exact gfOfNat_xor _ _
    (lt_trans (bf_domain_lt_pow64 j (by omega) x hcl) pow64_lt_pow256)
    (lt_trans (bf_elim_lt_pow64 j hj) pow64_lt_pow256)

/-! ## Recursive BaseFold Encoder & Multilinear Folder -/

/-- Multilinear fold of a vector of length `2 * m` by challenge `r ∈ GF256`:
`(1 + r) * left + r * right = left + r * (left + right)`. -/
noncomputable def foldMLE {m : Nat} (v : Fin (2 * m) → GF256) (r : GF256) : Fin m → GF256 :=
  fun i => v ⟨i.val, by omega⟩ + r * (v ⟨i.val, by omega⟩ + v ⟨i.val + m, by omega⟩)

/-- Helper: split a vector of length `2^(4 - j)` (`j < 4`) into its left and right halves. -/
def splitHalfL {j : Nat} (hj : j < 4) (msg : Fin (bfMsgLen j) → GF256) :
    Fin (bfMsgLen (j + 1)) → GF256 :=
  fun i => msg ⟨i.val, by
    unfold bfMsgLen at i ⊢
    have hpow : 2 ^ (4 - j) = 2 * 2 ^ (4 - (j + 1)) := by
      rw [show 4 - j = (4 - (j + 1)) + 1 by omega, pow_succ']
    omega⟩

def splitHalfR {j : Nat} (hj : j < 4) (msg : Fin (bfMsgLen j) → GF256) :
    Fin (bfMsgLen (j + 1)) → GF256 :=
  fun i => msg ⟨i.val + bfMsgLen (j + 1), by
    unfold bfMsgLen at i ⊢
    have hpow : 2 ^ (4 - j) = 2 * 2 ^ (4 - (j + 1)) := by
      rw [show 4 - j = (4 - (j + 1)) + 1 by omega, pow_succ']
    omega⟩

/-- Fold a `bfMsgLen j`-vector by `r` into a `bfMsgLen (j+1)`-vector. -/
noncomputable def bfFoldMsg (j : Nat) (hj : j < 4) (msg : Fin (bfMsgLen j) → GF256) (r : GF256) :
    Fin (bfMsgLen (j + 1)) → GF256 :=
  fun i =>
    let l := splitHalfL hj msg i
    let rh := splitHalfR hj msg i
    l + r * (l + rh)

/-- Recursive Cantor/LCH additive RS encoder `Enc_j : GF256^(2^(4-j)) → GF256^(4 * 2^(4-j))`. -/
noncomputable def bfEncode : (j : Nat) → (Fin (bfMsgLen j) → GF256) → (Fin (bfCodeLen j) → GF256)
  | j, msg =>
    if hj : j < 4 then
      let c0 := bfEncode (j + 1) (splitHalfL hj msg)
      let c1 := bfEncode (j + 1) (splitHalfR hj msg)
      let half := bfCodeLen (j + 1)
      fun idx =>
        if hlo : idx.val < half then
          c0 ⟨idx.val, hlo⟩ + bfTwiddle j idx.val * c1 ⟨idx.val, hlo⟩
        else
          have hsub : idx.val - half < half := by
            have hidx := idx.isLt
            dsimp only [half] at hlo ⊢
            unfold bfCodeLen at hidx ⊢
            have hpow : 2 ^ (4 - j) = 2 * 2 ^ (4 - (j + 1)) := by
              rw [show 4 - j = (4 - (j + 1)) + 1 by omega, pow_succ']
            omega
          (c0 ⟨idx.val - half, hsub⟩ + bfTwiddle j (idx.val - half) * c1 ⟨idx.val - half, hsub⟩) +
            c1 ⟨idx.val - half, hsub⟩
    else
      fun _ => msg ⟨0, by unfold bfMsgLen; positivity⟩
termination_by j _ => 4 - j
decreasing_by all_goals omega

lemma bfCodeLen_succ (j : Nat) (hj : j < 4) :
    bfCodeLen j = 2 * bfCodeLen (j + 1) := by
  unfold bfCodeLen
  have hpow : 2 ^ (4 - j) = 2 * 2 ^ (4 - (j + 1)) := by
    rw [show 4 - j = (4 - (j + 1)) + 1 by omega, pow_succ']
  omega

lemma bfCodeLen_next_eq_pow (j : Nat) (hj : j < 4) :
    bfCodeLen (j + 1) = 2 ^ (5 - j) := by
  unfold bfCodeLen
  have hsub : 5 - j = (4 - (j + 1)) + 2 := by omega
  rw [hsub, pow_add]
  ring

/-- BaseFold single-pair folding formula at level `j < 4`, coset index `x < n_{j+1}`:
given `(L, R)`, recovers `p₁ = L + R`, `p₀ = L + t_j[x] * p₁`, and outputs
`(1 + r) * p₀ + r * p₁ = p₀ + r * (p₀ + p₁)`. -/
noncomputable def bfFoldPair (j x : Nat) (L R r : GF256) : GF256 :=
  let p1 := L + R
  let p0 := L + bfTwiddle j x * p1
  p0 + r * (p0 + p1)

/-- Full codeword fold `bfFold j : GF256^(n_j) → GF256 → GF256^(n_{j+1})`. -/
noncomputable def bfFold (j : Nat) (hj : j < 4) (code : Fin (bfCodeLen j) → GF256) (r : GF256) :
    Fin (bfCodeLen (j + 1)) → GF256 :=
  fun x =>
    have h2 : bfCodeLen j = 2 * bfCodeLen (j + 1) := bfCodeLen_succ j hj
    let L := code ⟨x.val, by omega⟩
    let R := code ⟨x.val + bfCodeLen (j + 1), by omega⟩
    bfFoldPair j x.val L R r

lemma bfEncode_step_lo {j : Nat} (hj : j < 4) (msg : Fin (bfMsgLen j) → GF256)
    (idx : Fin (bfCodeLen j)) (hlo : idx.val < bfCodeLen (j + 1)) :
    bfEncode j msg idx =
      bfEncode (j + 1) (splitHalfL hj msg) ⟨idx.val, hlo⟩ +
        bfTwiddle j idx.val * bfEncode (j + 1) (splitHalfR hj msg) ⟨idx.val, hlo⟩ := by
  rw [bfEncode, dite_eq_left hj]
  exact dite_eq_left hlo

lemma bfEncode_step_hi {j : Nat} (hj : j < 4) (msg : Fin (bfMsgLen j) → GF256)
    (idx : Fin (bfCodeLen j)) (hlo : ¬ idx.val < bfCodeLen (j + 1))
    (hsub : idx.val - bfCodeLen (j + 1) < bfCodeLen (j + 1)) :
    bfEncode j msg idx =
      bfEncode (j + 1) (splitHalfL hj msg) ⟨idx.val - bfCodeLen (j + 1), hsub⟩ +
        bfTwiddle j (idx.val - bfCodeLen (j + 1)) *
          bfEncode (j + 1) (splitHalfR hj msg) ⟨idx.val - bfCodeLen (j + 1), hsub⟩ +
        bfEncode (j + 1) (splitHalfR hj msg) ⟨idx.val - bfCodeLen (j + 1), hsub⟩ := by
  rw [bfEncode, dite_eq_left hj]
  exact dite_eq_right hlo

lemma bfEncode_ge_four {j : Nat} (hj : ¬ j < 4) (msg : Fin (bfMsgLen j) → GF256)
    (idx : Fin (bfCodeLen j)) :
    bfEncode j msg idx = msg ⟨0, by unfold bfMsgLen; positivity⟩ := by
  rw [bfEncode, dite_eq_right hj]

/-- Codeword linearity: `bfEncode j` is additive and `GF256`-homogeneous. -/
theorem bfEncode_add (j : Nat) (m₁ m₂ : Fin (bfMsgLen j) → GF256) :
    bfEncode j (fun i => m₁ i + m₂ i) = fun idx => bfEncode j m₁ idx + bfEncode j m₂ idx := by
  by_cases hj : j < 4
  · funext idx
    have ihL := bfEncode_add (j + 1) (splitHalfL hj m₁) (splitHalfL hj m₂)
    have ihR := bfEncode_add (j + 1) (splitHalfR hj m₁) (splitHalfR hj m₂)
    have hL : splitHalfL hj (fun i => m₁ i + m₂ i) =
        fun i => splitHalfL hj m₁ i + splitHalfL hj m₂ i := rfl
    have hR : splitHalfR hj (fun i => m₁ i + m₂ i) =
        fun i => splitHalfR hj m₁ i + splitHalfR hj m₂ i := rfl
    by_cases hlo : idx.val < bfCodeLen (j + 1)
    · rw [bfEncode_step_lo hj _ idx hlo, bfEncode_step_lo hj _ idx hlo,
          bfEncode_step_lo hj _ idx hlo, hL, hR, ihL, ihR]
      ring
    · have h2 := bfCodeLen_succ j hj
      have hsub : idx.val - bfCodeLen (j + 1) < bfCodeLen (j + 1) := by have := idx.isLt; omega
      rw [bfEncode_step_hi hj _ idx hlo hsub, bfEncode_step_hi hj _ idx hlo hsub,
          bfEncode_step_hi hj _ idx hlo hsub, hL, hR, ihL, ihR]
      ring
  · funext idx
    rw [bfEncode_ge_four hj, bfEncode_ge_four hj, bfEncode_ge_four hj]
termination_by 4 - j
decreasing_by all_goals omega

theorem bfEncode_smul (j : Nat) (a : GF256) (m : Fin (bfMsgLen j) → GF256) :
    bfEncode j (fun i => a * m i) = fun idx => a * bfEncode j m idx := by
  by_cases hj : j < 4
  · funext idx
    have ihL := bfEncode_smul (j + 1) a (splitHalfL hj m)
    have ihR := bfEncode_smul (j + 1) a (splitHalfR hj m)
    have hL : splitHalfL hj (fun i => a * m i) = fun i => a * splitHalfL hj m i := rfl
    have hR : splitHalfR hj (fun i => a * m i) = fun i => a * splitHalfR hj m i := rfl
    by_cases hlo : idx.val < bfCodeLen (j + 1)
    · rw [bfEncode_step_lo hj _ idx hlo, bfEncode_step_lo hj _ idx hlo, hL, hR, ihL, ihR]
      ring
    · have h2 := bfCodeLen_succ j hj
      have hsub : idx.val - bfCodeLen (j + 1) < bfCodeLen (j + 1) := by have := idx.isLt; omega
      rw [bfEncode_step_hi hj _ idx hlo hsub, bfEncode_step_hi hj _ idx hlo hsub, hL, hR, ihL, ihR]
      ring
  · funext idx
    rw [bfEncode_ge_four hj, bfEncode_ge_four hj]
termination_by 4 - j
decreasing_by all_goals omega

theorem bfEncode_zero (j : Nat) :
    bfEncode j (fun _ => 0) = fun _ => 0 := by
  have h := bfEncode_smul j 0 (fun _ => 0)
  simpa using h

/-- Key BaseFold compatibility theorem: folding an encoded codeword by `r` equals
encoding the MLE-folded message `bfFoldMsg j hj msg r`. -/
theorem bfFold_encode (j : Nat) (hj : j < 4) (msg : Fin (bfMsgLen j) → GF256) (r : GF256) :
    bfFold j hj (bfEncode j msg) r = bfEncode (j + 1) (bfFoldMsg j hj msg r) := by
  funext x
  unfold bfFold bfFoldPair bfFoldMsg
  dsimp only
  have hlo : x.val < bfCodeLen (j + 1) := x.isLt
  have hhi : ¬ (x.val + bfCodeLen (j + 1) < bfCodeLen (j + 1)) := by omega
  have hsub : x.val + bfCodeLen (j + 1) - bfCodeLen (j + 1) = x.val := by omega
  rw [bfEncode, dif_pos hj]
  dsimp only
  rw [dif_pos hlo, dif_neg hhi]
  have hfin : (⟨x.val + bfCodeLen (j + 1) - bfCodeLen (j + 1), by omega⟩ : Fin (bfCodeLen (j + 1))) = x :=
    Fin.ext hsub
  simp only [hsub, hfin]
  set c0 := bfEncode (j + 1) (splitHalfL hj msg) x
  set c1 := bfEncode (j + 1) (splitHalfR hj msg) x
  have hp1 : (c0 + bfTwiddle j x.val * c1) + ((c0 + bfTwiddle j x.val * c1) + c1) = c1 := by
    have hself := GF256.add_self (c0 + bfTwiddle j x.val * c1)
    rw [← add_assoc, hself, zero_add]
  have hp0 : (c0 + bfTwiddle j x.val * c1) + bfTwiddle j x.val * c1 = c0 := by
    have hself := GF256.add_self (bfTwiddle j x.val * c1)
    rw [add_assoc, hself, add_zero]
  rw [hp1, hp0]
  have hlin : bfEncode (j + 1) (fun i => splitHalfL hj msg i + r * (splitHalfL hj msg i + splitHalfR hj msg i)) x =
      c0 + r * (c0 + c1) := by
    rw [bfEncode_add, bfEncode_smul, bfEncode_add]
  exact hlin.symm

/-! ## Polynomial Interpretation and MDS Minimum Distance at All 5 Levels -/

/-- Quadratic subspace quotient polynomial `φ_j(X) = (e_j⁻¹ X)(e_j⁻¹ X + 1)`. -/
noncomputable def bfQuotPoly (j : Nat) : Polynomial GF256 :=
  let u := C (gfOfNat (bfElimNat j))⁻¹ * X
  u * (u + 1)

private lemma bfQuotPoly_natDegree (j : Nat) : (bfQuotPoly j).natDegree = 2 := by
  unfold bfQuotPoly
  have hne : (gfOfNat (bfElimNat j))⁻¹ ≠ 0 := inv_ne_zero (bfElim_ne_zero j)
  have hdegU : (C (gfOfNat (bfElimNat j))⁻¹ * X : Polynomial GF256).natDegree = 1 := by
    rw [natDegree_C_mul_X _ hne]
  have hU_ne : (C (gfOfNat (bfElimNat j))⁻¹ * X : Polynomial GF256) ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [hdegU, natDegree_zero] at this
    omega
  have hdegU1 : (C (gfOfNat (bfElimNat j))⁻¹ * X + 1 : Polynomial GF256).natDegree = 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact hdegU
    · rw [natDegree_one, hdegU]; omega
  have hU1_ne : (C (gfOfNat (bfElimNat j))⁻¹ * X + 1 : Polynomial GF256) ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [hdegU1, natDegree_zero] at this
    omega
  rw [natDegree_mul hU_ne hU1_ne, hdegU, hdegU1]

/-- Polynomial `P_j(msg) ∈ GF256[X]` of degree `< 2^(4-j)` whose evaluation on `D_j`
equals `bfEncode j msg`. -/
noncomputable def bfPoly : (j : Nat) → (Fin (bfMsgLen j) → GF256) → Polynomial GF256
  | j, msg =>
    if hj : j < 4 then
      let p0 := bfPoly (j + 1) (splitHalfL hj msg)
      let p1 := bfPoly (j + 1) (splitHalfR hj msg)
      let u := C (gfOfNat (bfElimNat j))⁻¹ * X
      p0.comp (bfQuotPoly j) + u * p1.comp (bfQuotPoly j)
    else
      C (msg ⟨0, by unfold bfMsgLen; positivity⟩)
termination_by j _ => 4 - j
decreasing_by all_goals omega

theorem bfPoly_natDegree_lt (j : Nat) (hj : j ≤ 4) (msg : Fin (bfMsgLen j) → GF256) :
    (bfPoly j msg).natDegree < bfMsgLen j := by
  by_cases hlt : j < 4
  · rw [bfPoly, dif_pos hlt]
    dsimp only
    have ih0 := bfPoly_natDegree_lt (j + 1) (by omega) (splitHalfL hlt msg)
    have ih1 := bfPoly_natDegree_lt (j + 1) (by omega) (splitHalfR hlt msg)
    have hq := bfQuotPoly_natDegree j
    have hcomp0 : ((bfPoly (j + 1) (splitHalfL hlt msg)).comp (bfQuotPoly j)).natDegree < bfMsgLen j := by
      have hle := Polynomial.natDegree_comp_le (p := bfPoly (j + 1) (splitHalfL hlt msg)) (q := bfQuotPoly j)
      rw [hq] at hle
      unfold bfMsgLen at ih0 ⊢
      have hpow : 2 ^ (4 - j) = 2 * 2 ^ (4 - (j + 1)) := by
        rw [show 4 - j = (4 - (j + 1)) + 1 by omega, pow_succ']
      omega
    have hcomp1 : ((C (gfOfNat (bfElimNat j))⁻¹ * X) *
        (bfPoly (j + 1) (splitHalfR hlt msg)).comp (bfQuotPoly j)).natDegree < bfMsgLen j := by
      have hne : (gfOfNat (bfElimNat j))⁻¹ ≠ 0 := inv_ne_zero (bfElim_ne_zero j)
      have hdu : (C (gfOfNat (bfElimNat j))⁻¹ * X : Polynomial GF256).natDegree = 1 :=
        natDegree_C_mul_X _ hne
      have hle1 := Polynomial.natDegree_mul_le (p := C (gfOfNat (bfElimNat j))⁻¹ * X)
        (q := (bfPoly (j + 1) (splitHalfR hlt msg)).comp (bfQuotPoly j))
      have hle2 := Polynomial.natDegree_comp_le (p := bfPoly (j + 1) (splitHalfR hlt msg)) (q := bfQuotPoly j)
      rw [hdu] at hle1
      rw [hq] at hle2
      unfold bfMsgLen at ih1 ⊢
      have hpow : 2 ^ (4 - j) = 2 * 2 ^ (4 - (j + 1)) := by
        rw [show 4 - j = (4 - (j + 1)) + 1 by omega, pow_succ']
      omega
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hcomp0 hcomp1)
  · rw [bfPoly, dif_neg hlt, natDegree_C]
    unfold bfMsgLen; positivity
termination_by 4 - j
decreasing_by all_goals omega

theorem bfPoly_eval_eq_encode (j : Nat) (hj : j ≤ 4) (msg : Fin (bfMsgLen j) → GF256)
    (idx : Fin (bfCodeLen j)) :
    (bfPoly j msg).eval (bfDomain j idx.val) = bfEncode j msg idx := by
  by_cases hlt : j < 4
  · rw [bfPoly, dite_eq_left hlt]
    dsimp only
    simp only [eval_add, eval_mul, eval_comp, eval_C, eval_X]
    have hqeval : ∀ z : GF256, (bfQuotPoly j).eval z =
        ((gfOfNat (bfElimNat j))⁻¹ * z) * ((gfOfNat (bfElimNat j))⁻¹ * z + 1) := by
      intro z; simp [bfQuotPoly]
    rw [hqeval]
    have hpow := bfCodeLen_next_eq_pow j hlt
    by_cases hlo : idx.val < bfCodeLen (j + 1)
    · rw [bfEncode_step_lo hlt msg idx hlo]
      have hx : idx.val < 2 ^ (5 - j) := by omega
      have htw := (bfTwiddle_eq_div j idx.val hlt hx).symm
      rw [htw, bfTwiddle_quad j idx.val hlt hx]
      rw [bfPoly_eval_eq_encode (j + 1) (by omega) (splitHalfL hlt msg) ⟨idx.val, hlo⟩,
          bfPoly_eval_eq_encode (j + 1) (by omega) (splitHalfR hlt msg) ⟨idx.val, hlo⟩]
    · have h2 := bfCodeLen_succ j hlt
      have hx_lt : idx.val - bfCodeLen (j + 1) < bfCodeLen (j + 1) := by have := idx.isLt; omega
      rw [bfEncode_step_hi hlt msg idx hlo hx_lt]
      set x := idx.val - bfCodeLen (j + 1)
      have hx : x < 2 ^ (5 - j) := by omega
      have hidx_eq : idx.val = x + 2 ^ (5 - j) := by omega
      have hdom : (gfOfNat (bfElimNat j))⁻¹ * bfDomain j idx.val = bfTwiddle j x + 1 := by
        rw [hidx_eq, bfDomain_second_half j x hlt hx, mul_add,
            inv_mul_cancel₀ (bfElim_ne_zero j), ← bfTwiddle_eq_div j x hlt hx]
      rw [hdom]
      have hquad : (bfTwiddle j x + 1) * (bfTwiddle j x + 1 + 1) = bfDomain (j + 1) x := by
        have h11 : (1 : GF256) + 1 = 0 := GF256.add_self 1
        rw [add_assoc, h11, add_zero, mul_comm]
        exact bfTwiddle_quad j x hlt hx
      rw [hquad]
      rw [bfPoly_eval_eq_encode (j + 1) (by omega) (splitHalfL hlt msg) ⟨x, hx_lt⟩,
          bfPoly_eval_eq_encode (j + 1) (by omega) (splitHalfR hlt msg) ⟨x, hx_lt⟩]
      ring
  · rw [bfPoly, dite_eq_right hlt, bfEncode_ge_four hlt, eval_C]
termination_by 4 - j
decreasing_by all_goals omega

theorem bfEncode_injective (j : Nat) (hj : j ≤ 4) : Function.Injective (bfEncode j) := by
  intro m₁ m₂ h
  by_cases hlt : j < 4
  · have hpair : ∀ x : Fin (bfCodeLen (j + 1)),
        bfEncode (j + 1) (splitHalfL hlt m₁) x = bfEncode (j + 1) (splitHalfL hlt m₂) x ∧
        bfEncode (j + 1) (splitHalfR hlt m₁) x = bfEncode (j + 1) (splitHalfR hlt m₂) x := by
      intro x
      have h2 := bfCodeLen_succ j hlt
      have hxlo := congrFun h ⟨x.val, by omega⟩
      have hxhi := congrFun h ⟨x.val + bfCodeLen (j + 1), by omega⟩
      rw [bfEncode_step_lo hlt m₁ ⟨x.val, by omega⟩ x.isLt,
          bfEncode_step_lo hlt m₂ ⟨x.val, by omega⟩ x.isLt] at hxlo
      have hnot : ¬ (x.val + bfCodeLen (j + 1) < bfCodeLen (j + 1)) := by omega
      have hsublt : x.val + bfCodeLen (j + 1) - bfCodeLen (j + 1) < bfCodeLen (j + 1) := by
        have := x.isLt; omega
      rw [bfEncode_step_hi hlt m₁ ⟨x.val + bfCodeLen (j + 1), by omega⟩ hnot hsublt,
          bfEncode_step_hi hlt m₂ ⟨x.val + bfCodeLen (j + 1), by omega⟩ hnot hsublt] at hxhi
      have hsub : x.val + bfCodeLen (j + 1) - bfCodeLen (j + 1) = x.val := by omega
      simp only [hsub] at hxhi
      have hc1 : bfEncode (j + 1) (splitHalfR hlt m₁) x = bfEncode (j + 1) (splitHalfR hlt m₂) x := by
        have hadd := congrArg (fun z => (bfEncode (j + 1) (splitHalfL hlt m₁) x +
          bfTwiddle j x.val * bfEncode (j + 1) (splitHalfR hlt m₁) x) + z) hxhi
        rw [← add_assoc, GF256.add_self, zero_add] at hadd
        rw [hxlo, ← add_assoc, GF256.add_self, zero_add] at hadd
        exact hadd
      rw [hc1] at hxlo
      exact ⟨add_right_cancel hxlo, hc1⟩
    have hmL := bfEncode_injective (j + 1) (by omega) (funext fun x => (hpair x).1)
    have hmR := bfEncode_injective (j + 1) (by omega) (funext fun x => (hpair x).2)
    funext i
    have hpow : bfMsgLen j = 2 * bfMsgLen (j + 1) := by
      unfold bfMsgLen
      rw [show 4 - j = (4 - (j + 1)) + 1 by omega, pow_succ']
    by_cases hi : i.val < bfMsgLen (j + 1)
    · exact congrFun hmL ⟨i.val, hi⟩
    · have hisub : i.val - bfMsgLen (j + 1) < bfMsgLen (j + 1) := by have := i.isLt; omega
      have hr := congrFun hmR ⟨i.val - bfMsgLen (j + 1), hisub⟩
      unfold splitHalfR at hr
      have heq : (⟨i.val - bfMsgLen (j + 1) + bfMsgLen (j + 1), by have := i.isLt; omega⟩ : Fin (bfMsgLen j)) = i :=
        Fin.ext (by dsimp; omega)
      simpa only [heq] using hr
  · funext i
    have hj4 : j = 4 := by omega
    subst hj4
    have hi0 : i = ⟨0, by unfold bfMsgLen; decide⟩ := by
      apply Fin.ext
      have hlt1 : i.val < bfMsgLen 4 := i.isLt
      have h1 : bfMsgLen 4 = 1 := rfl
      dsimp
      omega
    subst hi0
    have h0 := congrFun h ⟨0, by unfold bfCodeLen; decide⟩
    rw [bfEncode_ge_four hlt, bfEncode_ge_four hlt] at h0
    exact h0
termination_by 4 - j
decreasing_by all_goals omega

/-- Hamming distance between two words of length `n` over `GF256`. -/
def hammingDist {n : Nat} (u v : Fin n → GF256) : Nat :=
  (Finset.univ.filter fun i : Fin n => u i ≠ v i).card

lemma hammingDist_symm {n : Nat} (u v : Fin n → GF256) :
    hammingDist u v = hammingDist v u := by
  unfold hammingDist
  congr 1; ext i; simp [ne_comm]

lemma hammingDist_self {n : Nat} (u : Fin n → GF256) : hammingDist u u = 0 := by
  simp [hammingDist]

lemma hammingDist_eq_zero {n : Nat} (u v : Fin n → GF256) :
    hammingDist u v = 0 ↔ u = v := by
  unfold hammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; by_contra hne; exact h (Finset.mem_univ i) hne
  · intro h i _; subst h; exact not_not.mpr rfl

lemma hammingDist_triangle {n : Nat} (u v w : Fin n → GF256) :
    hammingDist u w ≤ hammingDist u v + hammingDist v w := by
  unfold hammingDist
  calc (Finset.univ.filter fun i => u i ≠ w i).card
      ≤ ((Finset.univ.filter fun i => u i ≠ v i) ∪ (Finset.univ.filter fun i => v i ≠ w i)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_contra h
        push Not at h
        exact hi (h.1.trans h.2)
    _ ≤ _ := Finset.card_union_le _ _

/-- **MDS Minimum Distance Theorem** at all 5 BaseFold levels (`j ∈ {0, 1, 2, 3, 4}`):
distinct messages `m₁ ≠ m₂` have encoded Hamming distance at least `n_j - k_j + 1`. -/
theorem bfEncode_mds (j : Nat) (hj : j ≤ 4) (m₁ m₂ : Fin (bfMsgLen j) → GF256) (hne : m₁ ≠ m₂) :
    bfCodeLen j - bfMsgLen j + 1 ≤ hammingDist (bfEncode j m₁) (bfEncode j m₂) := by
  let diff : Fin (bfMsgLen j) → GF256 := fun i => m₁ i + m₂ i
  have hdiff_ne : diff ≠ fun _ => 0 := by
    intro h0
    apply hne
    funext i
    have hi : m₁ i + m₂ i = 0 := congrFun h0 i
    calc m₁ i = m₁ i + (m₂ i + m₂ i) := by rw [GF256.add_self, add_zero]
      _ = (m₁ i + m₂ i) + m₂ i := by rw [add_assoc]
      _ = m₂ i := by rw [hi, zero_add]
  have hP_ne : bfPoly j diff ≠ 0 := by
    intro hP0
    have henc0 : bfEncode j diff = bfEncode j (fun _ => 0) := by
      funext idx
      rw [← bfPoly_eval_eq_encode j hj diff idx, hP0, eval_zero, bfEncode_zero]
    exact hdiff_ne (bfEncode_injective j hj henc0)
  have hdeg : (bfPoly j diff).natDegree < bfMsgLen j := bfPoly_natDegree_lt j hj diff
  let eqSet := Finset.univ.filter fun idx : Fin (bfCodeLen j) => bfEncode j m₁ idx = bfEncode j m₂ idx
  have hroots : eqSet.card ≤ (bfPoly j diff).natDegree := by
    have hinj := bfDomain_injective j hj
    have hcard_img : (eqSet.image (fun idx : Fin (bfCodeLen j) => bfDomain j idx.val)).card = eqSet.card :=
      Finset.card_image_of_injective eqSet hinj
    rw [← hcard_img]
    have hsub : eqSet.image (fun idx : Fin (bfCodeLen j) => bfDomain j idx.val) ⊆
        (bfPoly j diff).roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨idx, hidx, rfl⟩
      simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
          bfPoly_eval_eq_encode j hj diff idx]
      have hsum : bfEncode j diff idx = bfEncode j m₁ idx + bfEncode j m₂ idx :=
        congrFun (bfEncode_add j m₁ m₂) idx
      rw [hsum, hidx, GF256.add_self]
    calc (eqSet.image _).card
        ≤ (bfPoly j diff).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (bfPoly j diff).roots.card := Multiset.toFinset_card_le _
      _ ≤ (bfPoly j diff).natDegree := Polynomial.card_roots' _
  have hpart : eqSet.card + hammingDist (bfEncode j m₁) (bfEncode j m₂) = bfCodeLen j := by
    unfold hammingDist eqSet
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (bfCodeLen j))))
      (p := fun idx => bfEncode j m₁ idx = bfEncode j m₂ idx)
    simpa using this
  have hcm : bfMsgLen j ≤ bfCodeLen j := by unfold bfMsgLen bfCodeLen; omega
  omega

/-- Exact MDS minimum distance bound `3 * bfRadius j < bfCodeLen j - bfMsgLen j + 1`. -/
theorem bfRadius_three_mul_lt_dmin (j : Nat) (hj : j ≤ 4) :
    3 * bfRadius j < bfCodeLen j - bfMsgLen j + 1 := by
  unfold bfRadius bfCodeLen bfMsgLen
  omega

/-- Unique decoding within `bfRadius j`: at most one message lies within distance `e_j`. -/
theorem bfEncode_unique_decoding (j : Nat) (hj : j ≤ 4) (w : Fin (bfCodeLen j) → GF256)
    (m₁ m₂ : Fin (bfMsgLen j) → GF256)
    (h₁ : hammingDist w (bfEncode j m₁) ≤ bfRadius j)
    (h₂ : hammingDist w (bfEncode j m₂) ≤ bfRadius j) :
    m₁ = m₂ := by
  by_contra hne
  have hmds := bfEncode_mds j hj m₁ m₂ hne
  have htri := hammingDist_triangle (bfEncode j m₁) w (bfEncode j m₂)
  rw [hammingDist_symm (bfEncode j m₁) w] at htri
  have h3 := bfRadius_three_mul_lt_dmin j hj
  omega

/-- `GF256` characteristic-2 helper: `a - b = a + b`. -/
lemma gf256_sub_eq_add (a b : GF256) : a - b = a + b := by
  rw [sub_eq_add_neg]
  have hneg : -b = b := by
    have h0 := GF256.add_self b
    exact neg_eq_of_add_eq_zero_left h0
  rw [hneg]

end CommitGolfCandidate
