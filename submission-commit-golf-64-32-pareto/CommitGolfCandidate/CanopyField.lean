import Mathlib.Data.ZMod.Basic
import Mathlib.Data.BitVec
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Polynomial

/-! # Binary extension field `GF(2^256)` and `H2F` bijection for Canopy

This module formalizes the binary extension field
`GF(2^256) = GF(2)[X] / (X^256 + X^10 + X^5 + X^2 + 1)` used by the Canopy
vector commitment scheme, proves irreducibility of the modulus via Rabin's test
with a kernel-checked Bézout certificate (no `native_decide`, no extra axioms),
equips `GF256` with a Mathlib `Field` instance and `Fintype` of cardinality `2^256`,
defines the bijective digest-to-field injection `H2F : BitVec 256 ≃ GF256`, and
establishes the exact 4×64-bit limb equations implemented by the RV64IM
branchless 12-bit constant multiplier `mul12`. -/

namespace CommitGolfCandidate

open Polynomial

/-- Low terms `X^10 + X^5 + X^2 + 1` of the irreducible degree-256 modulus. -/
def canopyModMask : Nat := 0x425

/-- Integer encoding of `p(X) = X^256 + X^10 + X^5 + X^2 + 1` over `GF(2)`. -/
def canopyModNat : Nat := (1 <<< 256) ^^^ canopyModMask

/-- Irreducible modulus `p(X) = X^256 + X^10 + X^5 + X^2 + 1` in `GF(2)[X]`,
written with `monomial 256 1` so definitional equality never unfolds `X ^ 256`. -/
noncomputable def canopyModPoly : Polynomial (ZMod 2) :=
  monomial 256 (1 : ZMod 2) + (X ^ 10 + X ^ 5 + X ^ 2 + 1)

lemma canopyModPoly_eq_X_pow :
    canopyModPoly = X ^ 256 + (X ^ 10 + X ^ 5 + X ^ 2 + 1) := by
  unfold canopyModPoly
  rw [← Polynomial.X_pow_eq_monomial]

/-- Little-endian binary encoding of a natural number as a polynomial over `GF(2)`. -/
noncomputable def gf2Poly : Nat → Polynomial (ZMod 2)
  | 0 => 0
  | n + 1 =>
    C (if (n + 1) % 2 = 1 then (1 : ZMod 2) else 0) + X * gf2Poly ((n + 1) / 2)

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma poly_zmod2_add_self (f : Polynomial (ZMod 2)) : f + f = 0 := by
  ext i
  simp [zmod2_add_self]

lemma gf2Poly_zero : gf2Poly 0 = 0 := by
  simp [gf2Poly]

lemma gf2Poly_unfold (n : Nat) :
    gf2Poly n = C (if n % 2 = 1 then (1 : ZMod 2) else 0) + X * gf2Poly (n / 2) := by
  cases n with
  | zero => simp [gf2Poly]
  | succ k => rw [gf2Poly]

lemma gf2Poly_one : gf2Poly 1 = 1 := by
  rw [gf2Poly_unfold]
  simp [gf2Poly_zero]

lemma gf2Poly_two : gf2Poly 2 = X := by
  rw [gf2Poly_unfold]
  simp [gf2Poly_one]

lemma gf2Poly_coeff (n i : Nat) :
    (gf2Poly n).coeff i = if n.testBit i then (1 : ZMod 2) else 0 := by
  induction i generalizing n with
  | zero =>
    rw [gf2Poly_unfold]
    simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero, Nat.testBit_zero]
    by_cases h : n % 2 = 1 <;> simp [h]
  | succ i ih =>
    rw [gf2Poly_unfold]
    simp only [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih, Nat.testBit_succ]

lemma gf2Poly_injective : Function.Injective gf2Poly := by
  intro a b hab
  apply Nat.eq_of_testBit_eq
  intro i
  have hc := congrArg (fun f => f.coeff i) hab
  simp only [gf2Poly_coeff] at hc
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at hc ⊢

lemma gf2Poly_xor (a b : Nat) : gf2Poly (a ^^^ b) = gf2Poly a + gf2Poly b := by
  ext i
  simp only [coeff_add, gf2Poly_coeff, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

lemma gf2Poly_shiftLeft (a k : Nat) : gf2Poly (a <<< k) = X ^ k * gf2Poly a := by
  ext i
  simp only [gf2Poly_coeff, coeff_X_pow_mul']
  by_cases h : k ≤ i
  · simp [h, Nat.testBit_shiftLeft]
  · simp [h, Nat.testBit_shiftLeft]

lemma gf2Poly_pow_two (k : Nat) : gf2Poly (1 <<< k) = X ^ k := by
  rw [gf2Poly_shiftLeft, gf2Poly_one, mul_one]

lemma nat_testBit_false_of_lt {n k : Nat} (hn : n < 2 ^ k) : n.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn]
  rfl

lemma gf2Poly_lt_pow_coeff_zero {n k i : Nat} (hn : n < 2 ^ k) (hi : k ≤ i) :
    (gf2Poly n).coeff i = 0 := by
  rw [gf2Poly_coeff, nat_testBit_false_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hi))]
  simp

lemma gf2Poly_natDegree_lt {n k : Nat} (hn : n < 2 ^ k) (hk : 0 < k) :
    (gf2Poly n).natDegree < k := by
  by_cases h0 : n = 0
  · subst h0
    simpa [gf2Poly_zero] using hk
  · rw [Polynomial.natDegree_lt_iff_degree_lt (by intro h; exact h0 (gf2Poly_injective (h.trans gf2Poly_zero.symm)))]
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro i hi
    exact gf2Poly_lt_pow_coeff_zero hn hi

lemma gf2Poly_canopyModMask : gf2Poly canopyModMask = X ^ 10 + X ^ 5 + X ^ 2 + 1 := by
  have h : canopyModMask = (((1 <<< 10) ^^^ (1 <<< 5)) ^^^ (1 <<< 2)) ^^^ 1 := by decide
  rw [h, gf2Poly_xor, gf2Poly_xor, gf2Poly_xor, gf2Poly_pow_two, gf2Poly_pow_two, gf2Poly_pow_two, gf2Poly_one]

lemma gf2Poly_canopyModNat : gf2Poly canopyModNat = canopyModPoly := by
  rw [canopyModNat, gf2Poly_xor, gf2Poly_pow_two, gf2Poly_canopyModMask, canopyModPoly_eq_X_pow]

lemma canopyModMask_poly_natDegree_lt :
    (X ^ 10 + X ^ 5 + X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree < 256 := by
  rw [← gf2Poly_canopyModMask]
  exact gf2Poly_natDegree_lt
    (lt_of_lt_of_le (by decide : canopyModMask < 2 ^ 11) (Nat.pow_le_pow_right (by omega) (by omega)))
    (by omega)

lemma canopyModPoly_monic : canopyModPoly.Monic := by
  rw [canopyModPoly_eq_X_pow]
  have hdeg' : (X ^ 10 + X ^ 5 + X ^ 2 + 1 : Polynomial (ZMod 2)).degree <
      (X ^ 256 : Polynomial (ZMod 2)).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr canopyModMask_poly_natDegree_lt)
  exact (Polynomial.monic_X_pow 256).add_of_left hdeg'

lemma canopyModPoly_natDegree : canopyModPoly.natDegree = 256 := by
  rw [canopyModPoly_eq_X_pow, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 256
  · simpa [Polynomial.natDegree_X_pow] using canopyModMask_poly_natDegree_lt

lemma canopyModPoly_ne_zero : canopyModPoly ≠ 0 := canopyModPoly_monic.ne_zero

/-! ## Depth-8 Divide-and-Conquer `GF(2)[X]` Operations

Using binary splitting on `2^k` bits keeps kernel recursion depth ≤ 8 for all 256-bit
polynomial multiplications, squarings, and iterated squarings, enabling instant
`rfl` kernel reduction with no `maxRecDepth` overrides. -/

private lemma shiftLeft_one_eq_two_pow (k : Nat) : 1 <<< k = 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private lemma nat_split_at (k n : Nat) :
    n = (n &&& ((1 <<< k) - 1)) ^^^ ((n >>> k) <<< k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    shiftLeft_one_eq_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : i < k
  · have hge : decide (i ≥ k) = false := by simp [ge_iff_le]; omega
    simp [h, hge]
  · have hge : decide (i ≥ k) = true := by simp [ge_iff_le]; omega
    have hsub : k + (i - k) = i := by omega
    simp [h, hge, hsub]

private lemma shiftLeft_lt_two_pow {x k s m : Nat} (hx : x < 2 ^ k) (hkm : k + s ≤ m) :
    x <<< s < 2 ^ m := by
  rw [Nat.shiftLeft_eq]
  calc x * 2 ^ s < 2 ^ k * 2 ^ s := Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ = 2 ^ (k + s) := (pow_add 2 k s).symm
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hkm

private lemma shiftRight_lt_two_pow {x k s : Nat} (hx : x < 2 ^ (k + s)) :
    x >>> s < 2 ^ k := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by rwa [← pow_add, Nat.add_comm])

private lemma and_mask_lt_two_pow (n k : Nat) : n &&& ((1 <<< k) - 1) < 2 ^ k := by
  rw [shiftLeft_one_eq_two_pow, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

/-- Depth-`k` divide-and-conquer carry-less polynomial multiply for `b < 2^(2^k)`. -/
def natPolyMulPow2 : Nat → Nat → Nat → Nat
  | 0, a, b => if (b &&& 1) = 1 then a else 0
  | k + 1, a, b =>
    let half := 2 ^ k
    let blo := b &&& ((1 <<< half) - 1)
    let bhi := b >>> half
    natPolyMulPow2 k a blo ^^^ (natPolyMulPow2 k a bhi <<< half)

/-- Carry-less multiplication of 256-bit polynomials over `GF(2)` (recursion depth 8). -/
def natPolyMul256 (a b : Nat) : Nat := natPolyMulPow2 8 a b

lemma gf2Poly_natPolyMulPow2 (k a b : Nat) (hb : b < 2 ^ (2 ^ k)) :
    gf2Poly (natPolyMulPow2 k a b) = gf2Poly a * gf2Poly b := by
  induction k generalizing a b with
  | zero =>
    unfold natPolyMulPow2
    have hb2 : b = 0 ∨ b = 1 := by simp at hb; omega
    rcases hb2 with rfl | rfl
    · simp [gf2Poly_zero]
    · simp [gf2Poly_one]
  | succ k ih =>
    unfold natPolyMulPow2
    dsimp only
    have hblo : b &&& ((1 <<< 2 ^ k) - 1) < 2 ^ (2 ^ k) := and_mask_lt_two_pow b (2 ^ k)
    have hbhi : b >>> (2 ^ k) < 2 ^ (2 ^ k) := by
      apply shiftRight_lt_two_pow
      simpa [pow_succ', two_mul] using hb
    rw [gf2Poly_xor, gf2Poly_shiftLeft, ih a _ hblo, ih a _ hbhi]
    have hsplit := congrArg gf2Poly (nat_split_at (2 ^ k) b)
    rw [gf2Poly_xor, gf2Poly_shiftLeft] at hsplit
    rw [hsplit, mul_add]
    ring

lemma natPolyMulPow2_lt (k a b w : Nat) (ha : a < 2 ^ w) :
    natPolyMulPow2 k a b < 2 ^ (w + 2 ^ k) := by
  induction k generalizing a b w with
  | zero =>
    unfold natPolyMulPow2
    split_ifs
    · exact lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
    · positivity
  | succ k ih =>
    unfold natPolyMulPow2
    dsimp only
    have hlo : natPolyMulPow2 k a (b &&& ((1 <<< 2 ^ k) - 1)) < 2 ^ (w + 2 ^ (k + 1)) :=
      lt_of_lt_of_le (ih a _ w ha) (Nat.pow_le_pow_right (by omega) (by rw [pow_succ']; omega))
    have hhi : natPolyMulPow2 k a (b >>> 2 ^ k) <<< 2 ^ k < 2 ^ (w + 2 ^ (k + 1)) :=
      shiftLeft_lt_two_pow (ih a _ w ha) (by rw [pow_succ']; omega)
    exact Nat.xor_lt_two_pow hlo hhi

/-- Depth-`k` divide-and-conquer polynomial squaring for `a < 2^(2^k)`. -/
def natPolySqPow2 : Nat → Nat → Nat
  | 0, a => a &&& 1
  | k + 1, a =>
    let half := 2 ^ k
    let alo := a &&& ((1 <<< half) - 1)
    let ahi := a >>> half
    natPolySqPow2 k alo ^^^ (natPolySqPow2 k ahi <<< (2 * half))

lemma gf2Poly_natPolySqPow2 (k a : Nat) (ha : a < 2 ^ (2 ^ k)) :
    gf2Poly (natPolySqPow2 k a) = (gf2Poly a) ^ 2 := by
  induction k generalizing a with
  | zero =>
    unfold natPolySqPow2
    have ha2 : a = 0 ∨ a = 1 := by simp at ha; omega
    rcases ha2 with rfl | rfl
    · simp [gf2Poly_zero]
    · simp [gf2Poly_one]
  | succ k ih =>
    unfold natPolySqPow2
    dsimp only
    have halo : a &&& ((1 <<< 2 ^ k) - 1) < 2 ^ (2 ^ k) := and_mask_lt_two_pow a (2 ^ k)
    have hahi : a >>> (2 ^ k) < 2 ^ (2 ^ k) := by
      apply shiftRight_lt_two_pow
      simpa [pow_succ', two_mul] using ha
    rw [gf2Poly_xor, gf2Poly_shiftLeft, ih _ halo, ih _ hahi]
    have hsplit := congrArg gf2Poly (nat_split_at (2 ^ k) a)
    rw [gf2Poly_xor, gf2Poly_shiftLeft] at hsplit
    have hsq : ∀ (f g : Polynomial (ZMod 2)), (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
      intro f g
      have h1 : (f + g) ^ 2 = f ^ 2 + (f * g + f * g) + g ^ 2 := by ring
      rw [h1, poly_zmod2_add_self, add_zero]
    rw [hsplit, hsq, mul_pow, ← pow_mul, mul_comm (2 ^ k) 2]

lemma natPolySqPow2_lt (k a : Nat) : natPolySqPow2 k a < 2 ^ (2 * 2 ^ k) := by
  induction k generalizing a with
  | zero =>
    unfold natPolySqPow2
    rw [Nat.and_one_is_mod]
    exact lt_of_lt_of_le (Nat.mod_lt a (by omega)) (by decide)
  | succ k ih =>
    unfold natPolySqPow2
    dsimp only
    have hlo : natPolySqPow2 k (a &&& ((1 <<< 2 ^ k) - 1)) < 2 ^ (2 * 2 ^ (k + 1)) :=
      lt_of_lt_of_le (ih _) (Nat.pow_le_pow_right (by omega) (by rw [pow_succ']; omega))
    have hhi : natPolySqPow2 k (a >>> 2 ^ k) <<< (2 * 2 ^ k) < 2 ^ (2 * 2 ^ (k + 1)) :=
      shiftLeft_lt_two_pow (ih _) (by rw [pow_succ']; omega)
    exact Nat.xor_lt_two_pow hlo hhi

private lemma nat_add_mul_two_pow_eq_xor {a b k : Nat} (ha : a < 2 ^ k) :
    a + b * 2 ^ k = a ^^^ (b * 2 ^ k) := by
  have h := nat_split_at k (a + b * 2 ^ k)
  rw [shiftLeft_one_eq_two_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add] at h
  exact h

/-- Fast 512-bit reduction modulo `X^256 + X^10 + X^5 + X^2 + 1`. -/
def reduce512ModP (n : Nat) : Nat :=
  let hi := n / 2 ^ 256
  let lo := n % 2 ^ 256
  let r1 := lo ^^^ (hi * 2 ^ 10) ^^^ (hi * 2 ^ 5) ^^^ (hi * 2 ^ 2) ^^^ hi
  let rhi := r1 / 2 ^ 256
  let rlo := r1 % 2 ^ 256
  rlo ^^^ (rhi * 2 ^ 10) ^^^ (rhi * 2 ^ 5) ^^^ (rhi * 2 ^ 2) ^^^ rhi

private lemma reduce512ModP_step_eq (n : Nat) :
    (n % 2 ^ 256) ^^^ ((n / 2 ^ 256) * 2 ^ 10) ^^^ ((n / 2 ^ 256) * 2 ^ 5) ^^^
      ((n / 2 ^ 256) * 2 ^ 2) ^^^ (n / 2 ^ 256) =
    (n &&& ((1 <<< 256) - 1)) ^^^ ((n >>> 256) <<< 10) ^^^ ((n >>> 256) <<< 5) ^^^
      ((n >>> 256) <<< 2) ^^^ (n >>> 256) := by
  rw [shiftLeft_one_eq_two_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]

private lemma gf2Poly_reduce_step (n : Nat) :
    let mask := (1 <<< 256) - 1
    let hi := n >>> 256
    let lo := n &&& mask
    let r := lo ^^^ (hi <<< 10) ^^^ (hi <<< 5) ^^^ (hi <<< 2) ^^^ hi
    gf2Poly n = gf2Poly r + gf2Poly hi * canopyModPoly := by
  intro mask hi lo r
  have hsplit := congrArg gf2Poly (nat_split_at 256 n)
  rw [gf2Poly_xor, gf2Poly_shiftLeft, Polynomial.X_pow_eq_monomial] at hsplit
  have hr : gf2Poly r = gf2Poly lo + (X ^ 10 + X ^ 5 + X ^ 2 + 1) * gf2Poly hi := by
    simp only [r, gf2Poly_xor, gf2Poly_shiftLeft]
    ring
  rw [hsplit, hr, canopyModPoly, mul_add, add_assoc]
  congr 1
  generalize (X ^ 10 + X ^ 5 + X ^ 2 + 1 : Polynomial (ZMod 2)) = M
  generalize gf2Poly hi = H
  generalize (monomial 256 (1 : ZMod 2)) = T
  have h1 : M * H + (H * T + H * M) = T * H + (M * H + M * H) := by ring
  rw [h1, poly_zmod2_add_self, add_zero]

lemma gf2Poly_reduce512ModP_modEq (n : Nat) :
    AdjoinRoot.mk canopyModPoly (gf2Poly (reduce512ModP n)) =
    AdjoinRoot.mk canopyModPoly (gf2Poly n) := by
  unfold reduce512ModP
  dsimp only
  rw [reduce512ModP_step_eq n, reduce512ModP_step_eq]
  set mask := (1 <<< 256) - 1
  set hi := n >>> 256
  set lo := n &&& mask
  set r1 := lo ^^^ (hi <<< 10) ^^^ (hi <<< 5) ^^^ (hi <<< 2) ^^^ hi
  set rhi := r1 >>> 256
  set rlo := r1 &&& mask
  set r2 := rlo ^^^ (rhi <<< 10) ^^^ (rhi <<< 5) ^^^ (rhi <<< 2) ^^^ rhi
  have h1 : gf2Poly n = gf2Poly r1 + gf2Poly hi * canopyModPoly := gf2Poly_reduce_step n
  have h2 : gf2Poly r1 = gf2Poly r2 + gf2Poly rhi * canopyModPoly := gf2Poly_reduce_step r1
  rw [h1, h2, map_add, map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, mul_zero, add_zero, add_zero]

lemma reduce512ModP_lt {n : Nat} (hn : n < 2 ^ 512) : reduce512ModP n < 2 ^ 256 := by
  unfold reduce512ModP
  dsimp only
  rw [reduce512ModP_step_eq n, reduce512ModP_step_eq]
  have hhi : n >>> 256 < 2 ^ 256 := shiftRight_lt_two_pow (k := 256) (s := 256) hn
  have hlo : n &&& ((1 <<< 256) - 1) < 2 ^ 256 := and_mask_lt_two_pow n 256
  have hlo' : n &&& ((1 <<< 256) - 1) < 2 ^ 266 :=
    lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by omega) (by omega))
  have hhi' : n >>> 256 < 2 ^ 266 :=
    lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by omega) (by omega))
  have hr1 : ((n &&& ((1 <<< 256) - 1)) ^^^ ((n >>> 256) <<< 10) ^^^ ((n >>> 256) <<< 5) ^^^
      ((n >>> 256) <<< 2) ^^^ (n >>> 256)) < 2 ^ 266 :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hlo'
      (shiftLeft_lt_two_pow hhi (by omega)))
      (shiftLeft_lt_two_pow hhi (by omega)))
      (shiftLeft_lt_two_pow hhi (by omega))) hhi'
  set r1 := (n &&& ((1 <<< 256) - 1)) ^^^ ((n >>> 256) <<< 10) ^^^ ((n >>> 256) <<< 5) ^^^
      ((n >>> 256) <<< 2) ^^^ (n >>> 256)
  have hrhi : r1 >>> 256 < 2 ^ 10 := shiftRight_lt_two_pow (k := 10) (s := 256) hr1
  have hrlo : r1 &&& ((1 <<< 256) - 1) < 2 ^ 256 := and_mask_lt_two_pow r1 256
  have hrhi' : r1 >>> 256 < 2 ^ 256 :=
    lt_of_lt_of_le hrhi (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hrlo
    (shiftLeft_lt_two_pow hrhi (by omega)))
    (shiftLeft_lt_two_pow hrhi (by omega)))
    (shiftLeft_lt_two_pow hrhi (by omega))) hrhi'

/-- Flat 4-bit interleaving (`a ↦ Σ_{i<4} a_i X^(2i)`), pure GMP arithmetic. -/
def spread4 (a : Nat) : Nat :=
  (a % 2) + (((a / 2) % 2) * 4) + (((a / 4) % 2) * 16) + (((a / 8) % 2) * 64)

/-- Recursive binary interleaving of `2^(k+2)`-bit integers using pure GMP `+`, `*`, `/`, `%`. -/
def spreadPow2 : Nat → Nat → Nat
  | 0, a => spread4 a
  | k + 1, a =>
    let half := 2 ^ (2 ^ (k + 2))
    spreadPow2 k (a % half) + spreadPow2 k (a / half) * (half * half)

private lemma gf2Poly_mul_two_pow (k n : Nat) :
    gf2Poly (n * 2 ^ k) = X ^ k * gf2Poly n := by
  rw [← Nat.shiftLeft_eq, gf2Poly_shiftLeft]

private lemma gf2Poly_add_mul_two_pow {a b k : Nat} (ha : a < 2 ^ k) :
    gf2Poly (a + b * 2 ^ k) = gf2Poly a + X ^ k * gf2Poly b := by
  rw [nat_add_mul_two_pow_eq_xor ha, gf2Poly_xor, gf2Poly_mul_two_pow]

private lemma gf2Poly_div_mod_split (k a : Nat) :
    gf2Poly a = gf2Poly (a % 2 ^ k) + X ^ k * gf2Poly (a / 2 ^ k) := by
  have h := congrArg gf2Poly (nat_split_at k a)
  rw [gf2Poly_xor, gf2Poly_shiftLeft, shiftLeft_one_eq_two_pow,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow] at h
  exact h

private lemma poly_sq_add (f g : Polynomial (ZMod 2)) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  have h1 : (f + g) ^ 2 = f ^ 2 + (f * g + f * g) + g ^ 2 := by ring
  rw [h1, poly_zmod2_add_self, add_zero]

private lemma spread4_eq_natPolySqPow2 (a : Fin 16) :
    spread4 a.val = natPolySqPow2 2 a.val := by
  revert a
  decide

private lemma gf2Poly_spread4 {a : Nat} (ha : a < 16) :
    gf2Poly (spread4 a) = (gf2Poly a) ^ 2 := by
  rw [spread4_eq_natPolySqPow2 ⟨a, ha⟩]
  exact gf2Poly_natPolySqPow2 2 a ha

private lemma spread4_lt (a : Nat) : spread4 a < 2 ^ 8 := by
  unfold spread4
  have h0 : a % 2 < 2 := Nat.mod_lt _ (by omega)
  have h1 : a / 2 % 2 < 2 := Nat.mod_lt _ (by omega)
  have h2 : a / 4 % 2 < 2 := Nat.mod_lt _ (by omega)
  have h3 : a / 8 % 2 < 2 := Nat.mod_lt _ (by omega)
  omega

private lemma add_mul_two_pow_lt {a b k m : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ m) :
    a + b * 2 ^ k < 2 ^ (k + m) := by
  have hle : b ≤ 2 ^ m - 1 := Nat.le_sub_one_of_lt hb
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  calc a + b * 2 ^ k
      < 2 ^ k + (2 ^ m - 1) * 2 ^ k := Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_right _ hle)
    _ = (1 + (2 ^ m - 1)) * 2 ^ k := by ring
    _ = 2 ^ m * 2 ^ k := by rw [Nat.add_sub_cancel' hpos]
    _ = 2 ^ (k + m) := by rw [pow_add, Nat.mul_comm]

private lemma spreadPow2_lt (k a : Nat) :
    spreadPow2 k a < 2 ^ (2 * 2 ^ (k + 2)) := by
  induction k generalizing a with
  | zero => exact spread4_lt a
  | succ k ih =>
    unfold spreadPow2
    dsimp only
    have hpow : 2 ^ 2 ^ (k + 2) * 2 ^ 2 ^ (k + 2) = 2 ^ (2 * 2 ^ (k + 2)) := by
      rw [← pow_add, two_mul]
    have hexp : 2 * 2 ^ (k + 2) + 2 * 2 ^ (k + 2) = 2 * 2 ^ (k + 1 + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; ring
    rw [hpow, ← hexp]
    exact add_mul_two_pow_lt (ih _) (ih _)

private lemma gf2Poly_spreadPow2 (k a : Nat) (ha : a < 2 ^ (2 ^ (k + 2))) :
    gf2Poly (spreadPow2 k a) = (gf2Poly a) ^ 2 := by
  induction k generalizing a with
  | zero => exact gf2Poly_spread4 ha
  | succ k ih =>
    unfold spreadPow2
    dsimp only
    set w := 2 ^ (k + 2)
    have hpow : 2 ^ w * 2 ^ w = 2 ^ (2 * w) := by rw [← pow_add, two_mul]
    have hlo : a % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hhi : a / 2 ^ w < 2 ^ w := by
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add, ← two_mul]
      simpa [w, pow_succ'] using ha
    rw [hpow, gf2Poly_add_mul_two_pow (spreadPow2_lt k _), ih _ hlo, ih _ hhi]
    rw [gf2Poly_div_mod_split w a, poly_sq_add, mul_pow, ← pow_mul, Nat.mul_comm w 2]

/-- Squaring modulo `p(X)` on 256-bit integers (pure GMP `spreadPow2 6` + `reduce512ModP`). -/
def sqModP (a : Nat) : Nat := reduce512ModP (spreadPow2 6 a)

lemma sqModP_lt (a : Nat) : sqModP a < 2 ^ 256 :=
  reduce512ModP_lt (spreadPow2_lt 6 a)

lemma gf2Poly_sqModP_mk {a : Nat} (ha : a < 2 ^ 256) :
    AdjoinRoot.mk canopyModPoly (gf2Poly (sqModP a)) =
    (AdjoinRoot.mk canopyModPoly (gf2Poly a)) ^ 2 := by
  unfold sqModP
  rw [gf2Poly_reduce512ModP_modEq, gf2Poly_spreadPow2 6 a ha, map_pow]

/-- Verify a chain of single-step squarings `a_i < 2^256` and `sqModP a_i = a_{i+1}`. -/
private def checkRabinChain : List Nat → Bool
  | a :: b :: rest => (a / 2 ^ 256 == 0) && (sqModP a == b) && checkRabinChain (b :: rest)
  | _ => true

private lemma lt_two_pow_256_of_div_zero {n : Nat} (h : n / 2 ^ 256 = 0) : n < 2 ^ 256 :=
  (Nat.div_eq_zero_iff_lt (by positivity)).mp h

private lemma checkRabinChain_sound (xs : List Nat) (a b m : Nat)
    (hhead : xs.head? = some a) (hlast : xs.getLast? = some b)
    (hcheck : checkRabinChain xs = true)
    (ha : AdjoinRoot.mk canopyModPoly (gf2Poly a) = (AdjoinRoot.mk canopyModPoly X) ^ (2 ^ m)) :
    AdjoinRoot.mk canopyModPoly (gf2Poly b) =
      (AdjoinRoot.mk canopyModPoly X) ^ (2 ^ (m + (xs.length - 1))) := by
  induction xs generalizing a m with
  | nil => simp at hhead
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead; subst hlast
      simpa using ha
    | cons y rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp only [checkRabinChain, Bool.and_eq_true, beq_iff_eq] at hcheck
      rcases hcheck with ⟨⟨hdiv, hsq⟩, hrest⟩
      have hlt : x < 2 ^ 256 := lt_two_pow_256_of_div_zero hdiv
      have hy : AdjoinRoot.mk canopyModPoly (gf2Poly y) =
          (AdjoinRoot.mk canopyModPoly X) ^ (2 ^ (m + 1)) := by
        rw [← hsq, gf2Poly_sqModP_mk hlt, ha, ← pow_mul, ← pow_succ]
      have hlast' : (y :: rest).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hlast
      have hres := ih y (m + 1) rfl hlast' hrest hy
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hres

private def rabinChunk0 : List Nat := [
  0x0000000000000000000000000000000000000000000000000000000000000002,
  0x0000000000000000000000000000000000000000000000000000000000000004,
  0x0000000000000000000000000000000000000000000000000000000000000010,
  0x0000000000000000000000000000000000000000000000000000000000000100,
  0x0000000000000000000000000000000000000000000000000000000000010000,
  0x0000000000000000000000000000000000000000000000000000000100000000,
  0x0000000000000000000000000000000000000000000000010000000000000000,
  0x0000000000000000000000000000000100000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000000000000000425,
  0x0000000000000000000000000000000000000000000000000000000000100411,
  0x0000000000000000000000000000000000000000000000000000010000100101,
  0x0000000000000000000000000000000000000000000100000000010000010001,
  0x0000000000000000000000010000000000000000000100000000000100000001,
  0x0000000000000000000000010000000000000000000004240000000000000001,
  0x0000000000000000000000000010041000000000000004250000000000000001,
  0x0000000000000000000000000010041100000000000000000004250042542501,
  0x0000000000000000000000000000000000000010041100001000341046452124,
  0x0000000000000100001001010000000001000000051001001014101104010410,
  0x0001000000000000001101000424000001042410052505240010000100100100,
  0x0001043504100100001104110011041000042025042500014240d75000010000,
  0x000004354644f364424421110425000110003125134130250004212442542500,
  0x010000004745f3260383030eb0e3820340d61250942025355244c36504110425,
  0x142551140104114247b3132ab1b0c3d504bc44a144b54e88f04b90b9508410a0,
  0x6750976361312351143507453133009652fcf5f070a0c988e538b05b04fe27e1,
  0x83a3215d66a285e3d531f135d0b631613355f23513a30724b521f0e50519209f,
  0x50add1b0c5663f7696d88198073b95ee3670b07bf031a22b340ca291b173817d,
  0x710c8f7a7538e50e032793d0aaf3b68c339a3d19012d2d4113f5b8f9622fdb4b,
  0xe0210b5c1aa7f9c3a761bd4ac6254b8515a496fd35be6159d88fb0f9f388489b,
  0x8501d4345ca26b4438dcc6ebb92f14e9d3f3816cfb761dde17d192765cbd0467,
  0x5770506f3745e7476a4cd1d3d8e24311b81b2e5a029a8df9ed248ef4661e9d7d,
  0x66f7e00371078af1e7a7566a92f253f389c61e4f703e75ef290f958205e525ea,
  0xd7daa6ae855404b2f02552bd4d9af02bd7b982f266869cdd74dae5c364fea2af,
  0x33ba688cc7d8db8912277744021db19ab40083773099ee730a2928dfe510dc37
]

private def rabinChunk1 : List Nat := [
  0x33ba688cc7d8db8912277744021db19ab40083773099ee730a2928dfe510dc37,
  0xe1bde8878c4d1f4e42af7c4f7dad586435c0c6f6b3e3430544806a28a5792b05,
  0x8428ef6fdc5d42fd4e564b356ae70bd7519ccbf6be170bb6eb3c8e337852c516,
  0x1340dd4a8bb7cffb3b033b62418fab625f8722d70db1f223c9cfc3e44cab62f8,
  0x20a6115b7e7219c95cbde3aa1bfbb8e1fcb044f1fca680c6457d5afcdda79140,
  0xc049c3c031723da7ef82b585692f4d362f1daa3f80ed988168fef9f8b81ad275,
  0x14165d7f41be1541f573a5d0be6cc3bacee804dde33d53668c34caa64e20f7d2,
  0x370023c33a72efb2013cafd17232416ea773f1b8c37e7008ba838a5b50b8a944,
  0xa3f41515d4fb41e4f887e59acfbce1d44174bb0dcaaa2036e080e4961037dd50,
  0xd1eff6442634626b264af8f7517ec21afd4957ba97693c8a4fbdbe5ed03f240d,
  0x652ecabfe293570487c5e743d19799a5d6d20ddbec4be6f32072be9a04842d16,
  0xd3709fca0899febfc1c961b277f5165c13aa422a97f704ba303872fd6d2cd03b,
  0x20e2a4482bef0d9149593c2efb88eaae106f1877d43cb493a2efe32126862ac6,
  0x945b81d897534c44d9bbdef00b28206319262c25ae04cadbb9ed080e98889dc0,
  0x26566dec413b395c77f361e24b16425b7c38b9ee6f9ba1555ca0dd10d5079028,
  0xd3d222d7cf2e9b064065eda1f8232f57a7eef1e3902f95d71ce4779301d32ee1,
  0x64eb71d0d0da36ae0eb0cadd39e003935102d73fdf39907ea851d1a5cfb66673,
  0x960b99a3b57f311a651b2981a3dc9ad11ed9e14b599b3e31ed6bc11401a927ee,
  0x36914dbc3d7dd1e9a663fff0b0743987d6212ca5c86d442cc1fe3b5d798a75e8,
  0xb3dd65671a79fe14ae22bb2b206f8c2cd69784bbfabbb14ce417e301a87d1065,
  0xb5eb3b72c237d7a169c7a87ebf817618db84849db8e589e0d0138ff80a0599c8,
  0xe76ad9f4ecb7b18e45c0b2bf22b98476992e46fc9d42eed8afec4462f2842ec9,
  0x93f3d8ce292eb75a8f5cb6f8a0794a86536b454df098bab5d08cbd7c0657a0d2,
  0x61eba0ba2d1b5bc4cc748fd9e2e228cd4ee67f5de7cbbc09d443fd330cd95359,
  0xd12bccfcc049f9948f2568f32cea535b0a56b25d4bbe3c3b959fc5c48d0e0d2e,
  0x317099af1f4afa0a0006196fa838231d5ea093739c0ee5b09e1b9dc661a27d36,
  0xa427a40c28789ea13bb248deecc45cd4415453846967caadc954fc5495e53de5,
  0x8641d2e887540b118956fd596fd99461fdadf0c70d5e7ece8f4a06063a0a611c,
  0x47d7113b71cedc5c16f6260508a170790d7636deee6678229fab392c3307c178,
  0x07ff76f12424fdf3b03b5ede6b173a1037ceb791c38542240d5cd066b157f82f,
  0x52aaaea3f78ee4348645971fff6eb0bcf144bde67eca7ac39cf462e1fd902155,
  0x318ddcdccbcc95fae3bd4a9bd300a25c53d6426827e02ffeaba3df99f41cba9f,
  0xa5285f6f6f5a6b1a08ae0e1d267eecdbd5e8fa73198d38ff74a1004981972d81
]

private def rabinChunk2 : List Nat := [
  0xa5285f6f6f5a6b1a08ae0e1d267eecdbd5e8fa73198d38ff74a1004981972d81,
  0xc375c9477fb68ef79aa72cd6dcb469801d48cb845b817a648692facbca0b2aad,
  0x05b6b67f4d6246a6aef9e2cd0f9fe2fd3dd9c3f48b1b36cf2f49b346cc2d0556,
  0x4239f398f396ebf25f22d59306c9d7898a8fbd7fd0db4f200efd3fab95dbff21,
  0x00c5fd6ff1ec784ae5bc67db88fbb5d32ae5d08a772d35f4129f4d6f37bd486e,
  0x050f033abf66dabab16acb16ed121d9fc26dfb1783fe3dac4d0bf8bda67a35e5,
  0x16704bf041e1a8ddeef6c2de2899ad99e527dcdb58b533cf8f2520d56e286eb0,
  0x2383e5561dfef007443ec42cd90b2b3a9e8ef69e05da3f8488186d3d8e6d3df1,
  0xc0ec15be972766956b7aaa9fa45516b35205ea8f4610db0f783009b18cb5bf85,
  0x005ecf05362debdc23e5c3b3c68c2373cce6fccccc997eb9d64676603389a4a7,
  0x50177bda1af11631b3859b2e8deb3b41d0fed32a10b8f0fa46c94b41c4f7b1a4,
  0x240426e2acba28953c8be06122d0e17cf4ac573868a5de8d5e7fccf1e9b301ab,
  0x83400610d68a90cc8a4cacd4cd196331ea4c49ffd4029534d19a715e8073ac05,
  0x00b740504281711a37dc58dd255b5f0808965b4c8b5e674e1f303d3294f1b539,
  0x015de6b74103651201d85527f1352c94e7fa7b57785f7f2193223db76fb10c01,
  0x50776e2ac29cb6b6416505b697243195446e3802363486abb164b265de4d2751,
  0x6546a3e69ad58c9b048c2a1de2cde7c311769665026cb6d862a5c615b03c23ea,
  0x833616c980fec3d97d9f662d4f0829b1575c4f10ddc56a7fd0de5b3ed7ae13af,
  0x45b0f29066db1d6c100fabde11bb2d67fe396ba78790de225eb54d059979b17d,
  0x423cf51ea4dc2147d79f69f43b328b1034551ba8d8ee6e916178f9a19e6786ba,
  0x4591ea5ee6353bddc65e2a54843346af76ec2fb29d7ba744edb1b4891de0614e,
  0x026c342f99c66adb9781e225e9aa6b6e16d26b94c88276180315f1f317dc9aff,
  0x11d3de00e7048bbd396e0293c98e28bc32ed446fc185862a89689cd798e6cad1,
  0x256e74ae7e94150e82e003491cf9ba64fc778bc450c921ee5d2d4f81cc18fb85,
  0x87768ac7e20ddfc3aa89771567750ed9409e805104a71d613f1eac39bdc38411,
  0x06b7f398189f56bb94850a6e6abb11a8c9894c67f3b56666d7e6f7711ade3969,
  0x0398e6ffa4ed785078497ff632ccf9e8774c52604c928ad6dd8cbda1257cc901,
  0x00a87d4bc69eebb8875a8a66a8422443b9521d62faafb7d1a4cf4f1efd7e8d41,
  0x4459cc13af2758be168c7b8bddf8a84852b63d8949d39688885355d0964354b0,
  0x03133c3b5e4570e89bf093a33c48eac0368c1a42ece80dbf3a7fb95dcc121d4a,
  0x11a171f4fb41bcb27a964263e00bc9197ceab55835e9d1f5aa03591e9dce0044,
  0x356c8437a16bf34eb9a20178ea0cb4d2bd9d37835187d0bec5504cef1d6028e1,
  0xb277cf480751a6fdc17798bbe4f24fccad6dd5941422bd4f9c845e0db65f2351
]

private def rabinChunk3 : List Nat := [
  0xb277cf480751a6fdc17798bbe4f24fccad6dd5941422bd4f9c845e0db65f2351,
  0xa593a2fa1ef3185057b77438c2cbff2b5523f6fd7c08edfb821ba0820aea18d8,
  0x826974ad90deed806a8bb5f47857200362f8a6f2e745f90f019a58ebfff49aec,
  0x44c39c73e65ccf3c305b7fcf9f7d4006dcdd1da8a76ab742bd5376e1d54040ec,
  0x424b54ec2f17b0aa92962b1e0aa1ea00f41679a3aaff1aac6be7be774001079e,
  0x15c74ca3234b8b048fe127a9f15c888960dc63c0cca06b9008cdd17e9dc0405e,
  0x763e17f20e0c90a1d0a208f949b402581ebad06492f8cd6ee4336f1858484ca5,
  0xb285afc423bea5851a811f5d3448c53e6009c1901c4bad664d38a31000826b9f,
  0xf49d072cdaeb134080fdbbd8d72d12642d8c41603ee33b21f313180f4221f918,
  0xe60d6a6546f1ca5e28dacdf034b65508145bee2cecff3d5a73f4df306082d4d3,
  0xd7d55e2389d2866757cbf13a0cc23fd1890b788e0f3fa414e64de38662611b12,
  0x22ef73773bd4c1ed4c7f21c8568693b776bf1cfff135e8c15e5f1480eeae21b2,
  0x90da9ea2f4b7e2a1f8bf730a413f9b770a13afe4907f59067299579d74ada0b5,
  0x640a2cdd7bc891dba34db3ef84ccd16fbc58efb6e4a558c74120abfc3ca3e269,
  0xc30108858a0b3f76a9ab5c5c712b79fdd0f31a28a0ae8ff8064a1e5a6573ccba,
  0x55b15121090d033d1dd559b0aea2e79cd869d9f23f032f02f1259ca3bd6eaa76,
  0x6328e1222074c52008314f3010f1fe343e7b77233828b41dcbccd19b97a82a9a,
  0xd5f4895e952080819116a65b137595505911e5365eb4f041654ae03bfed5f14e,
  0x636be35919332a9d3231d0191409552975306699d2836db064b3f769763774c7,
  0xc5f3ddaa84e239217975e5a598896f21b590f16f60103c207245083626758a2a,
  0x123bf5ff2e2cd888170b9581b9259472f937b63fc32c966d695c5827dbf09566,
  0x60c0a8bba33ffbe59f90da0e7c5c5d1567a10dac333c412cad3086786617f514,
  0xd15e5519dc0da9b8c5a1eaafadabc7297ffd614e6cc14e93be433f426f21213f,
  0x24377b932771397f6a411e2cc82db80e1238c17a99999abd8e78ccbb42f48da3,
  0xd740e2f6adfd64e583f6a471fd76fba39dc241602ec59b1f09558f39b8105dd1,
  0x22f2015f85cae6dc9e3fbe76c64ec22955afe3ccd653e13aab23b39aacbc8023,
  0x94daf5c150677bf8562b198a838b7a587ad4ebb8efd7f3cb06d74f9f4085df30,
  0x335a7c9bb27b51232107c3a3a8aaf84327c1d8e13938198845b91db7a9c269d9,
  0xa1e33c82fa5c2dede482f9f77074c0e1803412eb04f984bc98199c8ebc434734,
  0x917e95b4fa1d058fb8836b409a7f8f3e8619508bec6ab7e3a406b21e014ac768,
  0x2166bac83368f24bec817e7102684ab8bd5954f69cb750587c82afed4fa5ee5d,
  0xd5268699f88e4c40e4b2890aa0d75debdb490476fe87b174009289121c9cab41,
  0x2220d78c13d87c2ffc1c5bd25e53444bc74da1980d2519c9d41f22f67f2f9863
]

private def rabinChunk4 : List Nat := [
  0x2220d78c13d87c2ffc1c5bd25e53444bc74da1980d2519c9d41f22f67f2f9863,
  0xd491851e26e84a5430ae3806ab409abebb056f026dba70c73b9765a653531ba4,
  0x3318603d12257e90d3cfc8475c926751b55dce84ac5117c8d8b640097c88ff07,
  0xe0a53d439441be2171d4c323ba9c340f71bb0bff090206e72a4d3586c7f223f4,
  0x9018d725fe3210e92753553daa80c466e02e664a01b0c1b9b9cd7b00f75149e6,
  0x3105295b77e5c36ffa91e490745bcc3487e631a62625ff2d99c8504a4247d249,
  0xf53012709c232cb3b2aec72f51b79eaef898303ed65d7512b31379ae0a00b1d5,
  0xb221f04430c2e5587f1491f1cb1ce5a8a5898fca53b18fb3707ca6ed7a988d56,
  0xa595d13be1174200a14e44ce82673912aba5730d246ef03e18b02e0b83389e9d,
  0xd73d662b2435adfb843167f71594044dd1264ec6174e4ac810c397b4fd313698,
  0x32f5fa738681d9f5d751e6398a2fedb80344e572d2abb2f53729225147024fe6,
  0xa0cef63bec93e1bc42c9012e7c3eb32b66b2743fd2d5ac6c49d0caffda7cfe90,
  0xc15e0fdfe6c1a8fe9f1921fbc569ae02519f4c6554709a86fb41fec9b0f08aac,
  0x05636fd04ebf7febc69f003d9d5abb9c6fe13874c42fedfb13269d7dcfc555c3,
  0x527284e39fae20535a88aaa3ebaacdff42cd3eb54144ea687a273dd9fcec7e15,
  0x75c6a0cc065fd4ac2bb89f84c00275b678984c4dc99c90aacdb998ce4b3eee2e,
  0xb37e029dc51a4b4102c26abe3748db45d8bcbc0d7ae8534f00451596f23df45e,
  0xb4a6ffd454c82b2f433468d75cb6447011df10d6ddd9eb84b2a65d5f7da755e8,
  0xb348d6cffeee2602674b4810dda58bf301a1b717dd5e72f32a5ce7930313e789,
  0xe5f31c0e239b4feaaa8fcec0d3c045c396e65ce20d51654b7b29927808bfa739,
  0x823ee1a07f410f9081ec69b31aea8c89d9991aaa0bcb040f20ba5517532e42a7,
  0x01c0aa9e80789013bea604615ebc645c417f8a07d969e4a12c8b98881a18097d,
  0x156f044d8c9c3f981116fd0c311474acafcdc681034280222edcbb0286562b41,
  0x2773cbf012075e3c0a193e01afad6840257527caab714b00f5357612a60d9f85,
  0xc6a6e1ea08bbf14071d143a73ed4fa114cc02d61ff900439cead9b378c575241,
  0x538dd79f852e89d45d09acaea5775517b43e753604ed87e1ab9b671ba9d13023,
  0x25a90b2e77fc3ebc06749add0c3f23167e714d388a1d8fd8d662e6a63670667a,
  0xc639cc650db1ca92f6fbeb54abcdeb500386b658298e3e204e11fbb194a120d0,
  0x42d4fd3b1e5693344a69b43b0d8d70cbe2cebcaaccf2734989ab1a6e9db22507,
  0x15df265aab70e8b02e9273cd64a0e35209c68c3db201b8a40f6c4a67e45a0cee,
  0x627a3aa586d3689d8ca3e05bc91db501cedc6192e4bf4b72d359c41f90a72154,
  0x8497a991bdccd278479b64b7dc093e395b0cd0abd45768ee5c602f3db375566f,
  0x121832a98968247cee6f4b4a3183bc5616bd6ca38318a3fe3b141861fb81a83d
]

private def rabinChunk5 : List Nat := [
  0x121832a98968247cee6f4b4a3183bc5616bd6ca38318a3fe3b141861fb81a83d,
  0x34856905b4dc9c680d33cc109202fe1eda929af24cf25dc1e16915acfe163201,
  0xa31d47228821126ca24e2a183f129d401b20b0ba5a05605d20c010deff852c41,
  0xc1f16e7743f1c0d85814903021c79f58c0d75b958cd17d01bbf074892e23025c,
  0x457af4638e97f6b205bef56f041f3c063901335d7004f151953a43e83ae76c17,
  0x1363f98ae607c0e80f8932aea7d8f0950678ae9ff723cfe147112ea1ee4152db,
  0x31f7c4afe93919da83d153af410fd9404ebc4c70a4d8ca9cd7fb2d1eb10962a4,
  0xa42eb3fa43189ffbcd60ed20796f6c8d04eb642664f88ab711255eae2c2346d4,
  0x96519adcf0ffbc8250a4780c7bbbf8ae5e66c14bda71d003e8669ff79e081c78,
  0x26d6643d2d9b6f0af11aeabcea1950d720598213a9141e52bcb9edefa80c8a5d,
  0xc38b76d7c641ff219e7879b29af4098fe07078cfc899ef1fd9912873340b30e0,
  0x51b948a7a7cb32ff12c6143aaae4907c6f92a916e938f59d789be31409684aa6,
  0x646cbd221c1882ecd7ea08a5f5dbbff4219f03853340a8dcccced31d7512ff9a,
  0x8202cf59be20c4806b103d49158e9f0f32ebcd81595c927bf32a28e9faaae14e,
  0x5590459b1fb73978bbd5841b125d55168cf02151fa36092037395ecc6ea54ff8,
  0x72283042137869f52ef8a2e0bc73ed5ce8ab773d130168a521877e622325331a,
  0xa5c5d911a45745c130e3e812dc7aa375cadbe94cd09b9118be43f0face766c9a,
  0xc37a067e6c20306cc71662e6563f1571f50f81eed844619e2e13ecd9d4b3a46c,
  0x51f7f8811292ee83de408404a552cf0f42b17693819f87c376c1aba02736f072,
  0x607eb3bebc5d05247498359b9e9805fa7bd2010846150749962661ca1aa15b3b,
  0xd112ea9de4acabd8aa433b244670c647e3486840e27829b93ecc2841566ffecb,
  0x6524248e88983b6e934c8b48ccfe7819c8c214f4a8a1c6131386f41e17d74737,
  0xd2258644d6484f9c0c0c2854fcb69f8c70f75a0c08a2595e5b5babc6f8516e2a,
  0x3084866903c2134f67c71d071fec3f455a545a44d943661abe4db3c92ff81ec7,
  0xa14d124903d3d97544bb109525e60eb7d6fe56b52f3006a57fae9a45efb714a4,
  0x81724a6524c3187411ab25ff3827e3260619a8a165493374877b93d05b8da1ac,
  0x4467f0960dc6c664c30a14f52913b6446028dca4922eafb4a91583ebd4a48299,
  0x060297fef15d73d50f7a47db06c3c20b40f118c1260ab321c87174bce383521b,
  0x42c4449833ffabdaa1763a27b1fb77750fb6ed9712bf6da1078a45ff11911cb4,
  0x418a1706470d2d41a5ebbaecdcee69ccd066f395b8d596a9f57afda6b6e6e36f,
  0x042d4dc426e4139743a01e359a63117dc63e8da9bcdf8a4a3a5e8bc39c2b4e4f,
  0x1255de225e2f160182cf970170f823e740ecc5513ed5a67c3dd6d4f03126be60,
  0x25d2666b3e8595d22bc19ab433d0107c548f1fb862f15173e55fac44c4bed675
]

private def rabinChunk6 : List Nat := [
  0x25d2666b3e8595d22bc19ab433d0107c548f1fb862f15173e55fac44c4bed675,
  0xc22a659397c29ca4ff895279333b3080dcab047c3999a354f4ee70507443fd51,
  0x51d5c9c3836865ec37eb40d96b0c861eaab9197770c3fd71b0b4bce0e55d5006,
  0x342e377e1d6f10ad41e29d17d67eda05a3bbdca3141e6c368de15b4803c06f0e,
  0xb7448ad5b6e6fe846b769af130489e63152fc1993b7462ee6796ebca388114e5,
  0xa6b2170d089a3329a7dac28aef895657cdb2f3dc29cef575b403184d3fc2d669,
  0xd788a49426e51e640c0d2c94f0b18d6dc6bf2d9a00dc48dfdffc1d27769275fd,
  0x32fd0d0c930c6604c79f93206e96d7041a441a74df4c221ab509b5291a72cff7,
  0xa18efe244e705f0d20e55b1292c0425f02fc3bed34b090129fcd238f33b44581,
  0xd1294f8affd182420ec2a4476ba04e21d40e92636cf074cc71da555250c628fd,
  0x602499724fad4c8febbe652c45c610c54fce50c9870317b6c9e884570fd1d4e7,
  0xd44587087933a1964eac9b731b0d5befc8acfe96c274ce47176b13c1755a413a,
  0x2752532c43b44803bc75b1b8817c27920b898a5979a2a5b52de15e3679afcf76,
  0xc2e2259321e4ce1350edf7171d5150bcbe17f269e56dfc5d5133ee5593b922d0,
  0x449b9591867c65e0c56fd34b1ed020a6655bcf6fa3b162f52b763422701dea17,
  0x074d68b9722d74795696ef43972ad05a52638ffa24e249f06acb3441c15c86db,
  0x47a60b638c09a977f5958f67b346b923328d66dbdef355bd63f19dcb75533d91,
  0x02fcc69409b780fc5a455978c822f3eff27d777c5ea2c3b9f0e212ddf925c0ba,
  0x44cefe0a56dc32011d2ce2ec115baf16399642367936b85b4c1181dae4eb9ee5,
  0x165b0bceea811c8633cb7b10e4d415657a74df4ad5cf9e5075723daccaf022df,
  0x62c77de04dee5a9acdcc14752e4d03d0b1ea18a2f9a4600b975b22546723c3b4,
  0x90de12f2ae2ec0474b2e9bd379d87ddb1f6a4a516302b674dbd21b3045fa334a,
  0x651b7ac4248fa18d9b90cecb555613b21ca59f8c78fb24e6fd3a6953aa7a282c,
  0x83207cb7b8ca1210c2184bfdd53d5a2d2cad610e5e8f1cb27777328434eda69e,
  0x50f1d006bf0ca6a9e85e498534c0614f1584391649abaf6a7670aa2328d59a6c,
  0x754ee47a304152ccbee10e4cc389cc7b98133bc718280264f65b414381230a6f,
  0xe6760bdac342a8d5b002502364da4e1cfecb91614bc60a5e45b8482a5b02bb6a,
  0x83c6e3805dbe399e14b61198dc4b633ce1115592655084a7965b2c934ec13903,
  0x01fb429e80a901432f38bb91fd797a952759b28524792c0b6e071da2d5e1fa18,
  0x016eadf2049c7f9c4508cc24003744e5dfe0b949ecad247fbf73b833ac9d2235,
  0x5523ca9cdf2ba1d5170c6a16bbbd3b0753211d0f1e40d3554444a6f2170fc764,
  0x226085fa09892f0b6be498e8806f626063f05b5399c423dcecf8be75fce5536f,
  0x90c39009166ea9d04d2c1d64cfa54cf28cfa921c284e99581503cfe2c5c39205
]

private def rabinChunk7 : List Nat := [
  0x90c39009166ea9d04d2c1d64cfa54cf28cfa921c284e99581503cfe2c5c39205,
  0x241b50f824050c3173d78ec8996b24031e35df103a32d31e1ea9c2335b4fa11c,
  0xd7013da6250ba950d31443701a01b427f5aa26a84aca1d497973c9b4925157b1,
  0x36f04074fb38c294c2304cadd872640e34f4721714a6a4157dd01439a2509673,
  0xe78bf4524552a31bbdf4fd1f4589270a15d1e0431b189f3a7812e0c6c7451c45,
  0xd2f80dafb71675d3177665cd81e13ca9aa2ae30aba302af747685d64c3b54a92,
  0x608eac051a288af8e2a17292a27e74a063a2a7d6926e4a2c157bc521eb4989f2,
  0xd10d5e98db0517647dc1881c48cead4b949cc536a088708c9086aa93e209c25e,
  0x70340e227f99681a6cf1063166b3c657ee7e55390d012f560c0e4addcb774d36,
  0xb540e6054a858182bffc6837c9102d938e1fa5714294e426c79cf1ef52d2753b,
  0xf763500e92d5533758d9466c113c559cffeaab139855b2fe0c657415cf2d263d,
  0xa2e684b331445b8c359b622224a1b2f27d5e2c3617878e057165fe0736687882,
  0xd09ec699071de0b1b472520229ad0b15e3786cb281d08491d25dc578f58fb3cd,
  0x60092a8f57982d6116e53a6ec50db539e202e083358505c5cd6cdb6158f522b7,
  0x90050d70d8dc5fe227fc2c40db76903026ced630f9c28ace47341b39b365ba2a,
  0x611416201e77e54e684f2e536bbec4d0d3aaef11de17540f6da2a6d82054a5dd,
  0x91242310238195042f86b7afd3260b82d9524bb48bd630a2dcedbadf170f270b,
  0x3074c74490f06000c1fd143c267506459bf84788e3bddbbb20b4c69018e94048,
  0xf013f75b56b6531d305ae4039545440e117bab213751bb00c7d2f334428654f1,
  0xa00525abb3e36cb623ccb28324f16a21e1523c8b935510ac3333562303445d46,
  0x80015761d63d88a9a5ef81f38f0de78484fe5f08f18950a4d70ab566cc91c26c,
  0x0010513732e6c12a32d0bf7c59589c6cc23adaec006ba0ad4ff00f6f83e8160d,
  0x500020022075b3a5a0cfc3ca5034c991b08e611caea3be023827290c2f578f41,
  0x30004044800111d4d002e26da1fc9368d00a4aff01ba09c27141e30f5c3c60ba,
  0xe00000064006460c40014165202b261b200101cec0c28a79c02bee4d65e2dac0,
  0x80000001000102d20000028242815e1300000022002392348000dde597802ba6,
  0x40000000000000210000002050df20844000000040cc04c7008804622ac175a8,
  0x4000000000000000100050500000c0300000404000008042700a3ab08019471a,
  0x5000000010001000000000004000100030000002700230004000000a0000b14e,
  0x70000000000000003000000020000000100000000000000650000004600001ca,
  0xe0000000000000000000000000000000a000000000000000800000000000038a,
  0xc000000000000000000000000000000040000000000000000000000000000313,
  0x0000000000000000000000000000000000000000000000000000000000000002
]

private def rabinA32  : Nat := 0x33ba688cc7d8db8912277744021db19ab40083773099ee730a2928dfe510dc37
private def rabinA64  : Nat := 0xa5285f6f6f5a6b1a08ae0e1d267eecdbd5e8fa73198d38ff74a1004981972d81
private def rabinA96  : Nat := 0xb277cf480751a6fdc17798bbe4f24fccad6dd5941422bd4f9c845e0db65f2351
private def rabinA128 : Nat := 0x2220d78c13d87c2ffc1c5bd25e53444bc74da1980d2519c9d41f22f67f2f9863
private def rabinA160 : Nat := 0x121832a98968247cee6f4b4a3183bc5616bd6ca38318a3fe3b141861fb81a83d
private def rabinA192 : Nat := 0x25d2666b3e8595d22bc19ab433d0107c548f1fb862f15173e55fac44c4bed675
private def rabinA224 : Nat := 0x90c39009166ea9d04d2c1d64cfa54cf28cfa921c284e99581503cfe2c5c39205

private def rabinA128PlusX : Nat :=
  0x2220d78c13d87c2ffc1c5bd25e53444bc74da1980d2519c9d41f22f67f2f9861

/-- Bézout certificate `u * (X^(2^128) + X mod p) + v * p = 1` over `GF(2)[X]`. -/
private def rabinBezoutU : Nat :=
  0x41d07da235f08b92d026035887191e2fd91148129c622b9bd3caaa61ed5af509

private def rabinBezoutV : Nat :=
  0x08b1a0274495b90d616ae2bae812272df459c3cc8ef82bd5b03e5bedd3afde48

private lemma rabin_chunk0_ok : checkRabinChain rabinChunk0 = true := rfl
private lemma rabin_chunk1_ok : checkRabinChain rabinChunk1 = true := rfl
private lemma rabin_chunk2_ok : checkRabinChain rabinChunk2 = true := rfl
private lemma rabin_chunk3_ok : checkRabinChain rabinChunk3 = true := rfl
private lemma rabin_chunk4_ok : checkRabinChain rabinChunk4 = true := rfl
private lemma rabin_chunk5_ok : checkRabinChain rabinChunk5 = true := rfl
private lemma rabin_chunk6_ok : checkRabinChain rabinChunk6 = true := rfl
private lemma rabin_chunk7_ok : checkRabinChain rabinChunk7 = true := rfl

private lemma rabin_a128_xor : rabinA128 ^^^ 2 = rabinA128PlusX := rfl

private lemma rabin_bezout_check :
    natPolyMul256 rabinA128PlusX rabinBezoutU ^^^ natPolyMul256 canopyModNat rabinBezoutV = 1 := rfl

private lemma two_lt_two_pow_256 : (2 : Nat) < 2 ^ 256 := lt_two_pow_256_of_div_zero rfl
private lemma rabinBezoutU_lt : rabinBezoutU < 2 ^ 256 := lt_two_pow_256_of_div_zero rfl
private lemma rabinBezoutV_lt : rabinBezoutV < 2 ^ 256 := lt_two_pow_256_of_div_zero rfl

private lemma rabin_a128_mk :
    AdjoinRoot.mk canopyModPoly (gf2Poly rabinA128) =
    (AdjoinRoot.mk canopyModPoly X) ^ (2 ^ 128) := by
  have s0 : AdjoinRoot.mk canopyModPoly (gf2Poly 2) = (AdjoinRoot.mk canopyModPoly X) ^ (2 ^ 0) := by
    rw [gf2Poly_two, pow_zero, pow_one]
  have s1 := checkRabinChain_sound rabinChunk0 2 rabinA32 0 rfl rfl rabin_chunk0_ok s0
  have s2 := checkRabinChain_sound rabinChunk1 rabinA32 rabinA64 32 rfl rfl rabin_chunk1_ok s1
  have s3 := checkRabinChain_sound rabinChunk2 rabinA64 rabinA96 64 rfl rfl rabin_chunk2_ok s2
  have s4 := checkRabinChain_sound rabinChunk3 rabinA96 rabinA128 96 rfl rfl rabin_chunk3_ok s3
  exact s4

private lemma rabin_a256_mk :
    AdjoinRoot.mk canopyModPoly X =
    (AdjoinRoot.mk canopyModPoly X) ^ (2 ^ 256) := by
  have s5 := checkRabinChain_sound rabinChunk4 rabinA128 rabinA160 128 rfl rfl rabin_chunk4_ok rabin_a128_mk
  have s6 := checkRabinChain_sound rabinChunk5 rabinA160 rabinA192 160 rfl rfl rabin_chunk5_ok s5
  have s7 := checkRabinChain_sound rabinChunk6 rabinA192 rabinA224 192 rfl rfl rabin_chunk6_ok s6
  have s8 := checkRabinChain_sound rabinChunk7 rabinA224 2 224 rfl rfl rabin_chunk7_ok s7
  rw [gf2Poly_two] at s8
  exact s8

private lemma coprime_of_bezout_mod {F P R U V w : Polynomial (ZMod 2)}
    (hdiff : R = F + P * w) (hbez : R * U + P * V = 1) : IsCoprime F P := by
  refine ⟨U, U * w + V, ?_⟩
  rw [hdiff] at hbez
  calc U * F + (U * w + V) * P
      = (F + P * w) * U + P * V := by ring
    _ = 1 := hbez

private lemma rabin_bezout_poly :
    gf2Poly rabinA128PlusX * gf2Poly rabinBezoutU +
      canopyModPoly * gf2Poly rabinBezoutV = 1 := by
  have hbez := congrArg gf2Poly rabin_bezout_check
  rw [gf2Poly_xor, natPolyMul256, natPolyMul256,
    gf2Poly_natPolyMulPow2 8 rabinA128PlusX rabinBezoutU rabinBezoutU_lt,
    gf2Poly_natPolyMulPow2 8 canopyModNat rabinBezoutV rabinBezoutV_lt,
    gf2Poly_canopyModNat, gf2Poly_one] at hbez
  exact hbez

lemma canopyModPoly_dvd_frobenius256 :
    canopyModPoly ∣ (X : Polynomial (ZMod 2)) ^ (2 ^ 256) + X := by
  rw [← AdjoinRoot.mk_eq_zero, map_add, map_pow, ← rabin_a256_mk]
  have hadd : ∀ z : AdjoinRoot canopyModPoly, z + z = 0 := by
    intro z
    induction z using AdjoinRoot.induction_on with
    | ih f => rw [← map_add, poly_zmod2_add_self, map_zero]
  exact hadd _

private lemma coprime_of_mk_zero {F P R U V : Polynomial (ZMod 2)}
    (hmod : AdjoinRoot.mk P (F + R) = 0) (hbez : R * U + P * V = 1) : IsCoprime F P := by
  obtain ⟨w, hw⟩ := AdjoinRoot.mk_eq_zero.mp hmod
  have hdiff : R = F + P * w := by
    calc R = F + (F + R) := by rw [← add_assoc, poly_zmod2_add_self, zero_add]
      _ = F + P * w := by rw [hw]
  exact coprime_of_bezout_mod hdiff hbez

lemma canopyModPoly_isCoprime_frobenius128 :
    IsCoprime ((X : Polynomial (ZMod 2)) ^ (2 ^ 128) + X) canopyModPoly := by
  apply coprime_of_mk_zero _ rabin_bezout_poly
  rw [← rabin_a128_xor, gf2Poly_xor, gf2Poly_two, map_add, map_add, map_add, map_pow, ← rabin_a128_mk]
  have hadd : ∀ z : AdjoinRoot canopyModPoly, z + z = 0 := by
    intro z
    induction z using AdjoinRoot.induction_on with
    | ih f => rw [← map_add, poly_zmod2_add_self, map_zero]
  exact hadd _

/-- Cardinality of `AdjoinRoot q` for an irreducible polynomial `q` over `GF(2)`. -/
private lemma card_adjoinRoot_eq {q : Polynomial (ZMod 2)} (hq : Irreducible q) :
    ∃ (inst : Fintype (AdjoinRoot q)), @Fintype.card (AdjoinRoot q) inst = 2 ^ q.natDegree := by
  let pb := AdjoinRoot.powerBasis hq.ne_zero
  let e : AdjoinRoot q ≃ (Fin pb.dim → ZMod 2) := pb.basis.equivFun.toEquiv
  let inst : Fintype (AdjoinRoot q) := Fintype.ofEquiv (Fin pb.dim → ZMod 2) e.symm
  refine ⟨inst, ?_⟩
  let _ : Fintype (AdjoinRoot q) := inst
  rw [Fintype.card_congr e]
  simp [pb, AdjoinRoot.powerBasis_dim]

/-- Every irreducible factor `q` of `X^(2^256) + X` over `GF(2)` has degree dividing `256`. -/
private lemma natDegree_dvd_of_irreducible_dvd_frobenius {q : Polynomial (ZMod 2)}
    (hq : Irreducible q) (hdvd : q ∣ (X : Polynomial (ZMod 2)) ^ (2 ^ 256) + X) :
    q.natDegree ∣ 256 := by
  have : Fact (Irreducible q) := ⟨hq⟩
  let K := AdjoinRoot q
  have hdeg_pos : 0 < q.natDegree := by
    by_contra h0
    have hd0 : q.natDegree = 0 := by omega
    have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hqne : q.coeff 0 ≠ 0 := fun hc => hq.ne_zero (by rw [hqC, hc, map_zero])
    exact hq.not_isUnit (by rw [hqC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hqne))
  obtain ⟨instFin, hcard⟩ := card_adjoinRoot_eq hq
  let _ : Fintype K := instFin
  have hcardK : Fintype.card K = 2 ^ q.natDegree := hcard
  have hroot_frob : (AdjoinRoot.root q) ^ (2 ^ 256) = AdjoinRoot.root q := by
    have h0 : AdjoinRoot.mk q ((X : Polynomial (ZMod 2)) ^ (2 ^ 256) + X) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr hdvd
    rw [map_add, map_pow, AdjoinRoot.mk_X] at h0
    have hadd : ∀ z : K, z + z = 0 := by
      intro z
      induction z using AdjoinRoot.induction_on with
      | ih f => rw [← map_add, poly_zmod2_add_self, map_zero]
    calc (AdjoinRoot.root q) ^ (2 ^ 256)
        = ((AdjoinRoot.root q) ^ (2 ^ 256) + AdjoinRoot.root q) + AdjoinRoot.root q := by
          rw [add_assoc, hadd, add_zero]
      _ = AdjoinRoot.root q := by rw [h0, zero_add]
  have hall_256 : ∀ z : K, z ^ (2 ^ 256) = z := by
    intro z
    induction z using AdjoinRoot.induction_on with
    | ih f =>
      induction f using Polynomial.induction_on' with
      | add f g ihf ihg =>
        rw [map_add]
        have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
        rw [add_pow_char_pow, ihf, ihg]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, mul_pow]
        have ha : (AdjoinRoot.of q a) ^ (2 ^ 256) = AdjoinRoot.of q a := by
          have h256 : (2 : Nat) ^ 256 ≠ 0 := by positivity
          have ha2 : a = 0 ∨ a = 1 := by
            fin_cases a
            · left; rfl
            · right; rfl
          rcases ha2 with rfl | rfl
          · rw [map_zero, zero_pow h256]
          · rw [map_one, one_pow]
        rw [ha, ← pow_mul, mul_comm n, pow_mul, hroot_frob]
  have hall_d : ∀ z : K, z ^ (2 ^ q.natDegree) = z := by
    intro z
    rw [← hcardK]
    exact FiniteField.pow_card z
  have hall_rem : ∀ z : K, z ^ (2 ^ (256 % q.natDegree)) = z := by
    intro z
    have hdiv : 256 = q.natDegree * (256 / q.natDegree) + 256 % q.natDegree :=
      (Nat.div_add_mod 256 q.natDegree).symm
    have hpow_mul : ∀ m : Nat, z ^ (2 ^ (q.natDegree * m)) = z := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [Nat.mul_succ, pow_add, pow_mul, ihm, hall_d]
    have h1 := hall_256 z
    conv_lhs at h1 => rw [hdiv, pow_add, pow_mul, hpow_mul]
    exact h1
  by_contra hndvd
  have hr_pos : 0 < 256 % q.natDegree :=
    Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hr_lt : 256 % q.natDegree < q.natDegree := Nat.mod_lt 256 hdeg_pos
  set r := 256 % q.natDegree
  have hpoly : (X ^ (2 ^ r) - X : Polynomial K) ≠ 0 := by
    intro h0
    have h1ne : (1 : Nat) ≠ 2 ^ r := by
      have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_pos
      omega
    have hc := congrArg (fun f : Polynomial K => f.coeff (2 ^ r)) h0
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, h1ne] at hc
  have hroots : ∀ z : K, z ∈ (X ^ (2 ^ r) - X : Polynomial K).roots := by
    intro z
    rw [Polynomial.mem_roots hpoly, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, hall_rem z, sub_self]
  have hcard_le : Fintype.card K ≤ (X ^ (2 ^ r) - X : Polynomial K).roots.toFinset.card := by
    calc Fintype.card K = (Finset.univ : Finset K).card := rfl
      _ ≤ (X ^ (2 ^ r) - X : Polynomial K).roots.toFinset.card := by
        apply Finset.card_le_card
        intro z _
        exact Multiset.mem_toFinset.mpr (hroots z)
  have hroots_le : (X ^ (2 ^ r) - X : Polynomial K).roots.toFinset.card ≤ 2 ^ r := by
    calc (X ^ (2 ^ r) - X : Polynomial K).roots.toFinset.card
        ≤ (X ^ (2 ^ r) - X : Polynomial K).roots.card := Multiset.toFinset_card_le _
      _ ≤ (X ^ (2 ^ r) - X : Polynomial K).natDegree := Polynomial.card_roots' _
      _ ≤ 2 ^ r := by
        calc (X ^ (2 ^ r) - X : Polynomial K).natDegree
            ≤ max (X ^ (2 ^ r) : Polynomial K).natDegree (X : Polynomial K).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ 2 ^ r := by
            simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X, max_le_iff]
            exact ⟨le_rfl, Nat.one_le_two_pow⟩
  have hle : 2 ^ q.natDegree ≤ 2 ^ r := by
    rw [← hcardK]
    exact le_trans hcard_le hroots_le
  have : q.natDegree ≤ r := (Nat.pow_le_pow_iff_right (by omega)).mp hle
  omega

/-- Rabin's irreducibility theorem for `p(X) = X^256 + X^10 + X^5 + X^2 + 1` over `GF(2)`. -/
theorem canopyModPoly_irreducible : Irreducible canopyModPoly := by
  by_contra hnot
  have hnu : ¬ IsUnit canopyModPoly := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [canopyModPoly_natDegree] at h0
    omega
  rw [irreducible_iff] at hnot
  push Not at hnot
  obtain ⟨a, b, hab, hanu, hbnu⟩ := hnot hnu
  have ha0 : a ≠ 0 := fun h => canopyModPoly_ne_zero (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => canopyModPoly_ne_zero (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 256 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, canopyModPoly_natDegree]
  have hsmall : ∃ c : Polynomial (ZMod 2), c ∣ canopyModPoly ∧ ¬ IsUnit c ∧ c.natDegree ≤ 128 := by
    by_cases ha : a.natDegree ≤ 128
    · exact ⟨a, ⟨b, hab⟩, hanu, ha⟩
    · exact ⟨b, ⟨a, by rw [hab, mul_comm]⟩, hbnu, by omega⟩
  obtain ⟨c, hc_dvd, hc_nu, hc_deg⟩ := hsmall
  have hc0 : c ≠ 0 := fun h => canopyModPoly_ne_zero (by rcases hc_dvd with ⟨d, hd⟩; rw [hd, h, zero_mul])
  obtain ⟨q, hq_irr, hq_dvd_c⟩ := WfDvdMonoid.exists_irreducible_factor hc_nu hc0
  have hq_dvd_p : q ∣ canopyModPoly := dvd_trans hq_dvd_c hc_dvd
  have hq_deg_le : q.natDegree ≤ 128 := le_trans (Polynomial.natDegree_le_of_dvd hq_dvd_c hc0) hc_deg
  have hq_deg_dvd_256 : q.natDegree ∣ 256 :=
    natDegree_dvd_of_irreducible_dvd_frobenius hq_irr (dvd_trans hq_dvd_p canopyModPoly_dvd_frobenius256)
  have hq_deg_dvd_128 : q.natDegree ∣ 128 := by
    obtain ⟨k, hk⟩ := hq_deg_dvd_256
    have hk2 : 2 ≤ k := by nlinarith
    have hkdvd : k ∣ 2 ^ 8 := ⟨q.natDegree, by linarith⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hkdvd
    cases j with
    | zero => rw [hj] at hk2; simp at hk2
    | succ j' =>
      refine ⟨2 ^ j', ?_⟩
      rw [hj, pow_succ'] at hk
      linarith
  have hq_dvd_frob128 : q ∣ (X : Polynomial (ZMod 2)) ^ (2 ^ 128) + X := by
    have : Fact (Irreducible q) := ⟨hq_irr⟩
    rw [← AdjoinRoot.mk_eq_zero, map_add, map_pow, AdjoinRoot.mk_X]
    obtain ⟨instFin, hcard⟩ := card_adjoinRoot_eq hq_irr
    let _ : Fintype (AdjoinRoot q) := instFin
    have hcardQ : Fintype.card (AdjoinRoot q) = 2 ^ q.natDegree := hcard
    have hall_d : ∀ z : AdjoinRoot q, z ^ (2 ^ q.natDegree) = z := by
      intro z
      rw [← hcardQ]
      exact FiniteField.pow_card z
    obtain ⟨m, hm⟩ := hq_deg_dvd_128
    have hpow_mul : ∀ t : Nat, (AdjoinRoot.root q) ^ (2 ^ (q.natDegree * t)) = AdjoinRoot.root q := by
      intro t
      induction t with
      | zero => simp
      | succ t iht => rw [Nat.mul_succ, pow_add, pow_mul, iht, hall_d]
    rw [hm, hpow_mul]
    have hadd : ∀ z : AdjoinRoot q, z + z = 0 := by
      intro z
      induction z using AdjoinRoot.induction_on with
      | ih f => rw [← map_add, poly_zmod2_add_self, map_zero]
    exact hadd _
  have hunit : IsUnit q := canopyModPoly_isCoprime_frobenius128.isUnit_of_dvd' hq_dvd_frob128 hq_dvd_p
  exact hq_irr.not_isUnit hunit

instance : Fact (Irreducible canopyModPoly) := ⟨canopyModPoly_irreducible⟩

/-- Elements of `GF(2^256)` represented directly as 256-bit words (little-endian
polynomial coefficients over `GF(2)`), matching Canopy's `H2F` representation. -/
structure GF256 where
  bits : BitVec 256
  deriving DecidableEq, Repr

/-- Exact bijective `H2F` injection from 256-bit hash digests to `GF(2^256)`. -/
def H2F : BitVec 256 ≃ GF256 where
  toFun := GF256.mk
  invFun := GF256.bits
  left_inv _ := rfl
  right_inv _ := rfl

lemma H2F_injective : Function.Injective H2F := H2F.injective

/-- Canonical map `GF256 → AdjoinRoot canopyModPoly`. -/
noncomputable def GF256.toAdjoinRoot (a : GF256) : AdjoinRoot canopyModPoly :=
  AdjoinRoot.mk canopyModPoly (gf2Poly a.bits.toNat)

private lemma gf2Poly_toAdjoinRoot_injective : Function.Injective GF256.toAdjoinRoot := by
  intro a b hab
  have hsub : AdjoinRoot.mk canopyModPoly (gf2Poly (a.bits.toNat ^^^ b.bits.toNat)) = 0 := by
    rw [gf2Poly_xor, map_add]
    change a.toAdjoinRoot + b.toAdjoinRoot = 0
    rw [hab]
    induction b.toAdjoinRoot using AdjoinRoot.induction_on with
    | ih f => rw [← map_add, poly_zmod2_add_self, map_zero]
  have hdvd : canopyModPoly ∣ gf2Poly (a.bits.toNat ^^^ b.bits.toNat) :=
    AdjoinRoot.mk_eq_zero.mp hsub
  have hlt : a.bits.toNat ^^^ b.bits.toNat < 2 ^ 256 :=
    Nat.xor_lt_two_pow a.bits.isLt b.bits.isLt
  have hdeg : (gf2Poly (a.bits.toNat ^^^ b.bits.toNat)).natDegree < 256 :=
    gf2Poly_natDegree_lt hlt (by omega)
  have hzero : gf2Poly (a.bits.toNat ^^^ b.bits.toNat) = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [canopyModPoly_natDegree] at hle
    omega
  have hxor0 : a.bits.toNat ^^^ b.bits.toNat = 0 := gf2Poly_injective (hzero.trans gf2Poly_zero.symm)
  have hnat : a.bits.toNat = b.bits.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => n.testBit i) hxor0
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : a.bits.toNat.testBit i <;> cases hb : b.bits.toNat.testBit i <;> simp [ha, hb] at hi ⊢
  cases a; cases b
  congr 1
  exact BitVec.eq_of_toNat_eq hnat

/-- Convert any polynomial over `GF(2)` of degree `< 256` to a 256-bit word. -/
noncomputable def polyToNat256 (f : Polynomial (ZMod 2)) : Nat :=
  (List.range 256).foldl (fun acc i => if f.coeff i = 1 then acc ^^^ (1 <<< i) else acc) 0

private lemma polyToNat256_testBit_aux (f : Polynomial (ZMod 2)) (k i : Nat) :
    ((List.range k).foldl (fun acc j => if f.coeff j = 1 then acc ^^^ (1 <<< j) else acc) 0).testBit i =
      (decide (i < k) && decide (f.coeff i = 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs with hc
    · rw [Nat.testBit_xor, ih, Nat.testBit_shiftLeft]
      by_cases hik : i = k
      · subst hik
        simp [hc]
      · by_cases hlt : i < k
        · have hlt' : i < k + 1 := by omega
          have hge : decide (i ≥ k) = false := by simp [ge_iff_le]; omega
          simp [hlt, hlt', hge]
        · have hlt' : ¬ i < k + 1 := by omega
          have h1f : (1 : Nat).testBit (i - k) = false := by
            have hlt1 : (1 : Nat) < 2 ^ (i - k) := by
              have : 2 ^ 1 ≤ 2 ^ (i - k) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            exact nat_testBit_false_of_lt hlt1
          simp [hlt, hlt', h1f]
    · rw [ih]
      by_cases hik : i = k
      · subst hik
        simp [hc]
      · by_cases hlt : i < k
        · have hlt' : i < k + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ i < k + 1 := by omega
          simp [hlt, hlt']

private lemma polyToNat256_lt (f : Polynomial (ZMod 2)) : polyToNat256 f < 2 ^ 256 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [polyToNat256, polyToNat256_testBit_aux]
  have : ¬ i < 256 := by omega
  simp [this]

private lemma gf2Poly_polyToNat256 {f : Polynomial (ZMod 2)} (hf : f.natDegree < 256) :
    gf2Poly (polyToNat256 f) = f := by
  ext i
  rw [gf2Poly_coeff, polyToNat256, polyToNat256_testBit_aux]
  by_cases hi : i < 256
  · simp only [hi, decide_true, Bool.true_and]
    have hcases : f.coeff i = 0 ∨ f.coeff i = 1 := by
      generalize f.coeff i = c
      fin_cases c
      · left; rfl
      · right; rfl
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp only [hi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma gf2Poly_toAdjoinRoot_surjective : Function.Surjective GF256.toAdjoinRoot := by
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih f =>
    let r := f %ₘ canopyModPoly
    have hr_deg : r.natDegree < 256 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hlt := Polynomial.degree_modByMonic_lt f canopyModPoly_monic
        rw [← canopyModPoly_natDegree]
        exact (Polynomial.natDegree_lt_natDegree_iff hr0).mpr hlt
    refine ⟨⟨BitVec.ofNat 256 (polyToNat256 r)⟩, ?_⟩
    unfold GF256.toAdjoinRoot
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (polyToNat256_lt r), gf2Poly_polyToNat256 hr_deg]
    have hdiv := Polynomial.modByMonic_add_div f canopyModPoly
    have hmk : AdjoinRoot.mk canopyModPoly (r + canopyModPoly * (f /ₘ canopyModPoly)) =
        AdjoinRoot.mk canopyModPoly f := congrArg (AdjoinRoot.mk canopyModPoly) hdiv
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
    exact hmk

/-- Bijection between `GF256` (256-bit words) and `AdjoinRoot canopyModPoly`. -/
noncomputable def GF256.equivAdjoinRoot : GF256 ≃ AdjoinRoot canopyModPoly :=
  Equiv.ofBijective GF256.toAdjoinRoot
    ⟨gf2Poly_toAdjoinRoot_injective, gf2Poly_toAdjoinRoot_surjective⟩

/-- Concrete multiplication in `GF(2^256)` via carry-less product and modular reduction. -/
def GF256.mul (a b : GF256) : GF256 :=
  ⟨BitVec.ofNat 256 (reduce512ModP (natPolyMul256 a.bits.toNat b.bits.toNat))⟩

/-- Concrete addition in `GF(2^256)` is bitwise XOR. -/
def GF256.add (a b : GF256) : GF256 := ⟨a.bits ^^^ b.bits⟩

/-- Multiplication by `X` modulo `X^256 + X^10 + X^5 + X^2 + 1`. -/
def GF256.mulX (a : GF256) : GF256 :=
  let shifted := a.bits <<< 1
  if a.bits.msb then ⟨shifted ^^^ BitVec.ofNat 256 canopyModMask⟩ else ⟨shifted⟩

/-- Branchless 12-bit constant multiplication `a * g` over `GF(2^256)`, matching
the exact 12-iteration loop executed by the RV64IM Canopy programs. -/
def GF256.mul12Loop : Nat → GF256 → GF256 → BitVec 12 → GF256
  | 0, acc, _, _ => acc
  | k + 1, acc, cur, g =>
    let acc' := if g.getLsbD 0 then GF256.add acc cur else acc
    let cur' := GF256.mulX cur
    GF256.mul12Loop k acc' cur' (g >>> 1)

def GF256.mul12 (a : GF256) (g : BitVec 12) : GF256 :=
  GF256.mul12Loop 12 ⟨0⟩ a g

lemma GF256.toAdjoinRoot_zero : GF256.toAdjoinRoot ⟨0⟩ = 0 := by
  simp [GF256.toAdjoinRoot, gf2Poly_zero]

lemma GF256.toAdjoinRoot_one : GF256.toAdjoinRoot ⟨1⟩ = 1 := by
  simp [GF256.toAdjoinRoot, gf2Poly_one]

lemma GF256.toAdjoinRoot_add (a b : GF256) :
    GF256.toAdjoinRoot (GF256.add a b) = GF256.toAdjoinRoot a + GF256.toAdjoinRoot b := by
  simp [GF256.toAdjoinRoot, GF256.add, BitVec.toNat_xor, gf2Poly_xor, map_add]

lemma GF256.toAdjoinRoot_mul (a b : GF256) :
    GF256.toAdjoinRoot (GF256.mul a b) = GF256.toAdjoinRoot a * GF256.toAdjoinRoot b := by
  unfold GF256.toAdjoinRoot GF256.mul natPolyMul256
  have hprod : natPolyMulPow2 8 a.bits.toNat b.bits.toNat < 2 ^ 512 :=
    natPolyMulPow2_lt 8 a.bits.toNat b.bits.toNat 256 a.bits.isLt
  have hred : reduce512ModP (natPolyMulPow2 8 a.bits.toNat b.bits.toNat) < 2 ^ 256 :=
    reduce512ModP_lt hprod
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hred, gf2Poly_reduce512ModP_modEq,
    gf2Poly_natPolyMulPow2 8 a.bits.toNat b.bits.toNat b.bits.isLt, map_mul]

/-- Transport the `Field` structure from `AdjoinRoot canopyModPoly` across `GF256.equivAdjoinRoot`. -/
noncomputable instance instFieldGF256 : Field GF256 :=
  GF256.equivAdjoinRoot.field

noncomputable instance instFintypeGF256 : Fintype GF256 :=
  have : Finite GF256 := Finite.of_equiv (Fin (2 ^ 256))
    ⟨fun i => ⟨BitVec.ofFin i⟩, fun a => a.bits.toFin, fun _ => rfl, fun _ => rfl⟩
  Fintype.ofFinite GF256

theorem GF256.card : Fintype.card GF256 = 2 ^ 256 := by
  rw [Fintype.card_congr (Equiv.symm ⟨fun i : Fin (2 ^ 256) => (⟨BitVec.ofFin i⟩ : GF256),
    fun a => a.bits.toFin, fun _ => rfl, fun _ => rfl⟩)]
  simp

lemma GF256.zero_eq : (0 : GF256) = ⟨0⟩ := by
  apply GF256.equivAdjoinRoot.injective
  change GF256.equivAdjoinRoot (GF256.equivAdjoinRoot.symm 0) = GF256.toAdjoinRoot ⟨0⟩
  rw [Equiv.apply_symm_apply, GF256.toAdjoinRoot_zero]

lemma GF256.one_eq : (1 : GF256) = ⟨1⟩ := by
  apply GF256.equivAdjoinRoot.injective
  change GF256.equivAdjoinRoot (GF256.equivAdjoinRoot.symm 1) = GF256.toAdjoinRoot ⟨1⟩
  rw [Equiv.apply_symm_apply, GF256.toAdjoinRoot_one]

lemma GF256.add_eq (a b : GF256) : a + b = GF256.add a b := by
  apply GF256.equivAdjoinRoot.injective
  change GF256.equivAdjoinRoot (GF256.equivAdjoinRoot.symm (GF256.equivAdjoinRoot a + GF256.equivAdjoinRoot b)) =
    GF256.toAdjoinRoot (GF256.add a b)
  rw [Equiv.apply_symm_apply, GF256.toAdjoinRoot_add]
  rfl

lemma GF256.mul_eq (a b : GF256) : a * b = GF256.mul a b := by
  apply GF256.equivAdjoinRoot.injective
  change GF256.equivAdjoinRoot (GF256.equivAdjoinRoot.symm (GF256.equivAdjoinRoot a * GF256.equivAdjoinRoot b)) =
    GF256.toAdjoinRoot (GF256.mul a b)
  rw [Equiv.apply_symm_apply, GF256.toAdjoinRoot_mul]
  rfl

lemma GF256.add_bits (a b : GF256) : (a + b).bits = a.bits ^^^ b.bits := by
  rw [GF256.add_eq]; rfl

lemma GF256.add_self (a : GF256) : a + a = 0 := by
  rw [GF256.add_eq, GF256.zero_eq]
  cases a; simp [GF256.add]

lemma GF256.mulX_eq_mul_two (a : GF256) : GF256.mulX a = a * ⟨BitVec.ofNat 256 2⟩ := by
  rw [GF256.mul_eq]
  apply GF256.equivAdjoinRoot.injective
  change GF256.toAdjoinRoot (GF256.mulX a) = GF256.toAdjoinRoot (GF256.mul a ⟨BitVec.ofNat 256 2⟩)
  rw [GF256.toAdjoinRoot_mul]
  have h2 : GF256.toAdjoinRoot ⟨BitVec.ofNat 256 2⟩ = AdjoinRoot.mk canopyModPoly X := by
    unfold GF256.toAdjoinRoot
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt two_lt_two_pow_256, gf2Poly_two]
  rw [h2]
  change AdjoinRoot.mk canopyModPoly (gf2Poly (GF256.mulX a).bits.toNat) =
    AdjoinRoot.mk canopyModPoly (gf2Poly a.bits.toNat) * AdjoinRoot.mk canopyModPoly X
  have hsh : X * gf2Poly a.bits.toNat = gf2Poly (a.bits.toNat <<< 1) := by
    rw [gf2Poly_shiftLeft, pow_one]
  rw [← map_mul, mul_comm, hsh]
  have hsplit : a.bits.toNat <<< 1 =
      (a.bits <<< 1).toNat ^^^ (if a.bits.msb then 2 ^ 256 else 0) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft]
    by_cases hi : i < 256
    · have hne : (256 : Nat) ≠ i := by omega
      cases hmsb : a.bits.msb
      · simp [hi]
      · simp only [↓reduceIte]
        rw [Nat.testBit_two_pow]
        simp [hi, hne]
    · by_cases heq : i = 256
      · subst heq
        have hmsb_eq : a.bits.msb = a.bits.toNat.testBit 255 := by
          rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by omega)]
          rfl
        cases hmsb : a.bits.msb
        · rw [hmsb] at hmsb_eq
          simp [← hmsb_eq]
        · rw [hmsb] at hmsb_eq
          simp only [↓reduceIte]
          rw [Nat.testBit_two_pow]
          simp [← hmsb_eq]
      · have hne : (256 : Nat) ≠ i := by omega
        have hzero1 : a.bits.toNat.testBit (i - 1) = false :=
          nat_testBit_false_of_lt (lt_of_lt_of_le a.bits.isLt
            (Nat.pow_le_pow_right (by omega) (by omega)))
        cases hmsb : a.bits.msb
        · simp [hi, hzero1]
        · simp only [↓reduceIte]
          rw [Nat.testBit_two_pow]
          simp [hi, hzero1, hne]
  rw [hsplit, gf2Poly_xor]
  unfold GF256.mulX
  cases hmsb : a.bits.msb
  · simp [gf2Poly_zero]
  · have h256m : gf2Poly (2 ^ 256) = monomial 256 (1 : ZMod 2) := by
      rw [← shiftLeft_one_eq_two_pow, gf2Poly_pow_two, Polynomial.X_pow_eq_monomial]
    have hmask : (BitVec.ofNat 256 canopyModMask).toNat = canopyModMask := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide : canopyModMask < 2 ^ 11)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [↓reduceIte, BitVec.toNat_xor, hmask, gf2Poly_xor, h256m, gf2Poly_canopyModMask]
    have hAB : AdjoinRoot.mk canopyModPoly (X ^ 10 + X ^ 5 + X ^ 2 + 1) =
        AdjoinRoot.mk canopyModPoly (monomial 256 (1 : ZMod 2)) := by
      have h0 : AdjoinRoot.mk canopyModPoly
          (monomial 256 (1 : ZMod 2) + (X ^ 10 + X ^ 5 + X ^ 2 + 1)) = 0 := AdjoinRoot.mk_self
      rw [map_add] at h0
      have hadd : ∀ z : AdjoinRoot canopyModPoly, z + z = 0 := by
        intro z; induction z using AdjoinRoot.induction_on with
        | ih f => rw [← map_add, poly_zmod2_add_self, map_zero]
      have hsym := hadd (AdjoinRoot.mk canopyModPoly (monomial 256 (1 : ZMod 2)))
      generalize AdjoinRoot.mk canopyModPoly (monomial 256 (1 : ZMod 2)) = A at h0 hsym ⊢
      generalize AdjoinRoot.mk canopyModPoly (X ^ 10 + X ^ 5 + X ^ 2 + 1) = B at h0 ⊢
      calc B = (A + B) + A := by rw [add_comm A B, add_assoc, hsym, add_zero]
        _ = A := by rw [h0, zero_add]
    have hstep : ∀ (f g1 g2 : Polynomial (ZMod 2)),
        AdjoinRoot.mk canopyModPoly g1 = AdjoinRoot.mk canopyModPoly g2 →
        AdjoinRoot.mk canopyModPoly (f + g1) = AdjoinRoot.mk canopyModPoly (f + g2) := by
      intro f g1 g2 h; rw [map_add, map_add, h]
    exact hstep _ _ _ hAB

lemma GF256.mul12Loop_eq (k : Nat) (acc cur : GF256) (g : BitVec 12) (hg : g.toNat < 2 ^ k) :
    GF256.mul12Loop k acc cur g = acc + cur * ⟨g.zeroExtend 256⟩ := by
  induction k generalizing acc cur g with
  | zero =>
    have hg0 : g = 0 := BitVec.eq_of_toNat_eq (by
      have h0 : (0 : BitVec 12).toNat = 0 := rfl
      rw [h0]; simp at hg; omega)
    subst hg0
    have hz : ((0 : BitVec 12).zeroExtend 256) = 0 := by decide
    rw [GF256.mul12Loop, hz, ← GF256.zero_eq, mul_zero, add_zero]
  | succ k ih =>
    unfold GF256.mul12Loop
    have hg1 : (g >>> 1).toNat < 2 ^ k := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
      exact Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hg)
    rw [ih _ _ _ hg1, GF256.mulX_eq_mul_two]
    have hsplit : (⟨g.zeroExtend 256⟩ : GF256) =
        (if g.getLsbD 0 then (1 : GF256) else 0) +
        ⟨BitVec.ofNat 256 2⟩ * ⟨(g >>> 1).zeroExtend 256⟩ := by
      rw [GF256.mul_eq, GF256.add_eq]
      apply GF256.equivAdjoinRoot.injective
      change GF256.toAdjoinRoot ⟨g.zeroExtend 256⟩ =
        GF256.toAdjoinRoot (GF256.add (if g.getLsbD 0 then (1 : GF256) else 0)
          (GF256.mul ⟨BitVec.ofNat 256 2⟩ ⟨(g >>> 1).zeroExtend 256⟩))
      rw [GF256.toAdjoinRoot_add, GF256.toAdjoinRoot_mul]
      have h2 : AdjoinRoot.mk canopyModPoly (gf2Poly (BitVec.ofNat 256 2).toNat) =
          AdjoinRoot.mk canopyModPoly X := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt two_lt_two_pow_256, gf2Poly_two]
      have hz1 : (g.zeroExtend 256).toNat = g.toNat := by
        rw [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le g.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      have hz2 : ((g >>> 1).zeroExtend 256).toNat = g.toNat / 2 := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le (lt_of_le_of_lt (Nat.div_le_self _ _) g.isLt)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      unfold GF256.toAdjoinRoot
      rw [hz1, gf2Poly_unfold g.toNat, map_add, map_mul, h2, hz2]
      congr 1
      have hlsb : g.getLsbD 0 = decide (g.toNat % 2 = 1) := by
        rw [BitVec.getLsbD_eq_getElem (by omega)]
        change g.toNat.testBit 0 = decide (g.toNat % 2 = 1)
        simp [Nat.testBit_zero]
      rw [hlsb]
      by_cases hodd : g.toNat % 2 = 1
      · simp [hodd, GF256.one_eq, gf2Poly_one]
      · simp [hodd, GF256.zero_eq, gf2Poly_zero]
    rw [hsplit]
    split_ifs with h0
    · rw [← GF256.add_eq]
      ring
    · ring

/-- Our branchless 12-bit loop `mul12` computes exact `GF(2^256)` field multiplication. -/
theorem GF256.mul12_eq_mul (a : GF256) (g : BitVec 12) :
    GF256.mul12 a g = a * ⟨g.zeroExtend 256⟩ := by
  unfold GF256.mul12
  rw [GF256.mul12Loop_eq 12 ⟨0⟩ a g g.isLt, ← GF256.zero_eq, zero_add]

/-! ## 4×64-bit Limb Characterization for RV64IM Refinement

The RV64IM Canopy programs represent each 256-bit `GF256` element across four
64-bit general-purpose registers `(w0, w1, w2, w3)` in little-endian order. -/

def ofLimbs (w0 w1 w2 w3 : BitVec 64) : BitVec 256 :=
  w3 ++ w2 ++ w1 ++ w0

def limb0 (x : BitVec 256) : BitVec 64 := x.extractLsb' 0 64
def limb1 (x : BitVec 256) : BitVec 64 := x.extractLsb' 64 64
def limb2 (x : BitVec 256) : BitVec 64 := x.extractLsb' 128 64
def limb3 (x : BitVec 256) : BitVec 64 := x.extractLsb' 192 64

lemma ofLimbs_getLsbD (w0 w1 w2 w3 : BitVec 64) (i : Nat) :
    (ofLimbs w0 w1 w2 w3).getLsbD i =
      if i < 64 then w0.getLsbD i
      else if i < 128 then w1.getLsbD (i - 64)
      else if i < 192 then w2.getLsbD (i - 128)
      else if i < 256 then w3.getLsbD (i - 192)
      else false := by
  unfold ofLimbs
  rw [BitVec.getLsbD_append]
  by_cases h1 : i < 64
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    by_cases h2 : i < 128
    · have h2' : i - 64 < 64 := by omega
      simp [h2, h2']
    · have h2' : ¬ (i - 64 < 64) := by omega
      simp only [h2, h2', ↓reduceIte]
      rw [BitVec.getLsbD_append]
      by_cases h3 : i < 192
      · have hsub : i - 64 - 64 = i - 128 := by omega
        have h3' : i - 128 < 64 := by omega
        simp [h3, hsub, h3']
      · have h3' : ¬ (i - 64 - 64 < 64) := by omega
        have hsub : i - 64 - 64 - 64 = i - 192 := by omega
        simp only [h3, h3', ↓reduceIte, hsub]
        by_cases h4 : i < 256
        · simp [h4]
        · have hge : 64 ≤ i - 192 := by omega
          simp [h4, BitVec.getLsbD_of_ge _ _ hge]

lemma ofLimbs_limbs (x : BitVec 256) :
    ofLimbs (limb0 x) (limb1 x) (limb2 x) (limb3 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ofLimbs_getLsbD]
  unfold limb0 limb1 limb2 limb3
  by_cases h1 : i < 64
  · simp [h1]
  · by_cases h2 : i < 128
    · have h2' : i - 64 < 64 := by omega
      have hadd : 64 + (i - 64) = i := by omega
      simp [h1, h2, h2', hadd]
    · by_cases h3 : i < 192
      · have h3' : i - 128 < 64 := by omega
        have hadd : 128 + (i - 128) = i := by omega
        simp [h1, h2, h3, h3', hadd]
      · have h4' : i - 192 < 64 := by omega
        have hadd : 192 + (i - 192) = i := by omega
        simp [h1, h2, h3, hi, h4', hadd]

lemma ofLimbs_xor (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    ofLimbs a0 a1 a2 a3 ^^^ ofLimbs b0 b1 b2 b3 =
    ofLimbs (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, ofLimbs_getLsbD]
  by_cases h1 : i < 64
  · simp [h1]
  · by_cases h2 : i < 128
    · simp [h1, h2]
    · by_cases h3 : i < 192
      · simp [h1, h2, h3]
      · simp [h1, h2, h3, hi]

/-- Branchless RV64IM conditional mask: `0 - (g &&& 1)` is `allOnes` iff bit 0 of `g` is `1`. -/
def rvMask (g : BitVec 64) : BitVec 64 := 0 - (g &&& 1)

lemma rvMask_eq (g : BitVec 64) :
    rvMask g = if g.getLsbD 0 then BitVec.allOnes 64 else 0 := by
  unfold rvMask
  have hand : g &&& 1 = if g.getLsbD 0 then (1 : BitVec 64) else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and]
    cases i with
    | zero => cases g.getLsbD 0 <;> simp
    | succ j =>
      have h1 : (1 : BitVec 64).getLsbD (j + 1) = false := by
        change (BitVec.ofNat 64 1).getLsbD (j + 1) = false
        rw [BitVec.getLsbD_ofNat]
        have hf : (1 : Nat).testBit (j + 1) = false :=
          nat_testBit_false_of_lt (lt_of_lt_of_le (by omega : (1 : Nat) < 2 ^ 1)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hf]
      cases g.getLsbD 0 <;> simp [h1]
  rw [hand]
  cases g.getLsbD 0 <;> decide

lemma ofLimbs_condXor (a0 a1 a2 a3 b0 b1 b2 b3 g : BitVec 64) :
    (if g.getLsbD 0 then ofLimbs a0 a1 a2 a3 ^^^ ofLimbs b0 b1 b2 b3 else ofLimbs a0 a1 a2 a3) =
    let m := rvMask g
    ofLimbs (a0 ^^^ (b0 &&& m)) (a1 ^^^ (b1 &&& m)) (a2 ^^^ (b2 &&& m)) (a3 ^^^ (b3 &&& m)) := by
  dsimp only
  rw [rvMask_eq]
  cases g.getLsbD 0
  · simp
  · simp only [↓reduceIte, BitVec.and_allOnes, ofLimbs_xor]

lemma sshiftRight_63_eq (w : BitVec 64) :
    w.sshiftRight 63 = if w.msb then BitVec.allOnes 64 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hmsb : w.msb = w.getLsbD 63 := by
    rw [BitVec.msb_eq_getLsbD_last]
  cases i with
  | zero =>
    have hlt0 : 63 + 0 < 64 := by omega
    have hge0 : ¬ (64 ≤ 0) := by omega
    simp only [hge0, decide_false, Bool.not_false, Bool.true_and, hlt0, ↓reduceIte, Nat.add_zero]
    cases h : w.msb
    · rw [h] at hmsb
      simp only [Bool.false_eq_true, ↓reduceIte]
      change w.getLsbD 63 = (0#64).getLsbD 0
      rw [BitVec.getLsbD_zero]
      exact hmsb.symm
    · rw [h] at hmsb
      simp only [↓reduceIte, BitVec.getLsbD_allOnes, hi, decide_true]
      exact hmsb.symm
  | succ j =>
    have hlt : ¬ (63 + (j + 1) < 64) := by omega
    have hge : ¬ (64 ≤ j + 1) := by omega
    simp only [hge, decide_false, Bool.not_false, Bool.true_and, hlt, ↓reduceIte]
    cases h : w.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change false = (0#64).getLsbD (j + 1)
      rw [BitVec.getLsbD_zero]
    · simp only [↓reduceIte, BitVec.getLsbD_allOnes, hi, decide_true]

private lemma ofLimbs_shiftLeft1 (w0 w1 w2 w3 : BitVec 64) :
    ofLimbs w0 w1 w2 w3 <<< 1 =
    ofLimbs (w0 <<< 1) ((w1 <<< 1) ||| (w0 >>> 63))
      ((w2 <<< 1) ||| (w1 >>> 63)) ((w3 <<< 1) ||| (w2 >>> 63)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, ofLimbs_getLsbD, ofLimbs_getLsbD]
  cases i with
  | zero => simp [BitVec.getLsbD_shiftLeft]
  | succ j =>
    simp only [hi, decide_true, Bool.true_and, Nat.succ_lt_succ_iff, Nat.not_lt_zero,
      decide_false, Bool.not_false, Nat.add_sub_cancel]
    by_cases h1 : j < 63
    · have hj : j < 64 := by omega
      simp only [h1, hj, ↓reduceIte, BitVec.getLsbD_shiftLeft, decide_true, Nat.succ_lt_succ_iff,
        Nat.not_lt_zero, decide_false, Bool.not_false, Bool.true_and, Nat.add_sub_cancel]
    · by_cases h1e : j = 63
      · subst h1e
        simp
      · by_cases h2 : j < 127
        · have hj1 : ¬ j < 64 := by omega
          have hj2 : j < 128 := by omega
          have hk : j + 1 - 64 < 64 := by omega
          have hk1 : ¬ (j + 1 - 64 < 1) := by omega
          have hsub : j + 1 - 64 - 1 = j - 64 := by omega
          have h63 : 64 ≤ 63 + (j + 1 - 64) := by omega
          simp only [h1, h2, hj1, hj2, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_ushiftRight, hk, hk1, hsub, decide_true, decide_false, Bool.not_false,
            Bool.true_and, BitVec.getLsbD_of_ge _ _ h63, Bool.or_false]
        · by_cases h2e : j = 127
          · subst h2e
            simp
          · by_cases h3 : j < 191
            · have hj1 : ¬ j < 64 := by omega
              have hj2 : ¬ j < 128 := by omega
              have hj3 : j < 192 := by omega
              have hk : j + 1 - 128 < 64 := by omega
              have hk1 : ¬ (j + 1 - 128 < 1) := by omega
              have hsub : j + 1 - 128 - 1 = j - 128 := by omega
              have h63 : 64 ≤ 63 + (j + 1 - 128) := by omega
              simp only [h1, h2, h3, hj1, hj2, hj3, ↓reduceIte, BitVec.getLsbD_or,
                BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hk, hk1, hsub,
                decide_true, decide_false, Bool.not_false, Bool.true_and,
                BitVec.getLsbD_of_ge _ _ h63, Bool.or_false]
            · by_cases h3e : j = 191
              · subst h3e
                simp
              · have hj1 : ¬ j < 64 := by omega
                have hj2 : ¬ j < 128 := by omega
                have hj3 : ¬ j < 192 := by omega
                have hj4 : j < 256 := by omega
                have hk : j + 1 - 192 < 64 := by omega
                have hk1 : ¬ (j + 1 - 192 < 1) := by omega
                have hsub : j + 1 - 192 - 1 = j - 192 := by omega
                have h63 : 64 ≤ 63 + (j + 1 - 192) := by omega
                simp only [h1, h2, h3, hj1, hj2, hj3, hj4, ↓reduceIte, BitVec.getLsbD_or,
                  BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hk, hk1, hsub,
                  decide_true, decide_false, Bool.not_false, Bool.true_and,
                  BitVec.getLsbD_of_ge _ _ h63, Bool.or_false]

/-- Exact 4-limb RV64IM formula for `GF256.mulX`: arithmetic right-shift `w3 >>> 63`
generates the reduction mask `red = (w3.sshiftRight 63) &&& 0x425`. -/
theorem GF256.mulX_ofLimbs (w0 w1 w2 w3 : BitVec 64) :
    (GF256.mulX ⟨ofLimbs w0 w1 w2 w3⟩).bits =
    let red : BitVec 64 := w3.sshiftRight 63 &&& BitVec.ofNat 64 0x425
    ofLimbs
      ((w0 <<< 1) ^^^ red)
      ((w1 <<< 1) ||| (w0 >>> 63))
      ((w2 <<< 1) ||| (w1 >>> 63))
      ((w3 <<< 1) ||| (w2 >>> 63)) := by
  dsimp only
  unfold GF256.mulX canopyModMask
  have hmsb : (ofLimbs w0 w1 w2 w3).msb = w3.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, ofLimbs_getLsbD]
    simp
  rw [hmsb, sshiftRight_63_eq, ofLimbs_shiftLeft1]
  have hmask : BitVec.ofNat 256 0x425 = ofLimbs (BitVec.ofNat 64 0x425) 0 0 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [ofLimbs_getLsbD, BitVec.getLsbD_ofNat]
    by_cases h1 : i < 64
    · simp only [h1, hi, ↓reduceIte, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
    · have hf : (0x425 : Nat).testBit i = false :=
        nat_testBit_false_of_lt (lt_of_lt_of_le (by decide : (0x425 : Nat) < 2 ^ 11)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      by_cases h2 : i < 128
      · simp [h1, h2, hf]
      · by_cases h3 : i < 192
        · simp [h1, h2, h3, hf]
        · simp [h1, h2, h3, hi, hf]
  cases w3.msb
  · simp
  · simp only [↓reduceIte, BitVec.allOnes_and, hmask, ofLimbs_xor]
    simp

end CommitGolfCandidate
