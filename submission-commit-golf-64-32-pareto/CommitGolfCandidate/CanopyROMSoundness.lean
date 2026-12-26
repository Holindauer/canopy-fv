import CommitGolfCandidate.CanopyROMTrace
import CommitGolfCandidate.Probability

/-!
# Adaptive ROM Soundness for Canopy Sumcheck-VCR + BaseFold

Proves full 120-bit adaptive binding soundness in the random oracle model (`logRun`) for the
Canopy Sumcheck-VCR + BaseFold upper commitment scheme:

1. **Per-step bad set `stepBadSet log x`** (`card ≤ 3 * log.length + 65560`):
   unions collisions (`≤ log.length`), backward hits + domain tags (`≤ 2 * log.length + 65545`),
   and per-round algebraic bad challenges (`algBadSet`, `≤ 15`: `rdxBadSet`, `bfBadChallenge`,
   `scBadChallenge`).
2. **50-slice uniform seed bound (`prEvent_allSlicesIn_le`)**:
   explicit bijection `BitVec 256 ≃ (Fin 50 → Fin 32) × BitVec 6` proves that all 50 slices of a
   uniform 256-bit seed fall in `S` (`|S| ≤ 24`) with probability `≤ (3 / 4)^50`.
3. **7-seed multiplicative supermartingale (`seedPotential`)**:
   bounds `Pr[LogGood ∧ HasBadQuery] ≤ N * (3 / 4)^350`.
4. **Deterministic extraction (`extract_mode0_of_good_log`, `extract_mode1_of_good_log`)**:
   whenever `LogGood log` and `¬ HasBadQuery log`, any verified Mode 0 or Mode 1 proof extracts a
   cap vector `m : Fin 16 → GF256` within Hamming distance `≤ 16` of `extractCosetWord log 0 _ rt`
   that agrees with every opened cap root.
5. **Unified arithmetic bound (`canopy_rom_arithmetic_bound`)**:
   for all `1 ≤ budget ≤ 2^120` and `N = budget + 13000`, the total error is `≤ budget / 2^120`.
-/

namespace CommitGolfCandidate.CanopyROMSoundness

open CommitGolf
open OracleComp OracleSpec
open CommitGolfCandidate
open CommitGolfCandidate.CanopyProximity
open CommitGolfCandidate.CanopySumcheck
open CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.CanopyROMTrace

/-! ## 1. Per-Step Algebraic & Structural Bad Sets -/

private lemma ennreal_div_pow (a b : ENNReal) (n : Nat) : (a / b) ^ n = a ^ n / b ^ n := by
  simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

open Classical in
/-- Decoded level-0 message within unique-decoding radius `16` of `c0`, if one exists. -/
noncomputable def decodeMsg0 (c0 : Fin 64 → GF256) : Option (Fin 16 → GF256) :=
  if h : ∃ m : Fin 16 → GF256, hammingDist c0 (bfEncode 0 m) ≤ bfRadius 0 then
    some h.choose
  else none

lemma decodeMsg0_eq_some {c0 : Fin 64 → GF256} {m : Fin 16 → GF256}
    (h : hammingDist c0 (bfEncode 0 m) ≤ bfRadius 0) :
    decodeMsg0 c0 = some m := by
  classical
  unfold decodeMsg0
  have hex : ∃ m' : Fin 16 → GF256, hammingDist c0 (bfEncode 0 m') ≤ bfRadius 0 := ⟨m, h⟩
  rw [dite_eq_left hex]
  congr 1
  exact unique_decoding 0 (by omega) c0 hex.choose m hex.choose_spec h

/-- Helper returning `scBadChallenge` if `dec` is `some m` and `innerProd y W ≠ claim`, else `∅`. -/
noncomputable def optScBad (j : Nat) (hj : j < 4)
    (yOpt : Option (Fin (bfMsgLen j) → GF256))
    (W : Fin (bfMsgLen j) → GF256) (claim c0 c2 : GF256) : Finset GF256 :=
  match yOpt with
  | none => ∅
  | some y => if innerProd y W ≠ claim then scBadChallenge j hj y W claim c0 c2 else ∅

private lemma card_optScBad_le (j : Nat) (hj : j < 4)
    (yOpt : Option (Fin (bfMsgLen j) → GF256))
    (W : Fin (bfMsgLen j) → GF256) (claim c0 c2 : GF256) :
    (optScBad j hj yOpt W claim c0 c2).card ≤ 2 := by
  unfold optScBad
  cases yOpt with
  | none => simp
  | some y =>
    dsimp only
    split_ifs with hne
    · exact card_scBadChallenge_le j hj y W claim c0 c2
    · simp

/-- Helper returning `(rdxBadSet m0 claims).image gfToDigest` if `m0Opt = some m0` and `m0` disagrees with `claims`. -/
noncomputable def optRdxBad (m0Opt : Option (Fin 16 → GF256))
    (claims : List (Fin 16 × GF256)) : Finset Digest :=
  match m0Opt with
  | some m0 =>
    if ∃ p ∈ claims, m0 p.1 ≠ p.2 then (rdxBadSet m0 claims).image gfToDigest else ∅
  | none => ∅

private lemma card_optRdxBad_le (m0Opt : Option (Fin 16 → GF256))
    (claims : List (Fin 16 × GF256)) (hlen : claims.length ≤ 16) :
    (optRdxBad m0Opt claims).card ≤ 15 := by
  unfold optRdxBad
  cases m0Opt with
  | none => simp
  | some m0 =>
    dsimp only
    split_ifs with hdis
    · refine Finset.card_image_le.trans ?_
      have hcard := card_rdxBadSet_le m0 claims hdis
      omega
    · simp

noncomputable def algBadGamma (log : QueryLog) (mask : Nat) (rt : Digest)
    (absorbed : List Digest) (R : Digest) : Finset Digest :=
  let claims := (capsOfMask mask).zip ((absorbed ++ [R]).map digestToGF)
  optRdxBad (decodeMsg0 (extractCosetWord log 0 (by omega) rt)) claims

/-- Reusable algebraic bad set for round `j ∈ {0, 1, 2, 3}`: union of BaseFold & sumcheck bad challenges. -/
noncomputable def mkAlgBad (j : Nat) (hj : j < 4)
    (cj : Fin (bfCodeLen j) → GF256)
    (yjOpt : Option (Fin (bfMsgLen j) → GF256))
    (Wj : Fin (bfMsgLen j) → GF256) (claimj c0j c2j : GF256) : Finset Digest :=
  (bfBadChallenge j hj cj ∪ optScBad j hj yjOpt Wj claimj c0j c2j).image gfToDigest

private lemma card_mkAlgBad_le (j : Nat) (hj : j < 4)
    (cj : Fin (bfCodeLen j) → GF256)
    (yjOpt : Option (Fin (bfMsgLen j) → GF256))
    (Wj : Fin (bfMsgLen j) → GF256) (claimj c0j c2j : GF256) :
    (mkAlgBad j hj cj yjOpt Wj claimj c0j c2j).card ≤ CanopyProximity.bfRadius (j + 1) + 3 := by
  unfold mkAlgBad
  refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := card_bfBadChallenge_le j hj cj
  have h2 := card_optScBad_le j hj yjOpt Wj claimj c0j c2j
  omega

private lemma mem_mkAlgBad_bf {j : Nat} {hj : j < 4}
    {cj : Fin (bfCodeLen j) → GF256}
    {yjOpt : Option (Fin (bfMsgLen j) → GF256)}
    {Wj : Fin (bfMsgLen j) → GF256} {claimj c0j c2j : GF256} {y : Digest}
    (hy : digestToGF y ∈ bfBadChallenge j hj cj) :
    y ∈ mkAlgBad j hj cj yjOpt Wj claimj c0j c2j :=
  Finset.mem_image.mpr ⟨digestToGF y, Finset.mem_union_left _ hy, gfToDigest_digestToGF y⟩

private lemma mem_mkAlgBad_sc {j : Nat} {hj : j < 4}
    {cj : Fin (bfCodeLen j) → GF256}
    {yj : Fin (bfMsgLen j) → GF256}
    {Wj : Fin (bfMsgLen j) → GF256} {claimj c0j c2j : GF256} {y : Digest}
    (hne : innerProd yj Wj ≠ claimj)
    (hy : digestToGF y ∈ scBadChallenge j hj yj Wj claimj c0j c2j) :
    y ∈ mkAlgBad j hj cj (some yj) Wj claimj c0j c2j := by
  refine Finset.mem_image.mpr ⟨digestToGF y, Finset.mem_union_right _ ?_, gfToDigest_digestToGF y⟩
  unfold optScBad; dsimp only; rw [ite_eq_left hne]; exact hy

noncomputable def algBadR1 (log : QueryLog) (mask : Nat) (rt : Digest)
    (absorbed outs : List Digest) (R : Digest) : Finset Digest :=
  let t := (capsOfMask mask).length
  let c0 := extractCosetWord log 0 (by omega) rt
  let claims := (capsOfMask mask).zip ((absorbed.take t).map digestToGF)
  let gamma := digestToGF (outs.getD t 0)
  mkAlgBad 0 (by omega) c0 (decodeMsg0 c0)
    (rdxWeight claims gamma) (rdxTarget claims gamma)
    (digestToGF (absorbed.getD t 0)) (digestToGF R)

noncomputable def algBadR2 (log : QueryLog) (mask : Nat) (rt : Digest)
    (absorbed outs : List Digest) (R : Digest) : Finset Digest :=
  let t := (capsOfMask mask).length
  let c0 := extractCosetWord log 0 (by omega) rt
  let c1 := extractCosetWord log 1 (by omega) (absorbed.getD (t + 2) 0)
  let claims := (capsOfMask mask).zip ((absorbed.take t).map digestToGF)
  let gamma := digestToGF (outs.getD t 0)
  let r1 := digestToGF (outs.getD (t + 2) 0)
  mkAlgBad 1 (by omega) c1
    ((decodeMsg0 c0).map fun m0 => bfFoldMsg 0 (by omega) m0 r1)
    (bfFoldMsg 0 (by omega) (rdxWeight claims gamma) r1)
    (scEval (rdxTarget claims gamma)
      (digestToGF (absorbed.getD t 0)) (digestToGF (absorbed.getD (t + 1) 0)) r1)
    (digestToGF (absorbed.getD (t + 3) 0)) (digestToGF R)

noncomputable def algBadR3 (log : QueryLog) (mask : Nat) (rt : Digest)
    (absorbed outs : List Digest) (R : Digest) : Finset Digest :=
  let t := (capsOfMask mask).length
  let c0 := extractCosetWord log 0 (by omega) rt
  let c2 := extractCosetWord log 2 (by omega) (absorbed.getD (t + 5) 0)
  let claims := (capsOfMask mask).zip ((absorbed.take t).map digestToGF)
  let gamma := digestToGF (outs.getD t 0)
  let r1 := digestToGF (outs.getD (t + 2) 0)
  let r2 := digestToGF (outs.getD (t + 5) 0)
  mkAlgBad 2 (by omega) c2
    ((decodeMsg0 c0).map fun m0 =>
      bfFoldMsg 1 (by omega) (bfFoldMsg 0 (by omega) m0 r1) r2)
    (bfFoldMsg 1 (by omega) (bfFoldMsg 0 (by omega) (rdxWeight claims gamma) r1) r2)
    (scEval (scEval (rdxTarget claims gamma)
        (digestToGF (absorbed.getD t 0)) (digestToGF (absorbed.getD (t + 1) 0)) r1)
      (digestToGF (absorbed.getD (t + 3) 0)) (digestToGF (absorbed.getD (t + 4) 0)) r2)
    (digestToGF (absorbed.getD (t + 6) 0)) (digestToGF R)

noncomputable def algBadR4 (log : QueryLog) (mask : Nat) (rt : Digest)
    (absorbed outs : List Digest) (R : Digest) : Finset Digest :=
  let t := (capsOfMask mask).length
  let c0 := extractCosetWord log 0 (by omega) rt
  let c3 := extractCosetWord log 3 (by omega) (absorbed.getD (t + 8) 0)
  let claims := (capsOfMask mask).zip ((absorbed.take t).map digestToGF)
  let gamma := digestToGF (outs.getD t 0)
  let r1 := digestToGF (outs.getD (t + 2) 0)
  let r2 := digestToGF (outs.getD (t + 5) 0)
  let r3 := digestToGF (outs.getD (t + 8) 0)
  mkAlgBad 3 (by omega) c3
    ((decodeMsg0 c0).map fun m0 =>
      bfFoldMsg 2 (by omega) (bfFoldMsg 1 (by omega) (bfFoldMsg 0 (by omega) m0 r1) r2) r3)
    (bfFoldMsg 2 (by omega) (bfFoldMsg 1 (by omega) (bfFoldMsg 0 (by omega) (rdxWeight claims gamma) r1) r2) r3)
    (scEval (scEval (scEval (rdxTarget claims gamma)
          (digestToGF (absorbed.getD t 0)) (digestToGF (absorbed.getD (t + 1) 0)) r1)
        (digestToGF (absorbed.getD (t + 3) 0)) (digestToGF (absorbed.getD (t + 4) 0)) r2)
      (digestToGF (absorbed.getD (t + 6) 0)) (digestToGF (absorbed.getD (t + 7) 0)) r3)
    (digestToGF (absorbed.getD (t + 9) 0)) (digestToGF R)

/-- Per-query algebraic bad set (in `Digest`) for fresh query `x = R ++ L` given prior `log`.
Depends ONLY on `(log, x)` before the fresh output `y` is sampled. -/
noncomputable def algBadSet (log : QueryLog) (x : CompressionSpec.Domain) : Finset Digest :=
  match unwindLeft log 29 (inputLo x) with
  | none => ∅
  | some (mask, rt, absorbed, outs) =>
    let t := (capsOfMask mask).length
    if absorbed.length + 1 = t then algBadGamma log mask rt absorbed (inputHi x)
    else if absorbed.length = t + 1 then algBadR1 log mask rt absorbed outs (inputHi x)
    else if absorbed.length = t + 4 then algBadR2 log mask rt absorbed outs (inputHi x)
    else if absorbed.length = t + 7 then algBadR3 log mask rt absorbed outs (inputHi x)
    else if absorbed.length = t + 10 then algBadR4 log mask rt absorbed outs (inputHi x)
    else ∅

lemma card_algBadSet_le (log : QueryLog) (x : CompressionSpec.Domain) :
    (algBadSet log x).card ≤ 15 := by
  unfold algBadSet
  cases hu : unwindLeft log 29 (inputLo x) with
  | none => simp
  | some res =>
    rcases res with ⟨mask, rt, absorbed, outs⟩
    dsimp only
    split_ifs with h0 h1 h2 h3 h4
    · unfold algBadGamma; extract_lets claims
      refine card_optRdxBad_le _ claims ?_
      rw [List.length_zip]
      exact (Nat.min_le_left _ _).trans (capsOfMask_length_le mask)
    · unfold algBadR1; extract_lets
      exact (card_mkAlgBad_le 0 (by omega) _ _ _ _ _ _).trans (by decide)
    · unfold algBadR2; extract_lets
      exact (card_mkAlgBad_le 1 (by omega) _ _ _ _ _ _).trans (by decide)
    · unfold algBadR3; extract_lets
      exact (card_mkAlgBad_le 2 (by omega) _ _ _ _ _ _).trans (by decide)
    · unfold algBadR4; extract_lets
      exact (card_mkAlgBad_le 3 (by omega) _ _ _ _ _ _).trans (by decide)
    · simp

private lemma algBadSet_eq_gamma {log : QueryLog} {L : Digest} (R : Digest)
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length + 1 = (capsOfMask mask).length) :
    algBadSet log (R ++ L) = algBadGamma log mask rt absorbed R := by
  unfold algBadSet
  rw [inputLo_append, inputHi_append, hu]
  dsimp only
  rw [ite_eq_left hlen]

private lemma algBadSet_eq_r1 {log : QueryLog} {L : Digest} (R : Digest)
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 1) :
    algBadSet log (R ++ L) = algBadR1 log mask rt absorbed outs R := by
  unfold algBadSet
  rw [inputLo_append, inputHi_append, hu]
  dsimp only
  have h0 : ¬ (absorbed.length + 1 = (capsOfMask mask).length) := by omega
  rw [ite_eq_right h0, ite_eq_left hlen]

private lemma algBadSet_eq_r2 {log : QueryLog} {L : Digest} (R : Digest)
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 4) :
    algBadSet log (R ++ L) = algBadR2 log mask rt absorbed outs R := by
  unfold algBadSet
  rw [inputLo_append, inputHi_append, hu]
  dsimp only
  have h0 : ¬ (absorbed.length + 1 = (capsOfMask mask).length) := by omega
  have h1 : ¬ (absorbed.length = (capsOfMask mask).length + 1) := by omega
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left hlen]

private lemma algBadSet_eq_r3 {log : QueryLog} {L : Digest} (R : Digest)
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 7) :
    algBadSet log (R ++ L) = algBadR3 log mask rt absorbed outs R := by
  unfold algBadSet
  rw [inputLo_append, inputHi_append, hu]
  dsimp only
  have h0 : ¬ (absorbed.length + 1 = (capsOfMask mask).length) := by omega
  have h1 : ¬ (absorbed.length = (capsOfMask mask).length + 1) := by omega
  have h2 : ¬ (absorbed.length = (capsOfMask mask).length + 4) := by omega
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left hlen]

private lemma algBadSet_eq_r4 {log : QueryLog} {L : Digest} (R : Digest)
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 10) :
    algBadSet log (R ++ L) = algBadR4 log mask rt absorbed outs R := by
  unfold algBadSet
  rw [inputLo_append, inputHi_append, hu]
  dsimp only
  have h0 : ¬ (absorbed.length + 1 = (capsOfMask mask).length) := by omega
  have h1 : ¬ (absorbed.length = (capsOfMask mask).length + 1) := by omega
  have h2 : ¬ (absorbed.length = (capsOfMask mask).length + 4) := by omega
  have h3 : ¬ (absorbed.length = (capsOfMask mask).length + 7) := by omega
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hlen]

private lemma mem_algBadSet_gamma {log : QueryLog} {L R y : Digest}
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length + 1 = (capsOfMask mask).length)
    {m0 : Fin 16 → GF256} (hdec : decodeMsg0 (extractCosetWord log 0 (by omega) rt) = some m0)
    (hbad : ∃ p ∈ (capsOfMask mask).zip ((absorbed ++ [R]).map digestToGF), m0 p.1 ≠ p.2)
    (hy : digestToGF y ∈ rdxBadSet m0 ((capsOfMask mask).zip ((absorbed ++ [R]).map digestToGF))) :
    y ∈ algBadSet log (R ++ L) := by
  rw [algBadSet_eq_gamma R hu hlen]
  unfold algBadGamma; extract_lets claims
  rw [hdec]
  unfold optRdxBad; dsimp only
  rw [ite_eq_left hbad]
  exact Finset.mem_image.mpr ⟨digestToGF y, hy, gfToDigest_digestToGF y⟩

private lemma mem_algBadSet_r1_bf {log : QueryLog} {L R y : Digest}
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 1)
    (hy : digestToGF y ∈ bfBadChallenge 0 (by omega) (extractCosetWord log 0 (by omega) rt)) :
    y ∈ algBadSet log (R ++ L) := by
  rw [algBadSet_eq_r1 R hu hlen]
  unfold algBadR1; extract_lets
  apply mem_mkAlgBad_bf
  exact hy

private lemma mem_algBadSet_r1_sc {log : QueryLog} {L R y : Digest}
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 1)
    {m0 : Fin 16 → GF256} (hdec : decodeMsg0 (extractCosetWord log 0 (by omega) rt) = some m0)
    {W0 : Fin 16 → GF256} {cl0 c00 : GF256}
    (hW : rdxWeight ((capsOfMask mask).zip ((absorbed.take (capsOfMask mask).length).map digestToGF))
          (digestToGF (outs.getD (capsOfMask mask).length 0)) = W0)
    (hCl : rdxTarget ((capsOfMask mask).zip ((absorbed.take (capsOfMask mask).length).map digestToGF))
          (digestToGF (outs.getD (capsOfMask mask).length 0)) = cl0)
    (hc0 : digestToGF (absorbed.getD (capsOfMask mask).length 0) = c00)
    (hne : innerProd m0 W0 ≠ cl0)
    (hy : digestToGF y ∈ scBadChallenge 0 (by omega) m0 W0 cl0 c00 (digestToGF R)) :
    y ∈ algBadSet log (R ++ L) := by
  rw [algBadSet_eq_r1 R hu hlen]
  unfold algBadR1; extract_lets t c0 claims gamma
  rw [hdec]
  have hW' : rdxWeight claims gamma = W0 := hW
  have hCl' : rdxTarget claims gamma = cl0 := hCl
  have hc0' : digestToGF (absorbed.getD t 0) = c00 := hc0
  rw [hW', hCl', hc0']
  apply mem_mkAlgBad_sc
  · exact hne
  · exact hy

private lemma mem_algBadSet_r2_bf {log : QueryLog} {L R y : Digest}
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 4)
    (hy : digestToGF y ∈ bfBadChallenge 1 (by omega)
        (extractCosetWord log 1 (by omega) (absorbed.getD ((capsOfMask mask).length + 2) 0))) :
    y ∈ algBadSet log (R ++ L) := by
  rw [algBadSet_eq_r2 R hu hlen]
  unfold algBadR2; extract_lets
  apply mem_mkAlgBad_bf
  exact hy

private lemma mem_algBadSet_r2_sc {log : QueryLog} {L R y : Digest}
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 4)
    {m0 : Fin 16 → GF256} (hdec : decodeMsg0 (extractCosetWord log 0 (by omega) rt) = some m0)
    (hne : let claims := (capsOfMask mask).zip ((absorbed.take (capsOfMask mask).length).map digestToGF)
      let W0 := rdxWeight claims (digestToGF (outs.getD (capsOfMask mask).length 0))
      let cl0 := rdxTarget claims (digestToGF (outs.getD (capsOfMask mask).length 0))
      let r1 := digestToGF (outs.getD ((capsOfMask mask).length + 2) 0)
      innerProd (bfFoldMsg 0 (by omega) m0 r1) (bfFoldMsg 0 (by omega) W0 r1) ≠
        scEval cl0 (digestToGF (absorbed.getD (capsOfMask mask).length 0))
          (digestToGF (absorbed.getD ((capsOfMask mask).length + 1) 0)) r1)
    (hy : let claims := (capsOfMask mask).zip ((absorbed.take (capsOfMask mask).length).map digestToGF)
      let W0 := rdxWeight claims (digestToGF (outs.getD (capsOfMask mask).length 0))
      let cl0 := rdxTarget claims (digestToGF (outs.getD (capsOfMask mask).length 0))
      let r1 := digestToGF (outs.getD ((capsOfMask mask).length + 2) 0)
      digestToGF y ∈ scBadChallenge 1 (by omega)
        (bfFoldMsg 0 (by omega) m0 r1) (bfFoldMsg 0 (by omega) W0 r1)
        (scEval cl0 (digestToGF (absorbed.getD (capsOfMask mask).length 0))
          (digestToGF (absorbed.getD ((capsOfMask mask).length + 1) 0)) r1)
        (digestToGF (absorbed.getD ((capsOfMask mask).length + 3) 0)) (digestToGF R)) :
    y ∈ algBadSet log (R ++ L) := by
  rw [algBadSet_eq_r2 R hu hlen]
  unfold algBadR2; extract_lets t c0 c1 claims gamma r1
  rw [hdec]
  apply mem_mkAlgBad_sc
  · exact hne
  · exact hy

private lemma mem_algBadSet_r3_bf {log : QueryLog} {L R y : Digest}
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 7)
    (hy : digestToGF y ∈ bfBadChallenge 2 (by omega)
        (extractCosetWord log 2 (by omega) (absorbed.getD ((capsOfMask mask).length + 5) 0))) :
    y ∈ algBadSet log (R ++ L) := by
  rw [algBadSet_eq_r3 R hu hlen]
  unfold algBadR3; extract_lets
  apply mem_mkAlgBad_bf
  exact hy

private lemma mem_algBadSet_r3_sc {log : QueryLog} {L R y : Digest}
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 7)
    {m0 : Fin 16 → GF256} (hdec : decodeMsg0 (extractCosetWord log 0 (by omega) rt) = some m0)
    (hne : let claims := (capsOfMask mask).zip ((absorbed.take (capsOfMask mask).length).map digestToGF)
      let W0 := rdxWeight claims (digestToGF (outs.getD (capsOfMask mask).length 0))
      let cl0 := rdxTarget claims (digestToGF (outs.getD (capsOfMask mask).length 0))
      let r1 := digestToGF (outs.getD ((capsOfMask mask).length + 2) 0)
      let W1 := bfFoldMsg 0 (by omega) W0 r1
      let cl1 := scEval cl0 (digestToGF (absorbed.getD (capsOfMask mask).length 0))
          (digestToGF (absorbed.getD ((capsOfMask mask).length + 1) 0)) r1
      let r2 := digestToGF (outs.getD ((capsOfMask mask).length + 5) 0)
      innerProd (bfFoldMsg 1 (by omega) (bfFoldMsg 0 (by omega) m0 r1) r2) (bfFoldMsg 1 (by omega) W1 r2) ≠
        scEval cl1 (digestToGF (absorbed.getD ((capsOfMask mask).length + 3) 0))
          (digestToGF (absorbed.getD ((capsOfMask mask).length + 4) 0)) r2)
    (hy : let claims := (capsOfMask mask).zip ((absorbed.take (capsOfMask mask).length).map digestToGF)
      let W0 := rdxWeight claims (digestToGF (outs.getD (capsOfMask mask).length 0))
      let cl0 := rdxTarget claims (digestToGF (outs.getD (capsOfMask mask).length 0))
      let r1 := digestToGF (outs.getD ((capsOfMask mask).length + 2) 0)
      let W1 := bfFoldMsg 0 (by omega) W0 r1
      let cl1 := scEval cl0 (digestToGF (absorbed.getD (capsOfMask mask).length 0))
          (digestToGF (absorbed.getD ((capsOfMask mask).length + 1) 0)) r1
      let r2 := digestToGF (outs.getD ((capsOfMask mask).length + 5) 0)
      digestToGF y ∈ scBadChallenge 2 (by omega)
        (bfFoldMsg 1 (by omega) (bfFoldMsg 0 (by omega) m0 r1) r2) (bfFoldMsg 1 (by omega) W1 r2)
        (scEval cl1 (digestToGF (absorbed.getD ((capsOfMask mask).length + 3) 0))
          (digestToGF (absorbed.getD ((capsOfMask mask).length + 4) 0)) r2)
        (digestToGF (absorbed.getD ((capsOfMask mask).length + 6) 0)) (digestToGF R)) :
    y ∈ algBadSet log (R ++ L) := by
  rw [algBadSet_eq_r3 R hu hlen]
  unfold algBadR3; extract_lets t c0 c2 claims gamma r1 r2
  rw [hdec]
  apply mem_mkAlgBad_sc
  · exact hne
  · exact hy

private lemma mem_algBadSet_r4_bf {log : QueryLog} {L R y : Digest}
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 10)
    (hy : digestToGF y ∈ bfBadChallenge 3 (by omega)
        (extractCosetWord log 3 (by omega) (absorbed.getD ((capsOfMask mask).length + 8) 0))) :
    y ∈ algBadSet log (R ++ L) := by
  rw [algBadSet_eq_r4 R hu hlen]
  unfold algBadR4; extract_lets
  apply mem_mkAlgBad_bf
  exact hy

private lemma mem_algBadSet_r4_sc {log : QueryLog} {L R y : Digest}
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 10)
    {m0 : Fin 16 → GF256} (hdec : decodeMsg0 (extractCosetWord log 0 (by omega) rt) = some m0)
    (hne : let claims := (capsOfMask mask).zip ((absorbed.take (capsOfMask mask).length).map digestToGF)
      let W0 := rdxWeight claims (digestToGF (outs.getD (capsOfMask mask).length 0))
      let cl0 := rdxTarget claims (digestToGF (outs.getD (capsOfMask mask).length 0))
      let r1 := digestToGF (outs.getD ((capsOfMask mask).length + 2) 0)
      let W1 := bfFoldMsg 0 (by omega) W0 r1
      let cl1 := scEval cl0 (digestToGF (absorbed.getD (capsOfMask mask).length 0))
          (digestToGF (absorbed.getD ((capsOfMask mask).length + 1) 0)) r1
      let r2 := digestToGF (outs.getD ((capsOfMask mask).length + 5) 0)
      let W2 := bfFoldMsg 1 (by omega) W1 r2
      let cl2 := scEval cl1 (digestToGF (absorbed.getD ((capsOfMask mask).length + 3) 0))
          (digestToGF (absorbed.getD ((capsOfMask mask).length + 4) 0)) r2
      let r3 := digestToGF (outs.getD ((capsOfMask mask).length + 8) 0)
      innerProd (bfFoldMsg 2 (by omega) (bfFoldMsg 1 (by omega) (bfFoldMsg 0 (by omega) m0 r1) r2) r3)
        (bfFoldMsg 2 (by omega) W2 r3) ≠
        scEval cl2 (digestToGF (absorbed.getD ((capsOfMask mask).length + 6) 0))
          (digestToGF (absorbed.getD ((capsOfMask mask).length + 7) 0)) r3)
    (hy : let claims := (capsOfMask mask).zip ((absorbed.take (capsOfMask mask).length).map digestToGF)
      let W0 := rdxWeight claims (digestToGF (outs.getD (capsOfMask mask).length 0))
      let cl0 := rdxTarget claims (digestToGF (outs.getD (capsOfMask mask).length 0))
      let r1 := digestToGF (outs.getD ((capsOfMask mask).length + 2) 0)
      let W1 := bfFoldMsg 0 (by omega) W0 r1
      let cl1 := scEval cl0 (digestToGF (absorbed.getD (capsOfMask mask).length 0))
          (digestToGF (absorbed.getD ((capsOfMask mask).length + 1) 0)) r1
      let r2 := digestToGF (outs.getD ((capsOfMask mask).length + 5) 0)
      let W2 := bfFoldMsg 1 (by omega) W1 r2
      let cl2 := scEval cl1 (digestToGF (absorbed.getD ((capsOfMask mask).length + 3) 0))
          (digestToGF (absorbed.getD ((capsOfMask mask).length + 4) 0)) r2
      let r3 := digestToGF (outs.getD ((capsOfMask mask).length + 8) 0)
      digestToGF y ∈ scBadChallenge 3 (by omega)
        (bfFoldMsg 2 (by omega) (bfFoldMsg 1 (by omega) (bfFoldMsg 0 (by omega) m0 r1) r2) r3)
        (bfFoldMsg 2 (by omega) W2 r3)
        (scEval cl2 (digestToGF (absorbed.getD ((capsOfMask mask).length + 6) 0))
          (digestToGF (absorbed.getD ((capsOfMask mask).length + 7) 0)) r3)
        (digestToGF (absorbed.getD ((capsOfMask mask).length + 9) 0)) (digestToGF R)) :
    y ∈ algBadSet log (R ++ L) := by
  rw [algBadSet_eq_r4 R hu hlen]
  unfold algBadR4; extract_lets t c0 c3 claims gamma r1 r2 r3
  rw [hdec]
  apply mem_mkAlgBad_sc
  · exact hne
  · exact hy

/-- Finset of all outputs recorded in `log`. -/
def outputsFinset (log : QueryLog) : Finset Digest :=
  (log.map Prod.snd).toFinset

/-- Finset of all domain-separation tags (`fsInitTag 0..65535` and `querySeedTag 0..6`). -/
def domainTagsFinset : Finset Digest :=
  ((Finset.range 65536).image fsInitTag) ∪ ((Finset.range vcrNumSeeds).image querySeedTag)

/-- Complete per-step bad set for fresh query `x` given prior `log`. -/
noncomputable def stepBadSet (log : QueryLog) (x : CompressionSpec.Domain) : Finset Digest :=
  outputsFinset log ∪
  (log.map fun p => inputLo p.1).toFinset ∪
  (log.map fun p => inputHi p.1).toFinset ∪
  {inputLo x, inputHi x} ∪
  domainTagsFinset ∪
  algBadSet log x

lemma card_stepBadSet_le (log : QueryLog) (x : CompressionSpec.Domain) :
    (stepBadSet log x).card ≤ 3 * log.length + 65560 := by
  have h1 : (outputsFinset log).card ≤ log.length :=
    (List.toFinset_card_le _).trans (by simp)
  have h2 : (log.map fun p => inputLo p.1).toFinset.card ≤ log.length :=
    (List.toFinset_card_le _).trans (by simp)
  have h3 : (log.map fun p => inputHi p.1).toFinset.card ≤ log.length :=
    (List.toFinset_card_le _).trans (by simp)
  have h4 : ({inputLo x, inputHi x} : Finset Digest).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have h5 : domainTagsFinset.card ≤ 65536 + vcrNumSeeds := by
    unfold domainTagsFinset
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp)
  have h6 : (algBadSet log x).card ≤ 15 := card_algBadSet_le log x
  have hu := Finset.card_union_le (outputsFinset log ∪ (log.map fun p => inputLo p.1).toFinset ∪
    (log.map fun p => inputHi p.1).toFinset ∪ {inputLo x, inputHi x} ∪ domainTagsFinset) (algBadSet log x)
  have hu1 := Finset.card_union_le (outputsFinset log ∪ (log.map fun p => inputLo p.1).toFinset ∪
    (log.map fun p => inputHi p.1).toFinset ∪ {inputLo x, inputHi x}) domainTagsFinset
  have hu2 := Finset.card_union_le (outputsFinset log ∪ (log.map fun p => inputLo p.1).toFinset ∪
    (log.map fun p => inputHi p.1).toFinset) {inputLo x, inputHi x}
  have hu3 := Finset.card_union_le (outputsFinset log ∪ (log.map fun p => inputLo p.1).toFinset)
    (log.map fun p => inputHi p.1).toFinset
  have hu4 := Finset.card_union_le (outputsFinset log) (log.map fun p => inputLo p.1).toFinset
  unfold vcrNumSeeds at h5
  unfold stepBadSet
  omega

/-- Inductive good-log predicate: every fresh query in `log` avoided `stepBadSet`. -/
def LogGood : QueryLog → Prop
  | [] => True
  | (x, y) :: log =>
    LogGood log ∧ logCache log x = none ∧ y ∉ stepBadSet log x

lemma not_mem_stepBadSet_parts {log : QueryLog} {x : CompressionSpec.Domain} {y : Digest}
    (hy : y ∉ stepBadSet log x) :
    StepNoCollision log y ∧ StepNoBackwardHit log x y ∧ y ∉ algBadSet log x := by
  unfold stepBadSet outputsFinset domainTagsFinset at hy
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
    List.mem_map, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and] at hy
  rcases hy with ⟨⟨⟨⟨⟨hnocoll, hnolo⟩, hnohi⟩, ⟨hneLo, hneHi⟩⟩, ⟨hnoFS, hnoQS⟩⟩, hnoAlg⟩
  refine ⟨?_, ⟨?_, hneLo, hneHi, ?_⟩, hnoAlg⟩
  · intro p hp heq
    exact hnocoll p hp heq.symm
  · rintro ⟨p, hp, hlo | hhi⟩
    · exact hnolo p hp hlo.symm
    · exact hnohi p hp hhi.symm
  · rintro (⟨m, hm, heq⟩ | ⟨m, hm, heq⟩)
    · exact hnoFS m hm heq.symm
    · exact hnoQS m hm heq.symm

lemma logGood_structGood {log : QueryLog} (hg : LogGood log) : LogStructGood log := by
  induction log with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨x, y⟩
    rcases hg with ⟨htl, hfresh, hnotbad⟩
    have ⟨hnc, hnb, _⟩ := not_mem_stepBadSet_parts hnotbad
    exact ⟨ih htl, hfresh, hnc, hnb⟩

lemma prEvent_mem_finset_le (S : Finset Digest) :
    prEvent ((fun y : Digest => y ∈ S) <$> ($ᵗ Digest)) ≤ (S.card : ENNReal) / 2 ^ 256 := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hcard : Fintype.card Digest = 2 ^ 256 := by
    change Fintype.card (BitVec 256) = 2 ^ 256; simp
  rw [hcard]
  have hfilt : (Finset.univ.filter fun y : Digest => y ∈ S) = S := by
    ext y; simp
  rw [hfilt]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact le_rfl

/-- Adaptive bound on `¬ LogGood` over any `OracleComp World α` with at most `budget` public queries. -/
theorem prEvent_not_logGood_from_log (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (bounded : PublicQueryBound computation budget) (log : QueryLog)
    (hgood : LogGood log) :
    prEvent ((fun r => ¬ LogGood r.2) <$> logRun permutation computation log) ≤
      ∑ step ∈ Finset.range budget, ((3 * (log.length + step) + 65560 : Nat) : ENNReal) / 2 ^ 256 := by
  classical
  induction computation using OracleComp.inductionOn generalizing budget log with
  | pure value =>
    rw [logRun_pure]
    simp only [prEvent_pure, hgood, not_true_eq_false, ite_false]
    exact zero_le
  | query_bind query next ih =>
    change Oracle.callCost query ≤ budget ∧
      (∀ answer, PublicQueryBound (next answer) (budget - Oracle.callCost query)) at bounded
    rcases query with coins | publicQuery
    · rw [logRun_private]
      apply prEvent_bind_le_of_forall_le_of_support
      intro answer _
      exact ih answer budget (by simpa only [Oracle.callCost, Nat.sub_zero] using bounded.2 answer)
        log hgood
    · have positive : 1 ≤ budget := bounded.1
      have tails : ∀ answer, PublicQueryBound (next answer) (budget - 1) := bounded.2
      have smaller :
          (∑ step ∈ Finset.range (budget - 1),
            ((3 * (log.length + step) + 65560 : Nat) : ENNReal) / 2 ^ 256) ≤
          ∑ step ∈ Finset.range budget,
            ((3 * (log.length + step) + 65560 : Nat) : ENNReal) / 2 ^ 256 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le budget 1))
      rcases publicQuery with input | permQuery
      · rw [logRun_compress]
        cases hcached : logCache log input with
        | some answer =>
          exact (ih answer (budget - 1) (tails answer) log hgood).trans smaller
        | none =>
          have hfresh :
              prEvent ((fun y : Digest => y ∈ stepBadSet log input) <$> ($ᵗ Digest)) ≤
                ((3 * log.length + 65560 : Nat) : ENNReal) / 2 ^ 256 :=
            (prEvent_mem_finset_le _).trans
              (ENNReal.div_le_div_right (Nat.cast_le.mpr (card_stepBadSet_le log input)) _)
          have hcont : ∀ y ∈ support ($ᵗ Digest), ¬ (y ∈ stepBadSet log input) →
              prEvent ((fun r => ¬ LogGood r.2) <$> logRun permutation (next y) ((input, y) :: log)) ≤
                ∑ step ∈ Finset.range (budget - 1),
                  ((3 * (log.length + 1 + step) + 65560 : Nat) : ENNReal) / 2 ^ 256 := by
            intro y _ hsafe
            have hgood' : LogGood ((input, y) :: log) := ⟨hgood, hcached, hsafe⟩
            simpa only [List.length_cons] using ih y (budget - 1) (tails y) ((input, y) :: log) hgood'
          have hcomb := (prEvent_bind_le_prEvent_add_of_support
            ($ᵗ Digest)
            (fun y => logRun permutation (next y) ((input, y) :: log))
            (fun y => y ∈ stepBadSet log input)
            (fun r => ¬ LogGood r.2) hcont).trans (add_le_add hfresh le_rfl)
          apply hcomb.trans_eq
          conv_rhs => rw [show budget = (budget - 1) + 1 from by omega]
          rw [Finset.sum_range_succ']
          simp only [Nat.add_zero]
          rw [add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro step _
          rw [show log.length + 1 + step = log.length + (step + 1) from by omega]
      · rcases permQuery with input | input
        · rw [logRun_permute]; exact (ih _ (budget - 1) (tails _) log hgood).trans smaller
        · rw [logRun_inverse]; exact (ih _ (budget - 1) (tails _) log hgood).trans smaller

theorem prEvent_not_logGood_le (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (bounded : PublicQueryBound computation budget) :
    prEvent ((fun r => ¬ LogGood r.2) <$> logRun permutation computation []) ≤
      ∑ step ∈ Finset.range budget, ((3 * step + 65560 : Nat) : ENNReal) / 2 ^ 256 := by
  simpa only [List.length_nil, Nat.zero_add] using
    prEvent_not_logGood_from_log permutation computation budget bounded [] trivial

/-! ## 2. Uniform 50-Slice Seed Probability Bound -/

/-- Explicit bijection `BitVec 256 ≃ (Fin 50 → Fin 32) × BitVec 6` (`50 * 5 + 6 = 256`). -/
def decomposeSeed (seed : Digest) : (Fin vcrSlicesPerSeed → Fin 32) × BitVec 6 :=
  (fun s => extractSeedSlice seed s, seed.extractLsb' 250 6)

def recomposeNat (slices : Fin vcrSlicesPerSeed → Fin 32) (top6 : BitVec 6) : Nat :=
  (List.finRange vcrSlicesPerSeed).foldl
    (fun acc s => acc ||| ((slices s).val <<< (5 * s.val))) (top6.toNat <<< 250)

def recomposeSeed (p : (Fin vcrSlicesPerSeed → Fin 32) × BitVec 6) : Digest :=
  BitVec.ofNat 256 (recomposeNat p.1 p.2)

private lemma testBit_recomposeNat (slices : Fin vcrSlicesPerSeed → Fin 32) (top6 : BitVec 6)
    (i : Nat) (hi : i < 256) :
    (recomposeNat slices top6).testBit i =
      if h : i < 250 then
        (slices ⟨i / 5, by unfold vcrSlicesPerSeed; omega⟩).val.testBit (i % 5)
      else
        top6.getLsbD (i - 250) := by
  unfold recomposeNat
  have hfold : ∀ (l : List (Fin vcrSlicesPerSeed)) (acc : Nat),
      (l.foldl (fun a s => a ||| ((slices s).val <<< (5 * s.val))) acc).testBit i =
      (acc.testBit i || l.any fun s =>
        decide (5 * s.val ≤ i ∧ i < 5 * s.val + 5) && (slices s).val.testBit (i - 5 * s.val)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons s tl ih =>
      intro acc
      simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hterm : (decide (5 * s.val ≤ i) && (slices s).val.testBit (i - 5 * s.val)) =
          (decide (5 * s.val ≤ i ∧ i < 5 * s.val + 5) && (slices s).val.testBit (i - 5 * s.val)) := by
        by_cases h1 : 5 * s.val ≤ i
        · by_cases h2 : i < 5 * s.val + 5
          · simp [h1, h2]
          · have hge : 32 ≤ 2 ^ (i - 5 * s.val) :=
              (show 32 = 2 ^ 5 by decide) ▸ Nat.pow_le_pow_right (by omega) (by omega)
            have hlt : (slices s).val < 2 ^ (i - 5 * s.val) := lt_of_lt_of_le (slices s).isLt hge
            simp [h1, h2, Nat.testBit_lt_two_pow hlt]
        · simp [h1]
      rw [hterm, Bool.or_assoc]
  rw [hfold, Nat.testBit_shiftLeft]
  by_cases h250 : i < 250
  · have hnotge : ¬ (250 ≤ i) := by omega
    simp only [h250, hnotge, decide_false, Bool.false_and, Bool.false_or, ↓reduceDIte]
    rw [Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨s, _, hs⟩
      rw [Bool.and_eq_true, decide_eq_true_eq] at hs
      have hseq : s = ⟨i / 5, by unfold vcrSlicesPerSeed; omega⟩ := by
        apply Fin.ext; dsimp only; omega
      have hsub : i - 5 * s.val = i % 5 := by omega
      rw [← hseq, ← hsub]; exact hs.2
    · intro hbit
      refine ⟨⟨i / 5, by unfold vcrSlicesPerSeed; omega⟩, List.mem_finRange _, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by dsimp only; omega, by simpa [show i - 5 * (i / 5) = i % 5 by omega] using hbit⟩
  · have hge : 250 ≤ i := by omega
    have hanyFalse : ((List.finRange vcrSlicesPerSeed).any fun s =>
        decide (5 * s.val ≤ i ∧ i < 5 * s.val + 5) && (slices s).val.testBit (i - 5 * s.val)) = false := by
      rw [List.any_eq_false]
      intro s _
      have hs := s.isLt; unfold vcrSlicesPerSeed at hs
      have hnot : ¬ (5 * s.val ≤ i ∧ i < 5 * s.val + 5) := by omega
      simp [hnot]
    simp only [h250, hge, decide_true, Bool.true_and, hanyFalse, Bool.or_false, ↓reduceDIte]
    rfl

def seedEquiv : Digest ≃ (Fin vcrSlicesPerSeed → Fin 32) × BitVec 6 where
  toFun := decomposeSeed
  invFun := recomposeSeed
  left_inv seed := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold recomposeSeed decomposeSeed
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, testBit_recomposeNat _ _ i hi]
    by_cases h250 : i < 250
    · simp only [h250, ↓reduceDIte]
      unfold extractSeedSlice
      have hmod : i % 5 < 5 := Nat.mod_lt i (by omega)
      have hdiv : 5 * (i / 5) + i % 5 = i := by omega
      have htb : ((seed.extractLsb' (5 * (i / 5)) 5).toNat).testBit (i % 5) =
          (seed.extractLsb' (5 * (i / 5)) 5).getLsbD (i % 5) := rfl
      rw [htb, BitVec.getLsbD_extractLsb']
      simp [hmod, hdiv]
    · simp only [h250, ↓reduceDIte]
      rw [BitVec.getLsbD_extractLsb']
      have hsub : i - 250 < 6 := by omega
      have hadd : 250 + (i - 250) = i := by omega
      simp [hsub, hadd]
  right_inv p := by
    rcases p with ⟨slices, top6⟩
    ext1
    · funext s
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro b
      unfold decomposeSeed extractSeedSlice recomposeSeed
      dsimp only
      by_cases hb : b < 5
      · have hlt : 5 * s.val + b < 250 := by
          have hs := s.isLt; unfold vcrSlicesPerSeed at hs; omega
        have hlt256 : 5 * s.val + b < 256 := by omega
        have htb : (((BitVec.ofNat 256 (recomposeNat slices top6)).extractLsb' (5 * s.val) 5).toNat).testBit b =
            ((BitVec.ofNat 256 (recomposeNat slices top6)).extractLsb' (5 * s.val) 5).getLsbD b := rfl
        rw [htb, BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and,
          BitVec.getLsbD_ofNat, decide_eq_true hlt256, Bool.true_and,
          testBit_recomposeNat _ _ _ hlt256, dif_pos hlt]
        have hdiv : (5 * s.val + b) / 5 = s.val := by omega
        have hmod : (5 * s.val + b) % 5 = b := by omega
        simp [hdiv, hmod]
      · have hge : 32 ≤ 2 ^ b :=
          (show 32 = 2 ^ 5 by decide) ▸ Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : ((BitVec.ofNat 256 (recomposeNat slices top6)).extractLsb' (5 * s.val) 5).toNat < 2 ^ b :=
          lt_of_lt_of_le (BitVec.isLt _) hge
        have h2 : (slices s).val < 2 ^ b := lt_of_lt_of_le (slices s).isLt hge
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      unfold decomposeSeed recomposeSeed
      dsimp only
      have hlt256 : 250 + i < 256 := by omega
      rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and,
        BitVec.getLsbD_ofNat, decide_eq_true hlt256, Bool.true_and,
        testBit_recomposeNat _ _ _ hlt256, dite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Exact probability bound that all 50 slices of a uniform 256-bit seed fall inside `S` (`|S| ≤ 24`). -/
lemma prEvent_allSlicesIn_le (S : Finset (Fin 32)) (hS : S.card ≤ 24) :
    prEvent ((fun seed : Digest => ∀ s : Fin vcrSlicesPerSeed, extractSeedSlice seed s ∈ S) <$>
      ($ᵗ Digest)) ≤ ((3 : ENNReal) / 4) ^ vcrSlicesPerSeed := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hcardD : Fintype.card Digest = 2 ^ 256 := by
    change Fintype.card (BitVec 256) = 2 ^ 256; simp
  rw [hcardD]
  let target : Finset ((Fin vcrSlicesPerSeed → Fin 32) × BitVec 6) :=
    (Fintype.piFinset (fun _ : Fin vcrSlicesPerSeed => S)) ×ˢ (Finset.univ : Finset (BitVec 6))
  have hcardEq : (Finset.univ.filter fun seed : Digest =>
      ∀ s : Fin vcrSlicesPerSeed, extractSeedSlice seed s ∈ S).card = target.card := by
    refine Finset.card_bij (fun seed _ => seedEquiv seed) ?_ ?_ ?_
    · intro seed hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      simp only [target, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, and_true]
      exact hmem
    · intro a _ b _ hab; exact seedEquiv.injective hab
    · intro p hp
      refine ⟨seedEquiv.symm p, ?_, seedEquiv.apply_symm_apply p⟩
      simp only [target, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, and_true] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro s
      have heq : extractSeedSlice (seedEquiv.symm p) s = (seedEquiv (seedEquiv.symm p)).1 s := rfl
      rw [heq, seedEquiv.apply_symm_apply]
      exact hp s
  have htargetCard : target.card = S.card ^ vcrSlicesPerSeed * 2 ^ 6 := by
    simp only [target, Finset.card_product, Fintype.card_piFinset_const, Finset.card_univ]
    have h6 : Fintype.card (BitVec 6) = 2 ^ 6 := by simp
    rw [h6]
  rw [hcardEq, htargetCard]
  have hpow : (S.card ^ vcrSlicesPerSeed * 2 ^ 6 : Nat) ≤ 24 ^ vcrSlicesPerSeed * 2 ^ 6 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hS _)
  have hcast : ((S.card ^ vcrSlicesPerSeed * 2 ^ 6 : Nat) : ENNReal) ≤
      (24 : ENNReal) ^ vcrSlicesPerSeed * 2 ^ 6 := by exact_mod_cast hpow
  have hden : ((2 ^ 256 : Nat) : ENNReal) = (32 : ENNReal) ^ vcrSlicesPerSeed * 2 ^ 6 := by
    have hnat : (2 ^ 256 : Nat) = 32 ^ vcrSlicesPerSeed * 2 ^ 6 := by
      unfold vcrSlicesPerSeed; norm_num
    exact_mod_cast hnat
  rw [hden]
  calc
    ((S.card ^ vcrSlicesPerSeed * 2 ^ 6 : Nat) : ENNReal) / ((32 : ENNReal) ^ vcrSlicesPerSeed * 2 ^ 6)
      ≤ ((24 : ENNReal) ^ vcrSlicesPerSeed * 2 ^ 6) / ((32 : ENNReal) ^ vcrSlicesPerSeed * 2 ^ 6) :=
        ENNReal.div_le_div_right hcast _
    _ = (24 : ENNReal) ^ vcrSlicesPerSeed / (32 : ENNReal) ^ vcrSlicesPerSeed :=
        ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)
    _ = ((24 : ENNReal) / 32) ^ vcrSlicesPerSeed := (ennreal_div_pow _ _ _).symm
    _ = ((3 : ENNReal) / 4) ^ vcrSlicesPerSeed := by
        refine congrArg (· ^ vcrSlicesPerSeed) ?_
        have h24 : (24 : ENNReal) = 3 * 8 := by exact_mod_cast (show (24 : Nat) = 3 * 8 by decide)
        have h32 : (32 : ENNReal) = 4 * 8 := by exact_mod_cast (show (32 : Nat) = 4 * 8 by decide)
        rw [h24, h32]
        exact ENNReal.mul_div_mul_right _ _ (by simp) (by simp)

/-! ## 3. 7-Seed Multiplicative Supermartingale for BaseFold Queries -/

private lemma logCache_cons_self (log : QueryLog) (x : CompressionSpec.Domain) (y : Digest) :
    logCache ((x, y) :: log) x = some y := by
  rw [logCache_cons]; exact QueryCache.cacheQuery_self (logCache log) x y

private lemma logCache_cons_of_ne (log : QueryLog) (x x' : CompressionSpec.Domain) (y : Digest)
    (hne : x' ≠ x) : logCache ((x, y) :: log) x' = logCache log x' := by
  rw [logCache_cons]; exact QueryCache.cacheQuery_of_ne (logCache log) y hne

/-- Canonical `CompressionSpec.Domain` key for query-seed `m` derived from `tr`. -/
def seedQuery (m : Nat) (tr : Digest) : CompressionSpec.Domain :=
  querySeedTag m ++ tr

open Classical in
/-- Frozen BaseFold passing set `S ⊆ Fin 32` for a `trFinal` digest in `log`, if `trFinal`
unwinds to a complete 4-round Fiat–Shamir transcript (`absorbed.length = t + 12`). -/
noncomputable def trPassingSet (log : QueryLog) (trFinal : Digest) : Option (Finset (Fin 32)) :=
  match unwindLeft log 30 trFinal with
  | none => none
  | some (mask, rt, absorbed, outs) =>
    let t := (capsOfMask mask).length
    if absorbed.length = t + 12 then
      let rt1 := absorbed.getD (t + 2) 0
      let rt2 := absorbed.getD (t + 5) 0
      let rt3 := absorbed.getD (t + 8) 0
      let zeta' := absorbed.getD (t + 11) 0
      let r1 := outs.getD (t + 2) 0
      let r2 := outs.getD (t + 5) 0
      let r3 := outs.getD (t + 8) 0
      let r4 := outs.getD (t + 11) 0
      let c0 := extractCosetWord log 0 (by omega) rt
      let c1 := extractCosetWord log 1 (by omega) rt1
      let c2 := extractCosetWord log 2 (by omega) rt2
      let c3 := extractCosetWord log 3 (by omega) rt3
      some (Finset.univ.filter fun q : Fin 32 =>
        bfQueryPasses c0 c1 c2 c3 (digestToGF zeta')
          (digestToGF r1) (digestToGF r2) (digestToGF r3) (digestToGF r4) q)
    else none

/-- Freezing of `trPassingSet` for any existing output `tr ∈ outputsFinset log` on a good step. -/
lemma trPassingSet_cons_of_mem_outputs (log : QueryLog) (x : CompressionSpec.Domain) (y : Digest)
    (hgoodStep : y ∉ stepBadSet log x) {tr : Digest} (htr : tr ∈ outputsFinset log) :
    trPassingSet ((x, y) :: log) tr = trPassingSet log tr := by
  classical
  have ⟨hnc, hnb, _⟩ := not_mem_stepBadSet_parts hgoodStep
  have hne : y ≠ tr := by
    unfold outputsFinset at htr
    rw [List.mem_toFinset, List.mem_map] at htr
    rcases htr with ⟨p, hp, rfl⟩
    exact hnc p hp
  have hunw : unwindLeft ((x, y) :: log) 30 tr = unwindLeft log 30 tr := by
    conv_lhs => unfold unwindLeft
    conv_rhs => unfold unwindLeft
    rw [findPreimage_cons_of_ne log x y tr hne]
    cases hfp : findPreimage log tr with
    | none => rfl
    | some lr =>
      rcases lr with ⟨L, R⟩
      dsimp only
      cases maskOfTag L with
      | some m => rfl
      | none =>
        have ⟨hL, _⟩ := findPreimage_mem_keyHalves hfp
        rw [unwindLeft_cons_of_inKeyHalves log x y hnb 29 L hL]
  unfold trPassingSet
  rw [hunw]
  cases hu : unwindLeft log 30 tr with
  | none => rfl
  | some res =>
    rcases res with ⟨mask, rt, absorbed, outs⟩
    dsimp only
    split_ifs with hlen
    · have ⟨hrt, habs⟩ := unwindLeft_rt_inKeyHalves hu
      have hrt1 : InKeyHalves log (absorbed.getD ((capsOfMask mask).length + 2) 0) :=
        habs _ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem _)
      have hrt2 : InKeyHalves log (absorbed.getD ((capsOfMask mask).length + 5) 0) :=
        habs _ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem _)
      have hrt3 : InKeyHalves log (absorbed.getD ((capsOfMask mask).length + 8) 0) :=
        habs _ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem _)
      have hc0 := extractCosetWord_cons_of_inKeyHalves log x y hnb 0 (by omega) rt hrt
      have hc1 := extractCosetWord_cons_of_inKeyHalves log x y hnb 1 (by omega) _ hrt1
      have hc2 := extractCosetWord_cons_of_inKeyHalves log x y hnb 2 (by omega) _ hrt2
      have hc3 := extractCosetWord_cons_of_inKeyHalves log x y hnb 3 (by omega) _ hrt3
      simp only [hc0, hc1, hc2, hc3]
    · rfl

/-- Bad BaseFold query event: some `trFinal ∈ outputsFinset log` has `|S| ≤ 24` yet ALL 7 seeds
in `log` have all 50 of their slices inside `S`. -/
def HasBadQuery (log : QueryLog) : Prop :=
  ∃ tr ∈ outputsFinset log, ∃ S : Finset (Fin 32),
    trPassingSet log tr = some S ∧ S.card ≤ 24 ∧
    ∀ m : Fin vcrNumSeeds, ∃ seed : Digest,
      logCache log (seedQuery m.val tr) = some seed ∧
      ∀ s : Fin vcrSlicesPerSeed, extractSeedSlice seed s ∈ S

open Classical in
/-- Per-transcript multiplicative potential `ψ(log, tr)`. -/
noncomputable def seedTerm (log : QueryLog) (tr : Digest) : ENNReal :=
  match trPassingSet log tr with
  | none => 0
  | some S =>
    if S.card ≤ 24 then
      let queried : Finset (Fin vcrNumSeeds) :=
        Finset.univ.filter fun m => (logCache log (seedQuery m.val tr)).isSome
      if ∀ m ∈ queried, ∀ seed : Digest,
          logCache log (seedQuery m.val tr) = some seed →
            ∀ s : Fin vcrSlicesPerSeed, extractSeedSlice seed s ∈ S then
        ((3 : ENNReal) / 4) ^ (vcrSlicesPerSeed * (vcrNumSeeds - queried.card))
      else 0
    else 0

open Classical in
/-- Total 7-seed potential `Ψ(log)`, zeroed out if `¬ LogGood log`. -/
noncomputable def seedPotential (log : QueryLog) : ENNReal :=
  if LogGood log then ∑ tr ∈ outputsFinset log, seedTerm log tr else 0

lemma seedPotential_nil : seedPotential [] = 0 := by
  classical
  simp [seedPotential, outputsFinset]

lemma one_le_seedPotential_of_hasBadQuery {log : QueryLog}
    (hg : LogGood log) (hbq : HasBadQuery log) :
    1 ≤ seedPotential log := by
  classical
  rcases hbq with ⟨tr, htr, S, hS, hcard, hall⟩
  unfold seedPotential
  rw [ite_eq_left hg]
  have hterm : seedTerm log tr = 1 := by
    unfold seedTerm
    rw [hS]
    dsimp only
    rw [ite_eq_left hcard]
    have hq : (Finset.univ.filter fun m : Fin vcrNumSeeds =>
        (logCache log (seedQuery m.val tr)).isSome) = Finset.univ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hall m with ⟨seed, hseed, _⟩
      rw [hseed]; rfl
    have hpass : ∀ m ∈ (Finset.univ.filter fun m : Fin vcrNumSeeds =>
        (logCache log (seedQuery m.val tr)).isSome),
        ∀ seed : Digest, logCache log (seedQuery m.val tr) = some seed →
          ∀ s : Fin vcrSlicesPerSeed, extractSeedSlice seed s ∈ S := by
      intro m _ seed hseed s
      rcases hall m with ⟨seed', hseed', hmem⟩
      rw [hseed] at hseed'
      injection hseed' with heq
      subst heq
      exact hmem s
    rw [ite_eq_left hpass, hq, Finset.card_univ, Fintype.card_fin, Nat.sub_self, mul_zero, pow_zero]
  calc (1 : ENNReal) = seedTerm log tr := hterm.symm
    _ ≤ ∑ t ∈ outputsFinset log, seedTerm log t := Finset.single_le_sum (fun _ _ => zero_le) htr

/-- Expected value of `f : α → ENNReal` under a `ProbComp α` distribution, using VCVio's
singleton output masses `Pr{let y ← c}[y = a]`. -/
noncomputable def compExp {α : Type} (c : ProbComp α) (f : α → ENNReal) : ENNReal :=
  ∑' a, Pr{let y ← c}[y = a] * f a

lemma compExp_pure {α : Type} (a : α) (f : α → ENNReal) :
    compExp (pure a) f = f a := by
  unfold compExp
  rw [tsum_eq_single a]
  · simp
  · intro b hba
    have hne : a ≠ b := hba.symm
    simp [hne]

lemma compExp_bind {α β : Type} (c : ProbComp α) (g : α → ProbComp β) (f : β → ENNReal) :
    compExp (c >>= g) f = compExp c (fun a => compExp (g a) f) :=
  tsum_prEvent_bind_mul c g f

lemma compExp_mono {α : Type} (c : ProbComp α) {f g : α → ENNReal} (h : ∀ a, f a ≤ g a) :
    compExp c f ≤ compExp c g :=
  ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)

lemma compExp_add {α : Type} (c : ProbComp α) (f g : α → ENNReal) :
    compExp c (fun a => f a + g a) = compExp c f + compExp c g := by
  unfold compExp
  simp_rw [mul_add]
  exact ENNReal.tsum_add

lemma compExp_const_le {α : Type} (c : ProbComp α) (k : ENNReal) :
    compExp c (fun _ => k) ≤ k := by
  unfold compExp
  rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

lemma prEvent_le_compExp {α : Type} (c : ProbComp α) (P : α → Prop) (f : α → ENNReal)
    (h : ∀ a, P a → 1 ≤ f a) :
    prEvent (P <$> c) ≤ compExp c f := by
  simpa only [compExp, bind_pure_comp] using prEvent_le_tsum_prEvent_mul_cost c P f h

lemma compExp_uniform_indicator_mul (P : Digest → Prop) [DecidablePred P] (w : ENNReal) :
    compExp ($ᵗ Digest) (fun y => if P y then w else 0) = prEvent (P <$> ($ᵗ Digest)) * w := by
  unfold compExp
  have hpr : prEvent (P <$> ($ᵗ Digest)) = ∑' y, if P y then Pr{let z ← ($ᵗ Digest)}[z = y] else 0 := by
    simpa only [bind_pure_comp] using prEvent_eq_tsum_ite ($ᵗ Digest) P
  rw [hpr, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  dsimp only
  by_cases hy : P y
  · rw [ite_eq_left hy, ite_eq_left hy]
  · rw [ite_eq_right hy, ite_eq_right hy, zero_mul, mul_zero]

private lemma tsum_finset_sum_ennreal {ι α : Type} (s : Finset ι) (f : ι → α → ENNReal) :
    (∑' a, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [ENNReal.tsum_add, ih]

/-- Single-transcript expectation bound: on a fresh query `x` from `log`, any existing
`tr ∈ outputsFinset log` has `E[1_{y ∉ stepBadSet} · seedTerm ((x, y) :: log) tr] ≤ seedTerm log tr`. -/
private lemma compExp_seedTerm_fresh_le (log : QueryLog) (x : CompressionSpec.Domain)
    (hfresh : logCache log x = none) {tr : Digest} (htr : tr ∈ outputsFinset log) :
    compExp ($ᵗ Digest) (fun y =>
        if y ∉ stepBadSet log x then seedTerm ((x, y) :: log) tr else 0) ≤
      seedTerm log tr := by
  classical
  by_cases hhit : ∃ m : Fin vcrNumSeeds, x = seedQuery m.val tr
  · rcases hhit with ⟨m0, hm0⟩
    cases hS : trPassingSet log tr with
    | none =>
      have h0 : ∀ y : Digest,
          (if y ∉ stepBadSet log x then seedTerm ((x, y) :: log) tr else 0) = 0 := by
        intro y
        by_cases hb : y ∉ stepBadSet log x
        · rw [ite_eq_left hb]
          unfold seedTerm
          rw [trPassingSet_cons_of_mem_outputs log x y hb htr, hS]
        · rw [ite_eq_right hb]
      simp_rw [h0]; simp only [compExp, mul_zero, tsum_zero, zero_le]
    | some S =>
      by_cases hcard : S.card ≤ 24
      · set queried0 : Finset (Fin vcrNumSeeds) :=
          Finset.univ.filter fun m => (logCache log (seedQuery m.val tr)).isSome
        by_cases hpass0 : ∀ m ∈ queried0, ∀ seed : Digest,
            logCache log (seedQuery m.val tr) = some seed →
              ∀ s : Fin vcrSlicesPerSeed, extractSeedSlice seed s ∈ S
        · have htermEq : seedTerm log tr =
              ((3 : ENNReal) / 4) ^ (vcrSlicesPerSeed * (vcrNumSeeds - queried0.card)) := by
            unfold seedTerm; rw [hS]; dsimp only; rw [ite_eq_left hcard, ite_eq_left hpass0]
          rw [htermEq]
          have hm0_not : m0 ∉ queried0 := by
            simp only [queried0, Finset.mem_filter, Finset.mem_univ, true_and,
              Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
            rw [← hm0, hfresh]
          have hqcard_lt : queried0.card < vcrNumSeeds := by
            have hle := Finset.card_le_card (Finset.subset_univ (insert m0 queried0))
            rw [Finset.card_insert_of_notMem hm0_not, Finset.card_univ, Fintype.card_fin] at hle
            omega
          have hqUpdate : ∀ y : Digest,
              (Finset.univ.filter fun m : Fin vcrNumSeeds =>
                (logCache ((x, y) :: log) (seedQuery m.val tr)).isSome) =
              insert m0 queried0 := by
            intro y
            ext m
            simp only [queried0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hm : m = m0
            · subst hm; rw [← hm0, logCache_cons_self]; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
            · have hne : seedQuery m.val tr ≠ x := by
                rw [hm0]
                intro heq
                have hhi := congrArg inputHi heq
                unfold seedQuery at hhi
                rw [inputHi_append, inputHi_append] at hhi
                unfold querySeedTag at hhi
                have hto := congrArg BitVec.toNat hhi
                have h1 : 0x5155455259000000 + m.val < 2 ^ 256 := by
                  have := m.isLt; unfold vcrNumSeeds at this; omega
                have h2 : 0x5155455259000000 + m0.val < 2 ^ 256 := by
                  have := m0.isLt; unfold vcrNumSeeds at this; omega
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hto
                exact hm (Fin.ext (by omega))
              rw [logCache_cons_of_ne log x _ y hne]
              simp [hm]
          have hpoint : ∀ y : Digest,
              (if y ∉ stepBadSet log x then seedTerm ((x, y) :: log) tr else 0) ≤
              (if ∀ s : Fin vcrSlicesPerSeed, extractSeedSlice y s ∈ S then
                ((3 : ENNReal) / 4) ^ (vcrSlicesPerSeed * (vcrNumSeeds - (queried0.card + 1)))
               else 0) := by
            intro y
            by_cases hb : y ∉ stepBadSet log x
            · rw [ite_eq_left hb]
              unfold seedTerm
              rw [trPassingSet_cons_of_mem_outputs log x y hb htr, hS]
              dsimp only
              rw [ite_eq_left hcard, hqUpdate y, Finset.card_insert_of_notMem hm0_not]
              by_cases hyS : ∀ s : Fin vcrSlicesPerSeed, extractSeedSlice y s ∈ S
              · rw [ite_eq_left hyS]
                split_ifs
                · exact le_rfl
                · exact zero_le
              · rw [ite_eq_right hyS]
                have hnotp : ¬ (∀ m ∈ insert m0 queried0, ∀ seed : Digest,
                    logCache ((x, y) :: log) (seedQuery m.val tr) = some seed →
                      ∀ s : Fin vcrSlicesPerSeed, extractSeedSlice seed s ∈ S) := by
                  intro hp
                  apply hyS
                  exact hp m0 (Finset.mem_insert_self _ _) y
                    (by rw [← hm0, logCache_cons_self])
                rw [ite_eq_right hnotp]
            · rw [ite_eq_right hb]; exact zero_le
          calc
            compExp ($ᵗ Digest) (fun y => if y ∉ stepBadSet log x then seedTerm ((x, y) :: log) tr else 0)
              ≤ compExp ($ᵗ Digest) (fun y =>
                  if ∀ s : Fin vcrSlicesPerSeed, extractSeedSlice y s ∈ S then
                    ((3 : ENNReal) / 4) ^ (vcrSlicesPerSeed * (vcrNumSeeds - (queried0.card + 1)))
                  else 0) := compExp_mono _ hpoint
            _ = prEvent ((fun y : Digest => ∀ s : Fin vcrSlicesPerSeed, extractSeedSlice y s ∈ S) <$> ($ᵗ Digest)) *
                  ((3 : ENNReal) / 4) ^ (vcrSlicesPerSeed * (vcrNumSeeds - (queried0.card + 1))) :=
                compExp_uniform_indicator_mul _ _
            _ ≤ ((3 : ENNReal) / 4) ^ vcrSlicesPerSeed *
                  ((3 : ENNReal) / 4) ^ (vcrSlicesPerSeed * (vcrNumSeeds - (queried0.card + 1))) :=
                mul_le_mul' (prEvent_allSlicesIn_le S hcard) le_rfl
            _ = ((3 : ENNReal) / 4) ^ (vcrSlicesPerSeed * (vcrNumSeeds - queried0.card)) := by
                rw [← pow_add]
                congr 1
                have : vcrNumSeeds - queried0.card = (vcrNumSeeds - (queried0.card + 1)) + 1 := by omega
                rw [this, mul_add, mul_one, add_comm]
        · have h0 : ∀ y : Digest,
              (if y ∉ stepBadSet log x then seedTerm ((x, y) :: log) tr else 0) = 0 := by
            intro y
            by_cases hb : y ∉ stepBadSet log x
            · rw [ite_eq_left hb]
              unfold seedTerm
              rw [trPassingSet_cons_of_mem_outputs log x y hb htr, hS]
              dsimp only
              rw [ite_eq_left hcard]
              have hnotpass : ¬ (∀ m ∈ (Finset.univ.filter fun m : Fin vcrNumSeeds =>
                  (logCache ((x, y) :: log) (seedQuery m.val tr)).isSome),
                  ∀ seed : Digest, logCache ((x, y) :: log) (seedQuery m.val tr) = some seed →
                    ∀ s : Fin vcrSlicesPerSeed, extractSeedSlice seed s ∈ S) := by
                intro hp
                apply hpass0
                intro m hm seed hseed s
                have hne : seedQuery m.val tr ≠ x := by
                  intro heq; rw [heq, hfresh] at hseed; cases hseed
                have hseed' : logCache ((x, y) :: log) (seedQuery m.val tr) = some seed := by
                  rw [logCache_cons_of_ne log x _ y hne, hseed]
                have hm' : m ∈ Finset.univ.filter fun m : Fin vcrNumSeeds =>
                    (logCache ((x, y) :: log) (seedQuery m.val tr)).isSome := by
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, ?_⟩
                  rw [hseed']; rfl
                exact hp m hm' seed hseed' s
              rw [ite_eq_right hnotpass]
            · rw [ite_eq_right hb]
          simp_rw [h0]; simp only [compExp, mul_zero, tsum_zero, zero_le]
      · have h0 : ∀ y : Digest,
            (if y ∉ stepBadSet log x then seedTerm ((x, y) :: log) tr else 0) = 0 := by
          intro y
          by_cases hb : y ∉ stepBadSet log x
          · rw [ite_eq_left hb]
            unfold seedTerm
            rw [trPassingSet_cons_of_mem_outputs log x y hb htr, hS]
            dsimp only
            rw [ite_eq_right hcard]
          · rw [ite_eq_right hb]
        simp_rw [h0]; simp only [compExp, mul_zero, tsum_zero, zero_le]
  · have hle : ∀ y : Digest,
        (if y ∉ stepBadSet log x then seedTerm ((x, y) :: log) tr else 0) ≤ seedTerm log tr := by
      intro y
      by_cases hb : y ∉ stepBadSet log x
      · rw [ite_eq_left hb]
        unfold seedTerm
        rw [trPassingSet_cons_of_mem_outputs log x y hb htr]
        have hcacheEq : ∀ m : Fin vcrNumSeeds,
            logCache ((x, y) :: log) (seedQuery m.val tr) =
            logCache log (seedQuery m.val tr) := by
          intro m
          have hne : seedQuery m.val tr ≠ x := fun heq => hhit ⟨m, heq.symm⟩
          rw [logCache_cons_of_ne log x _ y hne]
        simp_rw [hcacheEq]
        exact le_rfl
      · rw [ite_eq_right hb]; exact zero_le
    exact (compExp_mono _ hle).trans (compExp_const_le _ _)

/-- Key single-step supermartingale inequality on a fresh compression query `x` from `log`. -/
lemma compExp_seedPotential_fresh (log : QueryLog) (x : CompressionSpec.Domain)
    (hgood : LogGood log) (hfresh : logCache log x = none) :
    compExp ($ᵗ Digest) (fun y => seedPotential ((x, y) :: log)) ≤
      seedPotential log + ((3 : ENNReal) / 4) ^ vcrNumQueries := by
  classical
  have hpointwise : ∀ y : Digest,
      seedPotential ((x, y) :: log) ≤
        ((3 : ENNReal) / 4) ^ vcrNumQueries +
        ∑ tr ∈ outputsFinset log,
          (if y ∉ stepBadSet log x then seedTerm ((x, y) :: log) tr else 0) := by
    intro y
    unfold seedPotential
    by_cases hbad : y ∉ stepBadSet log x
    · have hg' : LogGood ((x, y) :: log) := ⟨hgood, hfresh, hbad⟩
      rw [ite_eq_left hg']
      have hynot : y ∉ outputsFinset log := by
        have ⟨hnc, _, _⟩ := not_mem_stepBadSet_parts hbad
        unfold outputsFinset
        rw [List.mem_toFinset, List.mem_map]
        rintro ⟨p, hp, rfl⟩
        exact hnc p hp rfl
      have houts : outputsFinset ((x, y) :: log) = insert y (outputsFinset log) := by
        unfold outputsFinset; simp
      rw [houts, Finset.sum_insert hynot]
      have hyTerm : seedTerm ((x, y) :: log) y ≤ ((3 : ENNReal) / 4) ^ vcrNumQueries := by
        unfold seedTerm
        cases htr : trPassingSet ((x, y) :: log) y with
        | none => exact zero_le
        | some S =>
          dsimp only
          split_ifs with hcard hpass
          · have hqEmpty : (Finset.univ.filter fun m : Fin vcrNumSeeds =>
                (logCache ((x, y) :: log) (seedQuery m.val y)).isSome) = ∅ := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
              have ⟨_, hnb, _⟩ := not_mem_stepBadSet_parts hbad
              have hneX : seedQuery m.val y ≠ x := by
                intro heq
                have hlo := congrArg inputLo heq
                unfold seedQuery at hlo
                rw [inputLo_append] at hlo
                exact hnb.2.1 hlo
              rw [logCache_cons_of_ne log x _ y hneX]
              cases hc : logCache log (seedQuery m.val y) with
              | none => rfl
              | some z =>
                exfalso
                have hmem := mem_of_logCache_eq_some hc
                exact hnb.1 ⟨(seedQuery m.val y, z), hmem, Or.inl (inputLo_append _ _).symm⟩
            rw [hqEmpty, Finset.card_empty, Nat.sub_zero]
            have hmul : vcrSlicesPerSeed * vcrNumSeeds = vcrNumQueries := mul_comm _ _
            rw [hmul]
          · exact zero_le
          · exact zero_le
      refine add_le_add hyTerm ?_
      apply Finset.sum_le_sum
      intro tr _
      simp [hbad]
    · have hng' : ¬ LogGood ((x, y) :: log) := fun hg' => hbad hg'.2.2
      rw [ite_eq_right hng']
      exact zero_le
  calc
    compExp ($ᵗ Digest) (fun y => seedPotential ((x, y) :: log))
      ≤ compExp ($ᵗ Digest) (fun y => ((3 : ENNReal) / 4) ^ vcrNumQueries +
          ∑ tr ∈ outputsFinset log,
            if y ∉ stepBadSet log x then seedTerm ((x, y) :: log) tr else 0) :=
        compExp_mono _ hpointwise
    _ = compExp ($ᵗ Digest) (fun _ => ((3 : ENNReal) / 4) ^ vcrNumQueries) +
        compExp ($ᵗ Digest) (fun y => ∑ tr ∈ outputsFinset log,
          if y ∉ stepBadSet log x then seedTerm ((x, y) :: log) tr else 0) :=
        compExp_add _ _ _
    _ ≤ ((3 : ENNReal) / 4) ^ vcrNumQueries +
        ∑ tr ∈ outputsFinset log,
          compExp ($ᵗ Digest) (fun y => if y ∉ stepBadSet log x then seedTerm ((x, y) :: log) tr else 0) := by
        refine add_le_add (compExp_const_le _ _) ?_
        unfold compExp
        simp_rw [Finset.mul_sum]
        rw [tsum_finset_sum_ennreal]
    _ ≤ ((3 : ENNReal) / 4) ^ vcrNumQueries + ∑ tr ∈ outputsFinset log, seedTerm log tr :=
        add_le_add le_rfl (Finset.sum_le_sum fun tr htr => compExp_seedTerm_fresh_le log x hfresh htr)
    _ = seedPotential log + ((3 : ENNReal) / 4) ^ vcrNumQueries := by
        unfold seedPotential; rw [ite_eq_left hgood, add_comm]

/-- Supermartingale expectation bound for `seedPotential` over any `budget`-bounded computation. -/
theorem compExp_seedPotential_from_log (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (bounded : PublicQueryBound computation budget) (log : QueryLog) :
    compExp (logRun permutation computation log) (fun r => seedPotential r.2) ≤
      seedPotential log + (budget : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries := by
  classical
  induction computation using OracleComp.inductionOn generalizing budget log with
  | pure value =>
    rw [logRun_pure, compExp_pure]
    exact le_self_add
  | query_bind query next ih =>
    change Oracle.callCost query ≤ budget ∧
      (∀ answer, PublicQueryBound (next answer) (budget - Oracle.callCost query)) at bounded
    rcases query with coins | publicQuery
    · rw [logRun_private, compExp_bind]
      calc
        compExp _ (fun a => compExp (logRun permutation (next a) log) (fun r => seedPotential r.2))
          ≤ compExp _ (fun _ => seedPotential log + (budget : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries) :=
            compExp_mono _ fun a => ih a budget (by simpa only [Oracle.callCost, Nat.sub_zero] using bounded.2 a) log
        _ ≤ seedPotential log + (budget : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries :=
            compExp_const_le _ _
    · have positive : 1 ≤ budget := bounded.1
      have tails : ∀ answer, PublicQueryBound (next answer) (budget - 1) := bounded.2
      have hbudget : ((budget - 1 : Nat) : ENNReal) + 1 = (budget : ENNReal) := by
        norm_cast; omega
      have hsmaller : seedPotential log + ((budget - 1 : Nat) : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries ≤
          seedPotential log + (budget : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries :=
        add_le_add le_rfl (mul_le_mul' (Nat.cast_le.mpr (Nat.sub_le budget 1)) le_rfl)
      rcases publicQuery with input | permQuery
      · rw [logRun_compress]
        cases hcached : logCache log input with
        | some answer =>
          exact (ih answer (budget - 1) (tails answer) log).trans hsmaller
        | none =>
          rw [compExp_bind]
          by_cases hgood : LogGood log
          · calc
              compExp ($ᵗ Digest) (fun y => compExp (logRun permutation (next y) ((input, y) :: log)) (fun r => seedPotential r.2))
                ≤ compExp ($ᵗ Digest) (fun y => seedPotential ((input, y) :: log) +
                    ((budget - 1 : Nat) : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries) :=
                  compExp_mono _ fun y => ih y (budget - 1) (tails y) ((input, y) :: log)
              _ = compExp ($ᵗ Digest) (fun y => seedPotential ((input, y) :: log)) +
                    compExp ($ᵗ Digest) (fun _ => ((budget - 1 : Nat) : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries) :=
                  compExp_add _ _ _
              _ ≤ (seedPotential log + ((3 : ENNReal) / 4) ^ vcrNumQueries) +
                    ((budget - 1 : Nat) : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries :=
                  add_le_add (compExp_seedPotential_fresh log input hgood hcached) (compExp_const_le _ _)
              _ = seedPotential log + (budget : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries := by
                  rw [add_assoc, add_comm (((3 : ENNReal) / 4) ^ vcrNumQueries)]
                  have : ((budget - 1 : Nat) : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries +
                      ((3 : ENNReal) / 4) ^ vcrNumQueries =
                      (((budget - 1 : Nat) : ENNReal) + 1) * ((3 : ENNReal) / 4) ^ vcrNumQueries := by
                    rw [add_mul, one_mul]
                  rw [this, hbudget]
          · calc
              compExp ($ᵗ Digest) (fun y => compExp (logRun permutation (next y) ((input, y) :: log)) (fun r => seedPotential r.2))
                ≤ compExp ($ᵗ Digest) (fun y => seedPotential ((input, y) :: log) +
                    ((budget - 1 : Nat) : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries) :=
                  compExp_mono _ fun y => ih y (budget - 1) (tails y) ((input, y) :: log)
              _ = compExp ($ᵗ Digest) (fun _ => ((budget - 1 : Nat) : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries) := by
                  congr 1; funext y
                  have hng' : ¬ LogGood ((input, y) :: log) := fun hg' => hgood hg'.1
                  simp [seedPotential, hng']
              _ ≤ ((budget - 1 : Nat) : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries :=
                  compExp_const_le _ _
              _ ≤ seedPotential log + (budget : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries :=
                  le_trans le_add_self hsmaller
      · rcases permQuery with input | input
        · rw [logRun_permute]; exact (ih _ (budget - 1) (tails _) log).trans hsmaller
        · rw [logRun_inverse]; exact (ih _ (budget - 1) (tails _) log).trans hsmaller

theorem prEvent_hasBadQuery_le (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (bounded : PublicQueryBound computation budget) :
    prEvent ((fun r => LogGood r.2 ∧ HasBadQuery r.2) <$> logRun permutation computation []) ≤
      (budget : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries := by
  calc
    prEvent ((fun r => LogGood r.2 ∧ HasBadQuery r.2) <$> logRun permutation computation [])
      ≤ compExp (logRun permutation computation []) (fun r => seedPotential r.2) :=
        prEvent_le_compExp _ _ _ fun r ⟨hg, hbq⟩ => one_le_seedPotential_of_hasBadQuery hg hbq
    _ ≤ seedPotential [] + (budget : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries :=
        compExp_seedPotential_from_log permutation computation budget bounded []
    _ = (budget : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries := by
        rw [seedPotential_nil, zero_add]

/-! ## 4. Unified ROM Arithmetic Bound (120-Bit Adaptive Binding) -/

/-- `(3 / 4)^350 ≤ 1 / 2^140` via `(3 / 4)^5 = 243 / 1024 ≤ 1 / 4 = 2^{-2}`. -/
lemma three_fourths_pow_350_le :
    ((3 : ENNReal) / 4) ^ vcrNumQueries ≤ 1 / (2 : ENNReal) ^ 140 := by
  unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed
  have h5 : ((3 : ENNReal) / 4) ^ 5 ≤ 1 / 4 := by
    rw [ennreal_div_pow]
    have hnum : (3 : ENNReal) ^ 5 ≤ 256 := by exact_mod_cast (show (3 ^ 5 : Nat) ≤ 256 by decide)
    have hden : (4 : ENNReal) ^ 5 = 256 * 4 := by exact_mod_cast (show (4 ^ 5 : Nat) = 256 * 4 by decide)
    rw [hden]
    calc (3 : ENNReal) ^ 5 / (256 * 4)
      ≤ 256 / (256 * 4) := ENNReal.div_le_div_right hnum _
      _ = (1 * 256) / (4 * 256) := by rw [one_mul, mul_comm]
      _ = 1 / 4 := ENNReal.mul_div_mul_right _ _ (by simp) (by simp)
  have hpow : (((3 : ENNReal) / 4) ^ 5) ^ 70 ≤ (1 / 4 : ENNReal) ^ 70 :=
    pow_le_pow_left' h5 70
  rw [← pow_mul] at hpow
  have h140 : (1 / 4 : ENNReal) ^ 70 = 1 / (2 : ENNReal) ^ 140 := by
    rw [ennreal_div_pow, one_pow]
    refine congrArg (1 / ·) ?_
    have h4 : (4 : ENNReal) = 2 ^ 2 := by exact_mod_cast (show (4 : Nat) = 2 ^ 2 by decide)
    rw [h4, ← pow_mul]
  exact hpow.trans_eq h140

/-- Master arithmetic bound: for `1 ≤ budget ≤ 2^120` and replay overhead `R ≤ 13000`,
the combined `¬ LogGood` + `HasBadQuery` error is strictly within `budget / 2^120`. -/
theorem canopy_rom_arithmetic_bound (budget overhead : Nat)
    (hpos : 1 ≤ budget) (hsmall : budget ≤ 2 ^ BINDING_SECURITY_BITS)
    (hover : overhead ≤ 13000) :
    (∑ step ∈ Finset.range (budget + overhead),
      ((3 * step + 65560 : Nat) : ENNReal) / 2 ^ 256) +
    ((budget + overhead : Nat) : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries ≤
      (budget : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
  set N := budget + overhead
  have hpart1 : (∑ step ∈ Finset.range N, ((3 * step + 65560 : Nat) : ENNReal) / 2 ^ 256) ≤
      (budget : ENNReal) / (2 * 2 ^ BINDING_SECURITY_BITS) := by
    have hsumLe : (∑ step ∈ Finset.range N, ((3 * step + 65560 : Nat) : ENNReal) / 2 ^ 256) ≤
        ((N * (3 * N + 65560) : Nat) : ENNReal) / 2 ^ 256 := by
      have hdivSum : (∑ step ∈ Finset.range N, ((3 * step + 65560 : Nat) : ENNReal) / 2 ^ 256) =
          (∑ step ∈ Finset.range N, ((3 * step + 65560 : Nat) : ENNReal)) / 2 ^ 256 := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      rw [hdivSum]
      apply ENNReal.div_le_div_right
      calc
        ∑ step ∈ Finset.range N, ((3 * step + 65560 : Nat) : ENNReal)
          ≤ ∑ _step ∈ Finset.range N, ((3 * N + 65560 : Nat) : ENNReal) :=
            Finset.sum_le_sum fun step hstep => by
              have hs : step < N := Finset.mem_range.mp hstep
              exact_mod_cast (show 3 * step + 65560 ≤ 3 * N + 65560 by omega)
        _ = (N : ENNReal) * ((3 * N + 65560 : Nat) : ENNReal) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((N * (3 * N + 65560) : Nat) : ENNReal) := by push_cast; rfl
    have hNat : N * (3 * N + 65560) ≤ budget * 2 ^ 135 := by
      have hNle : N ≤ budget + 13000 := by omega
      have hquad : budget * budget ≤ budget * 2 ^ 120 := Nat.mul_le_mul_left budget hsmall
      change budget ≤ 2 ^ 120 at hsmall
      nlinarith
    have hcast : ((N * (3 * N + 65560) : Nat) : ENNReal) ≤ (budget : ENNReal) * 2 ^ 135 := by
      exact_mod_cast hNat
    calc
      _ ≤ ((N * (3 * N + 65560) : Nat) : ENNReal) / 2 ^ 256 := hsumLe
      _ ≤ ((budget : ENNReal) * 2 ^ 135) / 2 ^ 256 := ENNReal.div_le_div_right hcast _
      _ = (budget : ENNReal) / (2 * 2 ^ BINDING_SECURITY_BITS) := by
          change ((budget : ENNReal) * 2 ^ 135) / 2 ^ 256 = (budget : ENNReal) / (2 * 2 ^ 120)
          rw [show (2 : ENNReal) ^ 256 = (2 * 2 ^ 120) * 2 ^ 135 by rw [mul_assoc, ← pow_add, ← pow_succ']]
          exact ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)
  have hpart2 : ((N : Nat) : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries ≤
      (budget : ENNReal) / (2 * 2 ^ BINDING_SECURITY_BITS) := by
    have hN : N ≤ budget * 2 ^ 19 := by
      have : overhead ≤ 13000 * budget := by nlinarith
      omega
    have hcast : (N : ENNReal) ≤ (budget : ENNReal) * 2 ^ 19 := by exact_mod_cast hN
    calc
      (N : ENNReal) * ((3 : ENNReal) / 4) ^ vcrNumQueries
        ≤ ((budget : ENNReal) * 2 ^ 19) * (1 / (2 : ENNReal) ^ 140) :=
          mul_le_mul' hcast three_fourths_pow_350_le
      _ = ((budget : ENNReal) * 2 ^ 19) / (2 : ENNReal) ^ 140 := by
          rw [mul_one_div]
      _ = (budget : ENNReal) / (2 * 2 ^ BINDING_SECURITY_BITS) := by
          change ((budget : ENNReal) * 2 ^ 19) / 2 ^ 140 = (budget : ENNReal) / (2 * 2 ^ 120)
          rw [show (2 : ENNReal) ^ 140 = (2 * 2 ^ 120) * 2 ^ 19 by rw [mul_assoc, ← pow_add, ← pow_succ']]
          exact ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)
  calc
    _ ≤ (budget : ENNReal) / (2 * 2 ^ BINDING_SECURITY_BITS) +
        (budget : ENNReal) / (2 * 2 ^ BINDING_SECURITY_BITS) := add_le_add hpart1 hpart2
    _ = (2 * (budget : ENNReal)) / (2 * 2 ^ BINDING_SECURITY_BITS) := by
        rw [← ENNReal.add_div, ← two_mul]
    _ = (budget : ENNReal) / 2 ^ BINDING_SECURITY_BITS :=
        ENNReal.mul_div_mul_left _ _ (by positivity) (by finiteness)

/-- Master ROM probability theorem: for any `budget + overhead`-bounded computation (`overhead ≤ 13000`,
`1 ≤ budget ≤ 2^120`), the probability that `logRun` ends with `¬ LogGood ∨ HasBadQuery` is
at most `budget / 2^120`. -/
theorem canopy_rom_bad_bound (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (budget overhead : Nat)
    (hpos : 1 ≤ budget) (hsmall : budget ≤ 2 ^ BINDING_SECURITY_BITS)
    (hover : overhead ≤ 13000)
    (bounded : PublicQueryBound computation (budget + overhead)) :
    prEvent ((fun r => ¬ LogGood r.2 ∨ HasBadQuery r.2) <$> logRun permutation computation []) ≤
      (budget : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
  have hunion :
      prEvent ((fun r => ¬ LogGood r.2 ∨ HasBadQuery r.2) <$> logRun permutation computation []) ≤
      prEvent ((fun r => ¬ LogGood r.2) <$> logRun permutation computation []) +
      prEvent ((fun r => LogGood r.2 ∧ HasBadQuery r.2) <$> logRun permutation computation []) := by
    classical
    rw [prEvent_eq_tsum_ite, prEvent_eq_tsum_ite, prEvent_eq_tsum_ite]
    rw [← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro r
    by_cases hg : LogGood r.2 <;> by_cases hbq : HasBadQuery r.2 <;> simp [hg, hbq]
  exact hunion.trans ((add_le_add
    (prEvent_not_logGood_le permutation computation (budget + overhead) bounded)
    (prEvent_hasBadQuery_le permutation computation (budget + overhead) bounded)).trans
    (canopy_rom_arithmetic_bound budget overhead hpos hsmall hover))

/-! ## 5. Deterministic Extraction from `LogGood ∧ ¬ HasBadQuery` -/

/-- Splitting a good log at any entry `(x, y) ∈ log` gives a good prefix `pref` with
`y ∉ stepBadSet pref x` where every `u ∈ keyHalves pref` is frozen from `pref` to `log`. -/
lemma split_at_mem_of_logGood {log : QueryLog} (hg : LogGood log)
    {x : CompressionSpec.Domain} {y : Digest} (hmem : (x, y) ∈ log) :
    ∃ (pref suff : QueryLog),
      log = suff ++ (x, y) :: pref ∧
      LogGood pref ∧
      y ∉ stepBadSet pref x ∧
      (∀ u, InKeyHalves pref u →
        (∀ d idx, walkTreeDown log d u idx = walkTreeDown pref d u idx) ∧
        (∀ j, extractCosetPair log j u = extractCosetPair pref j u) ∧
        (∀ j hj, extractCosetWord log j hj u = extractCosetWord pref j hj u) ∧
        (∀ fuel, unwindLeft log fuel u = unwindLeft pref fuel u)) := by
  induction log with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨hx, hy⟩
    rcases hg with ⟨htl, hfresh, hnotbad⟩
    have ⟨_, hnb, _⟩ := not_mem_stepBadSet_parts hnotbad
    rcases List.mem_cons.mp hmem with heq | htlmem
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨tl, [], rfl, htl, hnotbad, fun u hu => ?_⟩
      refine ⟨fun d idx => walkTreeDown_cons_of_inKeyHalves tl x y hnb d u idx hu,
              fun j => funext fun q => extractCosetPair_cons_of_inKeyHalves tl x y hnb j u q hu,
              fun j hj => extractCosetWord_cons_of_inKeyHalves tl x y hnb j hj u hu,
              fun fuel => unwindLeft_cons_of_inKeyHalves tl x y hnb fuel u hu⟩
    · obtain ⟨pref, suff, hsplit, hgp, hynot, hfreeze⟩ := ih htl htlmem
      refine ⟨pref, (hx, hy) :: suff, by simp [hsplit], hgp, hynot, fun u hu => ?_⟩
      have hu_tl : InKeyHalves tl u := by
        rcases hu with ⟨p, hp, hside⟩
        refine ⟨p, ?_, hside⟩
        rw [hsplit]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
      have ⟨hw, hp, hword, hunw⟩ := hfreeze u hu
      refine ⟨fun d idx => (walkTreeDown_cons_of_inKeyHalves tl hx hy hnb d u idx hu_tl).trans (hw d idx),
              fun j => funext fun q =>
                (extractCosetPair_cons_of_inKeyHalves tl hx hy hnb j u q hu_tl).trans (congrFun (hp j) q),
              fun j hj => (extractCosetWord_cons_of_inKeyHalves tl hx hy hnb j hj u hu_tl).trans (hword j hj),
              fun fuel => (unwindLeft_cons_of_inKeyHalves tl hx hy hnb fuel u hu_tl).trans (hunw fuel)⟩

/-- Helper for causal challenge extraction: splitting a good `log` at `(R ++ L, y) ∈ log` where
`unwindLeft log fuel L = some (mask, rt, abs, outs)` (`fuel ≤ 29`) recovers a prefix `pref`
with identical unwinding of `L`, frozen codewords for `rt` and all `d ∈ abs`, and `y ∉ algBadSet pref (R ++ L)`. -/
lemma split_challenge_of_logGood {log : QueryLog} (hg : LogGood log)
    {L R y : Digest} {fuel : Nat} (hfuel : fuel ≤ 29)
    {mask : Nat} {rt : Digest} {abs outs : List Digest}
    (hmem : (R ++ L, y) ∈ log)
    (huL : unwindLeft log fuel L = some (mask, rt, abs, outs)) :
    ∃ pref : QueryLog,
      y ∉ algBadSet pref (R ++ L) ∧
      unwindLeft pref 29 L = some (mask, rt, abs, outs) ∧
      extractCosetWord pref 0 (by omega) rt = extractCosetWord log 0 (by omega) rt ∧
      (∀ d ∈ abs, ∀ j (hj : j < 4),
        extractCosetWord pref j hj d = extractCosetWord log j hj d) := by
  have hnc := logStructGood_noCollision (logGood_structGood hg)
  obtain ⟨pref, suff, hsplit, hgp, hynot, hfreeze⟩ := split_at_mem_of_logGood hg hmem
  have ⟨_, _, hnoAlg⟩ := not_mem_stepBadSet_parts hynot
  have hL_in_pref : ∃ xL, (xL, L) ∈ pref := by
    have hfpSome : ∃ lr, findPreimage log L = some lr := by
      cases fuel with
      | zero => simp [unwindLeft] at huL
      | succ f =>
        simp only [unwindLeft] at huL
        cases hfp : findPreimage log L with
        | none => rw [hfp] at huL; cases huL
        | some lr => exact ⟨lr, rfl⟩
    rcases hfpSome with ⟨⟨L', R'⟩, hfp⟩
    let xL' : CompressionSpec.Domain := R' ++ L'
    have hmemL : (xL', L) ∈ log := findPreimage_mem_log hfp
    rw [hsplit] at hmemL
    let xRL : CompressionSpec.Domain := R ++ L
    have hnotLater : ∀ (s : QueryLog), LogGood (s ++ (xRL, y) :: pref) →
        ∀ p ∈ s ++ [(xRL, y)], p.2 ≠ L := by
      intro s
      induction s with
      | nil =>
        intro hgs p hp
        simp only [List.nil_append, List.mem_singleton] at hp
        subst hp
        have ⟨_, hnb, _⟩ := not_mem_stepBadSet_parts hgs.2.2
        simpa [xRL, inputLo_append] using hnb.2.1
      | cons hd tl ihs =>
        intro hgs p hp
        rcases List.mem_cons.mp hp with heq | htlp
        · subst heq
          have ⟨_, hnb, _⟩ := not_mem_stepBadSet_parts hgs.2.2
          intro heqL
          apply hnb.1
          refine ⟨(xRL, y), ?_, Or.inl (by rw [heqL]; exact (inputLo_append R L).symm)⟩
          exact List.mem_append_right _ List.mem_cons_self
        · exact ihs hgs.1 p htlp
    have hsplit2 : suff ++ (xRL, y) :: pref = (suff ++ [(xRL, y)]) ++ pref := by simp
    rw [hsplit2, List.mem_append] at hmemL
    rcases hmemL with hbadL | hgoodL
    · exfalso; exact hnotLater suff (hsplit ▸ hg) (xL', L) hbadL rfl
    · exact ⟨xL', hgoodL⟩
  rcases hL_in_pref with ⟨xL, hxL⟩
  have huL29 : unwindLeft log 29 L = some (mask, rt, abs, outs) := unwindLeft_mono hfuel huL
  have hxL_log : (xL, L) ∈ log := by
    rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hxL)
  have hfpLog : findPreimage log L = some (inputLo xL, inputHi xL) :=
    findPreimage_eq_of_mem hnc (L := inputLo xL) (R := inputHi xL)
      (by rw [append_inputHi_inputLo]; exact hxL_log)
  have hfpPref : findPreimage pref L = some (inputLo xL, inputHi xL) :=
    findPreimage_eq_of_mem (logStructGood_noCollision (logGood_structGood hgp))
      (L := inputLo xL) (R := inputHi xL) (by rw [append_inputHi_inputLo]; exact hxL)
  have huLpref : unwindLeft pref 29 L = some (mask, rt, abs, outs) := by
    conv at huL29 => lhs; unfold unwindLeft
    conv => lhs; unfold unwindLeft
    rw [hfpLog] at huL29
    rw [hfpPref]
    cases hm : maskOfTag (inputLo xL) with
    | some m => simp only [hm] at huL29 ⊢; exact huL29
    | none =>
      simp only [hm] at huL29 ⊢
      have hkhLo : InKeyHalves pref (inputLo xL) := ⟨(xL, L), hxL, Or.inl rfl⟩
      rw [← (hfreeze (inputLo xL) hkhLo).2.2.2 28]
      exact huL29
  have ⟨hrtKH, habsKH⟩ := unwindLeft_rt_inKeyHalves huLpref
  refine ⟨pref, hnoAlg, huLpref, ((hfreeze rt hrtKH).2.2.1 0 (by omega)).symm, fun d hd j hj => ?_⟩
  exact ((hfreeze d (habsKH d hd)).2.2.1 j hj).symm

/-- All `MT_top` compression inputs for `c : Fin (bfCodeLen j) → GF256` are present in `log`. -/
def cosetTreeInLog (log : QueryLog) (j : Nat) (hj : j < 4) (c : Fin (bfCodeLen j) → GF256) : Prop :=
  ∀ q : Fin (bfCodeLen (j + 1)),
    let L := gfToDigest (c ⟨q.val, by
      have := bfCodeLen_step_aux j hj; omega⟩)
    let R := gfToDigest (c ⟨q.val + bfCodeLen (j + 1), by
      have := bfCodeLen_step_aux j hj; omega⟩)
    logCache log (R ++ L) ≠ none ∧
    climbPathInLog log (combine (cOfLog log) L R) q.val (cosetSiblings (cOfLog log) j hj c q.val)
where
  bfCodeLen_step_aux (j : Nat) (hj : j < 4) : bfCodeLen j = 2 * bfCodeLen (j + 1) := by
    unfold bfCodeLen; interval_cases j <;> decide

/-- **Mode 0 Extraction:** If `LogGood log`, `cosetTreeRoot (cOfLog log) 0 _ (bfEncode 0 y) = rt`,
and all `MT_top` openings are in `log`, then `extractCosetWord log 0 _ rt = bfEncode 0 y`,
so `hammingDist (extractCosetWord log 0 _ rt) (bfEncode 0 y) = 0 ≤ 16`. -/
theorem extract_mode0_of_good_log {log : QueryLog} (hg : LogGood log)
    {rt : Digest} {y : Fin 16 → GF256}
    (hrt : cosetTreeRoot (cOfLog log) 0 (by omega) (bfEncode 0 y) = rt)
    (hinLog : cosetTreeInLog log 0 (by omega) (bfEncode 0 y)) :
    extractCosetWord log 0 (by omega) rt = bfEncode 0 y ∧
    hammingDist (extractCosetWord log 0 (by omega) rt) (bfEncode 0 y) ≤ bfRadius 0 := by
  have hsg := logGood_structGood hg
  have hnc := logStructGood_noCollision hsg
  have hnd := logStructGood_nodup hsg
  have heq : extractCosetWord log 0 (by omega) rt = bfEncode 0 y := by
    funext i
    by_cases hlt : i.val < 32
    · set q : Fin 32 := ⟨i.val, hlt⟩
      have ⟨hleaf, hpath⟩ := hinLog q
      have hclimb := climbPath_cosetSiblings (cOfLog log) 0 (by omega) (bfEncode 0 y) q
      rw [hrt] at hclimb
      have hlen : (cosetSiblings (cOfLog log) 0 (by omega) (bfEncode 0 y) q.val).length =
          cosetTreeDepth 0 := by simp [cosetSiblings, cosetTreeDepth]
      have hpair := extractCosetPair_of_climbPath hnc hnd 0 rt _ _ q.val _ hlen hleaf hpath hclimb
      have ⟨hL, _⟩ := extractCosetWord_of_pair (log := log) (j := 0) (by omega) (q := q.val) hlt hpair
      simpa [q, digestToGF_gfToDigest] using hL
    · set q : Fin 32 := ⟨i.val - 32, by have := i.isLt; unfold bfCodeLen at this; omega⟩
      have ⟨hleaf, hpath⟩ := hinLog q
      have hclimb := climbPath_cosetSiblings (cOfLog log) 0 (by omega) (bfEncode 0 y) q
      rw [hrt] at hclimb
      have hlen : (cosetSiblings (cOfLog log) 0 (by omega) (bfEncode 0 y) q.val).length =
          cosetTreeDepth 0 := by simp [cosetSiblings, cosetTreeDepth]
      have hpair := extractCosetPair_of_climbPath hnc hnd 0 rt _ _ q.val _ hlen hleaf hpath hclimb
      have ⟨_, hR⟩ := extractCosetWord_of_pair (log := log) (j := 0) (by omega)
        (q := q.val) (show q.val < bfCodeLen 1 by change q.val < 32; exact q.isLt) hpair
      have hiEq : (⟨q.val + bfCodeLen 1, by
          change q.val + 32 < 64; have := q.isLt; omega⟩ : Fin (bfCodeLen 0)) = i := by
        apply Fin.ext; dsimp [q, bfCodeLen]; omega
      rw [← hiEq]
      simpa only [digestToGF_gfToDigest] using hR
  refine ⟨heq, ?_⟩
  rw [heq, hammingDist_self]
  exact Nat.zero_le _

/-- Predicate recording that every compression query made by `verifyUpperMode1` is in `log`. -/
noncomputable def verifyUpperMode1InLog (log : QueryLog) (rt : Digest)
    (positions : Positions) (pf : VCRUpperProof) : Prop :=
  let c := cOfLog log
  let mask := touchedMask positions
  let stInit := combine c (fsInitTag mask) rt
  let tr := computeTranscript c rt mask pf
  logCache log (rt ++ fsInitTag mask) ≠ none ∧
  foldlInLog log stInit pf.capRoots ∧
  logCache log (pf.c00 ++ tr.gamma) ≠ none ∧
  logCache log (pf.c02 ++ combine c tr.gamma pf.c00) ≠ none ∧
  logCache log (pf.rt1 ++ tr.r1) ≠ none ∧
  logCache log (pf.c10 ++ tr.st1) ≠ none ∧
  logCache log (pf.c12 ++ combine c tr.st1 pf.c10) ≠ none ∧
  logCache log (pf.rt2 ++ tr.r2) ≠ none ∧
  logCache log (pf.c20 ++ tr.st2) ≠ none ∧
  logCache log (pf.c22 ++ combine c tr.st2 pf.c20) ≠ none ∧
  logCache log (pf.rt3 ++ tr.r3) ≠ none ∧
  logCache log (pf.c30 ++ tr.st3) ≠ none ∧
  logCache log (pf.c32 ++ combine c tr.st3 pf.c30) ≠ none ∧
  logCache log (pf.zeta' ++ tr.r4) ≠ none ∧
  (∀ m : Fin vcrNumSeeds, logCache log (querySeedTag m.val ++ tr.trFinal) ≠ none) ∧
  ∀ t : Fin vcrNumQueries,
    let q := extractQueryIndex tr.seeds t
    let q0 := q.val
    let q1 := q.val % 16
    let q2 := q.val % 8
    let q3 := q.val % 4
    let qp := pf.queries t
    let v1 := gfToDigest (bfFoldPair 0 q0 (digestToGF qp.L0) (digestToGF qp.R0) (digestToGF tr.r1))
    let (L1, R1) := placePair v1 qp.coset1 (decide (16 ≤ q0))
    let v2 := gfToDigest (bfFoldPair 1 q1 (digestToGF L1) (digestToGF R1) (digestToGF tr.r2))
    let (L2, R2) := placePair v2 qp.coset2 (decide (8 ≤ q1))
    let v3 := gfToDigest (bfFoldPair 2 q2 (digestToGF L2) (digestToGF R2) (digestToGF tr.r3))
    let (L3, R3) := placePair v3 qp.coset3 (decide (4 ≤ q2))
    logCache log (qp.R0 ++ qp.L0) ≠ none ∧
    climbPathInLog log (combine c qp.L0 qp.R0) q0 qp.sib0 ∧
    logCache log (R1 ++ L1) ≠ none ∧
    climbPathInLog log (combine c L1 R1) q1 qp.sib1 ∧
    logCache log (R2 ++ L2) ≠ none ∧
    climbPathInLog log (combine c L2 R2) q2 qp.sib2 ∧
    logCache log (R3 ++ L3) ≠ none ∧
    climbPathInLog log (combine c L3 R3) q3 qp.sib3

private lemma getD_append_offset (l1 l2 : List Digest) (k : Nat) :
    (l1 ++ l2).getD (l1.length + k) 0 = l2.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right l1.length k), Nat.add_sub_cancel_left]

private lemma bfQueryPasses_of_verifyQuery {log : QueryLog}
    (hnc : LogNoCollision log) (hnd : (log.map Prod.fst).Nodup)
    (rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 : Digest) (q : Fin 32) (qp : BaseFoldQueryProof)
    (hv : verifyQuery (cOfLog log) rt rt1 rt2 rt3 zeta' r1 r2 r3 r4 q qp)
    (hi :
      let c := cOfLog log
      let q0 := q.val
      let q1 := q.val % 16
      let q2 := q.val % 8
      let q3 := q.val % 4
      let v1 := gfToDigest (bfFoldPair 0 q0 (digestToGF qp.L0) (digestToGF qp.R0) (digestToGF r1))
      let (L1, R1) := placePair v1 qp.coset1 (decide (16 ≤ q0))
      let v2 := gfToDigest (bfFoldPair 1 q1 (digestToGF L1) (digestToGF R1) (digestToGF r2))
      let (L2, R2) := placePair v2 qp.coset2 (decide (8 ≤ q1))
      let v3 := gfToDigest (bfFoldPair 2 q2 (digestToGF L2) (digestToGF R2) (digestToGF r3))
      let (L3, R3) := placePair v3 qp.coset3 (decide (4 ≤ q2))
      logCache log (qp.R0 ++ qp.L0) ≠ none ∧
      climbPathInLog log (combine c qp.L0 qp.R0) q0 qp.sib0 ∧
      logCache log (R1 ++ L1) ≠ none ∧
      climbPathInLog log (combine c L1 R1) q1 qp.sib1 ∧
      logCache log (R2 ++ L2) ≠ none ∧
      climbPathInLog log (combine c L2 R2) q2 qp.sib2 ∧
      logCache log (R3 ++ L3) ≠ none ∧
      climbPathInLog log (combine c L3 R3) q3 qp.sib3) :
    bfQueryPasses
      (extractCosetWord log 0 (by omega) rt)
      (extractCosetWord log 1 (by omega) rt1)
      (extractCosetWord log 2 (by omega) rt2)
      (extractCosetWord log 3 (by omega) rt3)
      (digestToGF zeta') (digestToGF r1) (digestToGF r2) (digestToGF r3) (digestToGF r4) q := by
  unfold verifyQuery at hv
  rcases hv with ⟨hlen0, hlen1, hlen2, hlen3, hcl0, hcl1, hcl2, hcl3, hv4⟩
  rcases hi with ⟨hl0, hp0, hl1, hp1, hl2, hp2, hl3, hp3⟩
  let q0 := q.val
  let q1 := q.val % 16
  let q2 := q.val % 8
  let q3 := q.val % 4
  let c0 := extractCosetWord log 0 (by omega) rt
  let c1 := extractCosetWord log 1 (by omega) rt1
  let c2 := extractCosetWord log 2 (by omega) rt2
  let c3 := extractCosetWord log 3 (by omega) rt3
  have hpair0 := extractCosetPair_of_climbPath hnc hnd 0 rt qp.L0 qp.R0 q0 qp.sib0
    (by simp [hlen0, cosetTreeDepth]) hl0 hp0 hcl0
  have ⟨h0L, h0R⟩ := extractCosetWord_of_pair (log := log) (j := 0) (by omega)
    (show q0 < bfCodeLen 1 by change q.val < 32; exact q.isLt) hpair0
  let v1 := gfToDigest (bfFoldPair 0 q0 (digestToGF qp.L0) (digestToGF qp.R0) (digestToGF r1))
  let L1 := (placePair v1 qp.coset1 (decide (16 ≤ q0))).1
  let R1 := (placePair v1 qp.coset1 (decide (16 ≤ q0))).2
  have hpair1 := extractCosetPair_of_climbPath hnc hnd 1 rt1 L1 R1 q1 qp.sib1
    (by simp [hlen1, cosetTreeDepth]) hl1 hp1 hcl1
  have ⟨h1L, h1R⟩ := extractCosetWord_of_pair (log := log) (j := 1) (by omega)
    (show q1 < bfCodeLen 2 by change q.val % 16 < 16; omega) hpair1
  let v2 := gfToDigest (bfFoldPair 1 q1 (digestToGF L1) (digestToGF R1) (digestToGF r2))
  let L2 := (placePair v2 qp.coset2 (decide (8 ≤ q1))).1
  let R2 := (placePair v2 qp.coset2 (decide (8 ≤ q1))).2
  have hpair2 := extractCosetPair_of_climbPath hnc hnd 2 rt2 L2 R2 q2 qp.sib2
    (by simp [hlen2, cosetTreeDepth]) hl2 hp2 hcl2
  have ⟨h2L, h2R⟩ := extractCosetWord_of_pair (log := log) (j := 2) (by omega)
    (show q2 < bfCodeLen 3 by change q.val % 8 < 8; omega) hpair2
  let v3 := gfToDigest (bfFoldPair 2 q2 (digestToGF L2) (digestToGF R2) (digestToGF r3))
  let L3 := (placePair v3 qp.coset3 (decide (4 ≤ q2))).1
  let R3 := (placePair v3 qp.coset3 (decide (4 ≤ q2))).2
  have hpair3 := extractCosetPair_of_climbPath hnc hnd 3 rt3 L3 R3 q3 qp.sib3
    (by simp [hlen3, cosetTreeDepth]) hl3 hp3 hcl3
  have ⟨h3L, h3R⟩ := extractCosetWord_of_pair (log := log) (j := 3) (by omega)
    (show q3 < bfCodeLen 4 by change q.val % 4 < 4; omega) hpair3
  unfold bfQueryPasses
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfold0 : bfFold 0 (by omega) c0 (digestToGF r1) q = digestToGF v1 := by
      unfold bfFold; dsimp only
      have h0L' : c0 ⟨q0, by change q0 < 64; omega⟩ = digestToGF qp.L0 := h0L
      have h0R' : c0 ⟨q0 + bfCodeLen 1, by change q0 + 32 < 64; omega⟩ = digestToGF qp.R0 := h0R
      change bfFoldPair 0 q0 (c0 ⟨q0, _⟩) (c0 ⟨q0 + bfCodeLen 1, _⟩) (digestToGF r1) = _
      rw [h0L', h0R', digestToGF_gfToDigest]
    rw [hfold0]
    by_cases h16 : 16 ≤ q0
    · have hR1eq : R1 = v1 := by simp [R1, placePair, h16]
      have hqEq : (⟨q1 + bfCodeLen 2, by change q1 + 16 < 32; omega⟩ : Fin (bfCodeLen 1)) = q := by
        apply Fin.ext; dsimp [q1, q0, bfCodeLen]; omega
      rw [← hqEq]; exact hR1eq ▸ h1R.symm
    · have hL1eq : L1 = v1 := by simp [L1, placePair, h16]
      have hqEq : (⟨q1, by change q1 < 32; omega⟩ : Fin (bfCodeLen 1)) = q := by
        apply Fin.ext; dsimp [q1, q0]; omega
      rw [← hqEq]; exact hL1eq ▸ h1L.symm
  · have hfold1 : bfFold 1 (by omega) c1 (digestToGF r2) ⟨q1, by change q1 < 16; omega⟩ = digestToGF v2 := by
      unfold bfFold; dsimp only
      have h1L' : c1 ⟨q1, by change q1 < 32; omega⟩ = digestToGF L1 := h1L
      have h1R' : c1 ⟨q1 + bfCodeLen 2, by change q1 + 16 < 32; omega⟩ = digestToGF R1 := h1R
      change bfFoldPair 1 q1 (c1 ⟨q1, _⟩) (c1 ⟨q1 + bfCodeLen 2, _⟩) (digestToGF r2) = _
      rw [h1L', h1R', digestToGF_gfToDigest]
    change bfFold 1 (by omega) c1 (digestToGF r2) ⟨q1, by change q1 < 16; omega⟩ =
      c2 ⟨q1, by change q1 < 16; omega⟩
    rw [hfold1]
    by_cases h8 : 8 ≤ q1
    · have hR2eq : R2 = v2 := by simp [R2, placePair, h8]
      have hqEq : (⟨q2 + bfCodeLen 3, by change q2 + 8 < 16; omega⟩ : Fin (bfCodeLen 2)) =
          ⟨q1, by change q1 < 16; omega⟩ := by
        apply Fin.ext; dsimp [q2, q1, bfCodeLen]; omega
      rw [← hqEq]; exact hR2eq ▸ h2R.symm
    · have hL2eq : L2 = v2 := by simp [L2, placePair, h8]
      have hqEq : (⟨q2, by change q2 < 16; omega⟩ : Fin (bfCodeLen 2)) =
          ⟨q1, by change q1 < 16; omega⟩ := by
        apply Fin.ext; dsimp [q2, q1]; omega
      rw [← hqEq]; exact hL2eq ▸ h2L.symm
  · have hfold2 : bfFold 2 (by omega) c2 (digestToGF r3) ⟨q2, by change q2 < 8; omega⟩ = digestToGF v3 := by
      unfold bfFold; dsimp only
      have h2L' : c2 ⟨q2, by change q2 < 16; omega⟩ = digestToGF L2 := h2L
      have h2R' : c2 ⟨q2 + bfCodeLen 3, by change q2 + 8 < 16; omega⟩ = digestToGF R2 := h2R
      change bfFoldPair 2 q2 (c2 ⟨q2, _⟩) (c2 ⟨q2 + bfCodeLen 3, _⟩) (digestToGF r3) = _
      rw [h2L', h2R', digestToGF_gfToDigest]
    change bfFold 2 (by omega) c2 (digestToGF r3) ⟨q2, by change q2 < 8; omega⟩ =
      c3 ⟨q2, by change q2 < 8; omega⟩
    rw [hfold2]
    by_cases h4 : 4 ≤ q2
    · have hR3eq : R3 = v3 := by simp [R3, placePair, h4]
      have hqEq : (⟨q3 + bfCodeLen 4, by change q3 + 4 < 8; omega⟩ : Fin (bfCodeLen 3)) =
          ⟨q2, by change q2 < 8; omega⟩ := by
        apply Fin.ext; dsimp [q3, q2, bfCodeLen]; omega
      rw [← hqEq]; exact hR3eq ▸ h3R.symm
    · have hL3eq : L3 = v3 := by simp [L3, placePair, h4]
      have hqEq : (⟨q3, by change q3 < 8; omega⟩ : Fin (bfCodeLen 3)) =
          ⟨q2, by change q2 < 8; omega⟩ := by
        apply Fin.ext; dsimp [q3, q2]; omega
      rw [← hqEq]; exact hL3eq ▸ h3L.symm
  · unfold bfFold; dsimp only
    have h3L' : c3 ⟨q3, by change q3 < 8; omega⟩ = digestToGF L3 := h3L
    have h3R' : c3 ⟨q3 + bfCodeLen 4, by change q3 + 4 < 8; omega⟩ = digestToGF R3 := h3R
    change bfFoldPair 3 q3 (c3 ⟨q3, _⟩) (c3 ⟨q3 + bfCodeLen 4, _⟩) (digestToGF r4) = _
    rw [h3L', h3R']
    change gfToDigest (bfFoldPair 3 q3 (digestToGF L3) (digestToGF R3) (digestToGF r4)) = zeta' at hv4
    have h4eq := congrArg digestToGF hv4
    simpa only [digestToGF_gfToDigest] using h4eq

private lemma sc0_not_bad_of_noAlg {log : QueryLog} {L R y : Digest}
    {mask : Nat} {rt : Digest} {absorbed outs : List Digest}
    (hnoAlg : y ∉ algBadSet log (R ++ L))
    (hu : unwindLeft log 29 L = some (mask, rt, absorbed, outs))
    (hlen : absorbed.length = (capsOfMask mask).length + 1)
    {m0 : Fin 16 → GF256} (hdec : decodeMsg0 (extractCosetWord log 0 (by omega) rt) = some m0)
    {W0 : Fin 16 → GF256} {cl0 c00 : GF256}
    (hW : rdxWeight ((capsOfMask mask).zip ((absorbed.take (capsOfMask mask).length).map digestToGF))
          (digestToGF (outs.getD (capsOfMask mask).length 0)) = W0)
    (hCl : rdxTarget ((capsOfMask mask).zip ((absorbed.take (capsOfMask mask).length).map digestToGF))
          (digestToGF (outs.getD (capsOfMask mask).length 0)) = cl0)
    (hc0 : digestToGF (absorbed.getD (capsOfMask mask).length 0) = c00)
    (hne : innerProd m0 W0 ≠ cl0) :
    digestToGF y ∉ scBadChallenge 0 (by omega) m0 W0 cl0 c00 (digestToGF R) :=
  fun hbad => hnoAlg (mem_algBadSet_r1_sc hu hlen hdec hW hCl hc0 hne hbad)

set_option maxHeartbeats 800000 in
/-- **Mode 1 Deterministic Extraction Theorem (Canopy Sumcheck-VCR + BaseFold):**
Whenever `LogGood log`, `¬ HasBadQuery log`, `positions.Nonempty`, and
`verifyUpperMode1 (cOfLog log) rt positions pf` holds with all queries in `log`:
there exists `m : Fin 16 → GF256` within Hamming distance `≤ 16` of `extractCosetWord log 0 _ rt`
that agrees with EVERY opened cap root in `(touchedCaps positions).zip (pf.capRoots.map digestToGF)`. -/
theorem extract_mode1_of_good_log {log : QueryLog} (hg : LogGood log) (hnbq : ¬ HasBadQuery log)
    {rt : Digest} {positions : Positions} (hne : positions.Nonempty) {pf : VCRUpperProof}
    (hver : verifyUpperMode1 (cOfLog log) rt positions pf)
    (hinLog : verifyUpperMode1InLog log rt positions pf) :
    ∃ m : Fin 16 → GF256,
      hammingDist (extractCosetWord log 0 (by omega) rt) (bfEncode 0 m) ≤ bfRadius 0 ∧
      ∀ p ∈ (touchedCaps positions).zip (pf.capRoots.map digestToGF), m p.1 = p.2 := by
  classical
  have hsg := logGood_structGood hg
  have hnc := logStructGood_noCollision hsg
  have hnd := logStructGood_nodup hsg
  have hnotags : ∀ p ∈ log, ¬ IsDomainTag p.2 := fun p hp => logStructGood_noDomainTag hsg hp
  set c := cOfLog log
  set mask := touchedMask positions
  set caps := touchedCaps positions
  set t := caps.length
  set tr := computeTranscript c rt mask pf
  have hmaskLt : mask < 65536 := CanopyROMTrace.touchedMask_lt positions
  have hcapsEq : capsOfMask mask = caps := capsOfMask_touchedMask positions
  have htLe : t ≤ 16 := by change caps.length ≤ 16; rw [← hcapsEq]; exact capsOfMask_length_le mask
  have htPos : 1 ≤ t := by
    rcases hne with ⟨pos, hpos⟩
    have hmem : (⟨pos.val / 2 ^ vcrBottomDepth, by
        have := pos.isLt; unfold LENGTH LOG_LENGTH vcrBottomDepth at *; omega⟩ : Fin 16) ∈ caps := by
      unfold caps touchedCaps
      rw [List.mem_filter]
      exact ⟨List.mem_finRange _, decide_eq_true ⟨pos, hpos, rfl⟩⟩
    exact List.length_pos_of_mem hmem
  rcases hver with ⟨hcapLen, hfinalCheck, hqueriesVer⟩
  have hcapLenT : pf.capRoots.length = t := hcapLen
  have hcapLe : pf.capRoots.length ≤ 16 := hcapLenT ▸ htLe
  rcases hinLog with ⟨hInitIn, hCapsIn, hC00In, hC02In, hRt1In, hC10In, hC12In, hRt2In,
    hC20In, hC22In, hRt3In, hC30In, hC32In, hZetaIn, hSeedsIn, hQueriesIn⟩
  have memOfIn : ∀ inp, logCache log inp ≠ none → (inp, c inp) ∈ log := fun inp h => by
    rcases Option.ne_none_iff_exists'.mp h with ⟨y0, hs⟩
    let y : Digest := y0
    have hs' : logCache log inp = some y := hs
    have hy : c inp = y := cOfLog_eq_of_logCache_eq_some hs'
    rw [hy]; exact mem_of_logCache_eq_some hs'
  -- Step 1: Unwind the entire transcript chain in `log`.
  set stInit := combine c (fsInitTag mask) rt
  have hInitMem : (rt ++ fsInitTag mask, stInit) ∈ log := memOfIn _ hInitIn
  have huInit : unwindLeft log 1 stInit = some (mask, rt, [], [stInit]) :=
    unwindLeft_init hsg hmaskLt hInitMem
  obtain ⟨capOuts, hcapOutsLen, huGamma⟩ := unwindLeft_foldl hsg pf.capRoots 1 stInit mask rt [] [stInit]
    hnotags ⟨_, hInitMem⟩ huInit hCapsIn
  have hGammaEq : pf.capRoots.foldl (combine c) stInit = tr.gamma := rfl
  rw [hGammaEq, List.nil_append] at huGamma
  set gOuts := stInit :: capOuts
  have hgOutsLen : gOuts.length = t + 1 := by simp [gOuts, hcapOutsLen, hcapLenT]
  have hgOutsLast : gOuts.getD t 0 = tr.gamma := by
    have ⟨_, hlast⟩ := unwindLeft_outs_length huGamma
    change gOuts.getLast? = some tr.gamma at hlast
    rw [List.getD_eq_getElem?_getD]
    have hidx : gOuts.length - 1 = t := by omega
    have hgl : gOuts[gOuts.length - 1]? = gOuts.getLast? := (List.getLast?_eq_getElem? (l := gOuts)).symm
    rw [← hidx, hgl, hlast]; rfl
  have hGammaMem : ∃ x, (x, tr.gamma) ∈ log := by
    cases hfp : findPreimage log tr.gamma with
    | none =>
      have hfu : 1 + pf.capRoots.length = pf.capRoots.length + 1 := by omega
      rw [hfu] at huGamma
      conv at huGamma => lhs; unfold unwindLeft
      rw [hfp] at huGamma; cases huGamma
    | some lr => exact ⟨lr.2 ++ lr.1, findPreimage_mem_log hfp⟩
  have hStep : ∀ {fuel u R} {abs outs},
      unwindLeft log fuel u = some (mask, rt, abs, outs) →
      (∃ x, (x, u) ∈ log) →
      logCache log (R ++ u) ≠ none →
      unwindLeft log (fuel + 1) (combine c u R) =
        some (mask, rt, abs ++ [R], outs ++ [combine c u R]) ∧
      (∃ x, (x, combine c u R) ∈ log) := by
    intro fuel u R abs outs hu ⟨xu, hxu⟩ hR
    have hmem := memOfIn (R ++ u) hR
    exact ⟨unwindLeft_step hsg hmem (hnotags _ hxu) hu, ⟨R ++ u, hmem⟩⟩
  set mid0 := combine c tr.gamma pf.c00
  have hr1Def : combine c mid0 pf.c02 = tr.r1 := rfl
  have hst1Def : combine c tr.r1 pf.rt1 = tr.st1 := rfl
  set mid1 := combine c tr.st1 pf.c10
  have hr2Def : combine c mid1 pf.c12 = tr.r2 := rfl
  have hst2Def : combine c tr.r2 pf.rt2 = tr.st2 := rfl
  set mid2 := combine c tr.st2 pf.c20
  have hr3Def : combine c mid2 pf.c22 = tr.r3 := rfl
  have hst3Def : combine c tr.r3 pf.rt3 = tr.st3 := rfl
  set mid3 := combine c tr.st3 pf.c30
  have hr4Def : combine c mid3 pf.c32 = tr.r4 := rfl
  have htrFDef : combine c tr.r4 pf.zeta' = tr.trFinal := rfl
  have ⟨huMid0, hMid0Mem⟩ := hStep huGamma hGammaMem hC00In
  have ⟨huR1, hR1Mem⟩ := hStep huMid0 hMid0Mem hC02In
  rw [hr1Def] at huR1 hR1Mem
  have ⟨huSt1, hSt1Mem⟩ := hStep huR1 hR1Mem hRt1In
  rw [hst1Def] at huSt1 hSt1Mem
  have ⟨huMid1, hMid1Mem⟩ := hStep huSt1 hSt1Mem hC10In
  have ⟨huR2, hR2Mem⟩ := hStep huMid1 hMid1Mem hC12In
  rw [hr2Def] at huR2 hR2Mem
  have ⟨huSt2, hSt2Mem⟩ := hStep huR2 hR2Mem hRt2In
  rw [hst2Def] at huSt2 hSt2Mem
  have ⟨huMid2, hMid2Mem⟩ := hStep huSt2 hSt2Mem hC20In
  have ⟨huR3, hR3Mem⟩ := hStep huMid2 hMid2Mem hC22In
  rw [hr3Def] at huR3 hR3Mem
  have ⟨huSt3, hSt3Mem⟩ := hStep huR3 hR3Mem hRt3In
  rw [hst3Def] at huSt3 hSt3Mem
  have ⟨huMid3, hMid3Mem⟩ := hStep huSt3 hSt3Mem hC30In
  have ⟨huR4, hR4Mem⟩ := hStep huMid3 hMid3Mem hC32In
  rw [hr4Def] at huR4 hR4Mem
  have ⟨huTrFinal, hTrFinalMem⟩ := hStep huR4 hR4Mem hZetaIn
  rw [htrFDef] at huTrFinal hTrFinalMem
  -- Normalize the appended lists once so every `.getD` is a 1-line `getD_append_offset`.
  have huMid0' : unwindLeft log (1 + pf.capRoots.length + 1) mid0 =
      some (mask, rt, pf.capRoots ++ [pf.c00], gOuts ++ [mid0]) := huMid0
  have huMid1' : unwindLeft log (1 + pf.capRoots.length + 4) mid1 =
      some (mask, rt, pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10],
        gOuts ++ [mid0, tr.r1, tr.st1, mid1]) := by
    have h4 : 1 + pf.capRoots.length + 1 + 1 + 1 + 1 = 1 + pf.capRoots.length + 4 := by omega
    rw [h4] at huMid1
    simpa only [gOuts, mid0, mid1, List.append_assoc, List.cons_append, List.nil_append] using huMid1
  have huMid2' : unwindLeft log (1 + pf.capRoots.length + 7) mid2 =
      some (mask, rt, pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20],
        gOuts ++ [mid0, tr.r1, tr.st1, mid1, tr.r2, tr.st2, mid2]) := by
    have h7 : 1 + pf.capRoots.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 1 + pf.capRoots.length + 7 := by omega
    rw [h7] at huMid2
    simpa only [gOuts, mid0, mid1, mid2, List.append_assoc, List.cons_append, List.nil_append] using huMid2
  have huMid3' : unwindLeft log (1 + pf.capRoots.length + 10) mid3 =
      some (mask, rt,
        pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20, pf.c22, pf.rt3, pf.c30],
        gOuts ++ [mid0, tr.r1, tr.st1, mid1, tr.r2, tr.st2, mid2, tr.r3, tr.st3, mid3]) := by
    have h10 : 1 + pf.capRoots.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 1 + pf.capRoots.length + 10 := by omega
    rw [h10] at huMid3
    simpa only [gOuts, mid0, mid1, mid2, mid3, List.append_assoc, List.cons_append, List.nil_append] using huMid3
  have huTr30 : unwindLeft log 30 tr.trFinal =
      some (mask, rt,
        pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2,
          pf.c20, pf.c22, pf.rt3, pf.c30, pf.c32, pf.zeta'],
        gOuts ++ [mid0, tr.r1, tr.st1, mid1, tr.r2, tr.st2,
          mid2, tr.r3, tr.st3, mid3, tr.r4, tr.trFinal]) := by
    have hfuelLe : 1 + pf.capRoots.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ 30 := by omega
    simpa only [gOuts, mid0, mid1, mid2, mid3, List.append_assoc, List.cons_append, List.nil_append] using
      unwindLeft_mono hfuelLe huTrFinal
  -- Step 2: Check `trPassingSet log tr.trFinal = some S` and `24 < S.card`.
  set c0 := extractCosetWord log 0 (by omega) rt
  set c1 := extractCosetWord log 1 (by omega) pf.rt1
  set c2 := extractCosetWord log 2 (by omega) pf.rt2
  set c3 := extractCosetWord log 3 (by omega) pf.rt3
  set S : Finset (Fin 32) := Finset.univ.filter fun q : Fin 32 =>
    bfQueryPasses c0 c1 c2 c3 (digestToGF pf.zeta')
      (digestToGF tr.r1) (digestToGF tr.r2) (digestToGF tr.r3) (digestToGF tr.r4) q
  have htrPass : trPassingSet log tr.trFinal = some S := by
    unfold trPassingSet
    rw [huTr30]
    dsimp only
    have hlen : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2,
        pf.c20, pf.c22, pf.rt3, pf.c30, pf.c32, pf.zeta']).length = (capsOfMask mask).length + 12 := by
      simp [hcapLen, hcapsEq, caps]
    rw [ite_eq_left hlen]
    have htEq : (capsOfMask mask).length = pf.capRoots.length := by rw [hcapsEq, ← hcapLen]
    have hgt : ∀ k, (gOuts ++ [mid0, tr.r1, tr.st1, mid1, tr.r2, tr.st2,
        mid2, tr.r3, tr.st3, mid3, tr.r4, tr.trFinal]).getD ((capsOfMask mask).length + (k + 1)) 0 =
        ([mid0, tr.r1, tr.st1, mid1, tr.r2, tr.st2,
        mid2, tr.r3, tr.st3, mid3, tr.r4, tr.trFinal]).getD k 0 := by
      intro k
      have hidx : (capsOfMask mask).length + (k + 1) = gOuts.length + k := by
        rw [hcapsEq, hgOutsLen]; omega
      rw [hidx, getD_append_offset]
    simp only [htEq, getD_append_offset]
    have hr1 := hgt 1; have hr2 := hgt 4; have hr3 := hgt 7; have hr4 := hgt 10
    rw [htEq] at hr1 hr2 hr3 hr4
    simp only [hr1, hr2, hr3, hr4]
    rfl
  have hallInS : ∀ idx : Fin vcrNumQueries, extractQueryIndex tr.seeds idx ∈ S := fun idx => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact bfQueryPasses_of_verifyQuery hnc hnd rt pf.rt1 pf.rt2 pf.rt3 pf.zeta'
      tr.r1 tr.r2 tr.r3 tr.r4 (extractQueryIndex tr.seeds idx) (pf.queries idx)
      (hqueriesVer idx) (hQueriesIn idx)
  have hScard : 24 < S.card := by
    by_contra hle
    push Not at hle
    apply hnbq
    rcases hTrFinalMem with ⟨xtr, hxtr⟩
    refine ⟨tr.trFinal, ?_, S, htrPass, hle, fun m => ?_⟩
    · unfold outputsFinset; rw [List.mem_toFinset]; exact List.mem_map_of_mem hxtr
    · rcases Option.ne_none_iff_exists'.mp (hSeedsIn m) with ⟨seed0, hs⟩
      let seed : Digest := seed0
      have hs' : logCache log (seedQuery m.val tr.trFinal) = some seed := hs
      have hseedEq : tr.seeds m = seed := cOfLog_eq_of_logCache_eq_some hs'
      refine ⟨seed, hs', fun s => ?_⟩
      let idx : Fin vcrNumQueries := ⟨m.val * vcrSlicesPerSeed + s.val, by
        have hm := m.isLt; have hs'' := s.isLt
        unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed at *; omega⟩
      have hslice := hallInS idx
      rw [extractQueryIndex_eq_slice] at hslice
      have hdiv : idx.val / vcrSlicesPerSeed = m.val := by
        dsimp [idx]; have hs'' := s.isLt; unfold vcrSlicesPerSeed at *; omega
      have hmod : idx.val % vcrSlicesPerSeed = s.val := by
        dsimp [idx]; have hs'' := s.isLt; unfold vcrSlicesPerSeed at *; omega
      have hmEq : (⟨idx.val / vcrSlicesPerSeed, by
          have := idx.isLt; unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed at *; omega⟩ : Fin vcrNumSeeds) = m :=
        Fin.ext hdiv
      have hsEq : (⟨idx.val % vcrSlicesPerSeed, Nat.mod_lt _ (by decide)⟩ : Fin vcrSlicesPerSeed) = s :=
        Fin.ext hmod
      have hEqSlice : extractSeedSlice (tr.seeds m) s =
          extractSeedSlice (tr.seeds ⟨idx.val / vcrSlicesPerSeed, by
            have := idx.isLt; unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed at *; omega⟩)
            ⟨idx.val % vcrSlicesPerSeed, Nat.mod_lt _ (by decide)⟩ := by
        rw [hmEq, hsEq]
      rw [← hseedEq, hEqSlice]
      exact hslice
  -- Step 3: Split `log` at `r1, r2, r3, r4` and extract `bfBadChallenge` avoidance.
  have hmemR1 : (pf.c02 ++ mid0, tr.r1) ∈ log := memOfIn _ hC02In
  have hmemR2 : (pf.c12 ++ mid1, tr.r2) ∈ log := memOfIn _ hC12In
  have hmemR3 : (pf.c22 ++ mid2, tr.r3) ∈ log := memOfIn _ hC22In
  have hmemR4 : (pf.c32 ++ mid3, tr.r4) ∈ log := memOfIn _ hC32In
  obtain ⟨pref1, hnoAlg1, huPref1, hc0_1, _⟩ :=
    split_challenge_of_logGood hg (show 1 + pf.capRoots.length + 1 ≤ 29 by omega) hmemR1 huMid0'
  obtain ⟨pref2, hnoAlg2, huPref2, hc0_2, habs2⟩ :=
    split_challenge_of_logGood hg (show 1 + pf.capRoots.length + 4 ≤ 29 by omega) hmemR2 huMid1'
  obtain ⟨pref3, hnoAlg3, huPref3, hc0_3, habs3⟩ :=
    split_challenge_of_logGood hg (show 1 + pf.capRoots.length + 7 ≤ 29 by omega) hmemR3 huMid2'
  obtain ⟨pref4, hnoAlg4, huPref4, hc0_4, habs4⟩ :=
    split_challenge_of_logGood hg (show 1 + pf.capRoots.length + 10 ≤ 29 by omega) hmemR4 huMid3'
  have htEq : (capsOfMask mask).length = pf.capRoots.length := by rw [hcapsEq, ← hcapLen]
  have hnotBF0 : digestToGF tr.r1 ∉ bfBadChallenge 0 (by omega) c0 := fun hbad =>
    hnoAlg1 (mem_algBadSet_r1_bf huPref1 (by simp [htEq]) (by rw [hc0_1]; exact hbad))
  have hnotBF1 : digestToGF tr.r2 ∉ bfBadChallenge 1 (by omega) c1 := by
    intro hbad
    have hrt1 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10]).getD ((capsOfMask mask).length + 2) 0 = pf.rt1 := by
      rw [htEq, getD_append_offset]; rfl
    exact hnoAlg2 (mem_algBadSet_r2_bf huPref2 (by simp [htEq])
      (by rw [hrt1, habs2 pf.rt1 (by simp) 1 (by omega)]; exact hbad))
  have hnotBF2 : digestToGF tr.r3 ∉ bfBadChallenge 2 (by omega) c2 := by
    intro hbad
    have hrt2 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20]).getD ((capsOfMask mask).length + 5) 0 = pf.rt2 := by
      rw [htEq, getD_append_offset]; rfl
    exact hnoAlg3 (mem_algBadSet_r3_bf huPref3 (by simp [htEq])
      (by rw [hrt2, habs3 pf.rt2 (by simp) 2 (by omega)]; exact hbad))
  have hnotBF3 : digestToGF tr.r4 ∉ bfBadChallenge 3 (by omega) c3 := by
    intro hbad
    have hrt3 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20, pf.c22, pf.rt3, pf.c30]).getD ((capsOfMask mask).length + 8) 0 = pf.rt3 := by
      rw [htEq, getD_append_offset]; rfl
    exact hnoAlg4 (mem_algBadSet_r4_bf huPref4 (by simp [htEq])
      (by rw [hrt3, habs4 pf.rt3 (by simp) 3 (by omega)]; exact hbad))
  -- Step 4: Apply `basefold_query_soundness` → unique `m`.
  obtain ⟨m, hmClose, hmFold⟩ := basefold_query_soundness c0 c1 c2 c3 (digestToGF pf.zeta')
    (digestToGF tr.r1) (digestToGF tr.r2) (digestToGF tr.r3) (digestToGF tr.r4)
    hnotBF0 hnotBF1 hnotBF2 hnotBF3 hScard
  refine ⟨m, hmClose, ?_⟩
  have hdec0 : decodeMsg0 c0 = some m := decodeMsg0_eq_some hmClose
  -- Step 5: Apply `sc_rbr_soundness`.
  set claims := caps.zip (pf.capRoots.map digestToGF)
  set W0 := rdxWeight claims (digestToGF tr.gamma)
  set claim0 := rdxTarget claims (digestToGF tr.gamma)
  have htake : ∀ l : List Digest, (pf.capRoots ++ l).take (capsOfMask mask).length = pf.capRoots := by
    intro l; rw [htEq, List.take_left]
  have hgetG : ∀ l : List Digest, (gOuts ++ l).getD (capsOfMask mask).length 0 = tr.gamma := by
    intro l
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hcapsEq]; omega)]
    rw [← List.getD_eq_getElem?_getD, hcapsEq]
    exact hgOutsLast
  have hgetOut : ∀ (l : List Digest) (k : Nat),
      (gOuts ++ l).getD ((capsOfMask mask).length + (k + 1)) 0 = l.getD k 0 := by
    intro l k
    have hidx : (capsOfMask mask).length + (k + 1) = gOuts.length + k := by
      rw [hcapsEq, hgOutsLen]; omega
    rw [hidx, getD_append_offset]
  have hsc0 : innerProd m W0 ≠ claim0 →
      digestToGF tr.r1 ∉ scBadChallenge 0 (by omega) m W0 claim0 (digestToGF pf.c00) (digestToGF pf.c02) := by
    intro hne0
    have ha0 : (pf.capRoots ++ [pf.c00]).getD (capsOfMask mask).length 0 = pf.c00 := by
      rw [htEq, ← Nat.add_zero pf.capRoots.length, getD_append_offset]; rfl
    exact sc0_not_bad_of_noAlg hnoAlg1 huPref1 (by simp [htEq]) (by rw [hc0_1]; exact hdec0)
      (by rw [htake, hgetG, hcapsEq]) (by rw [htake, hgetG, hcapsEq]) (congrArg digestToGF ha0) hne0
  have hsc1 :
      innerProd (bfFoldMsg 0 (by omega) m (digestToGF tr.r1))
        (bfFoldMsg 0 (by omega) W0 (digestToGF tr.r1)) ≠
      scEval claim0 (digestToGF pf.c00) (digestToGF pf.c02) (digestToGF tr.r1) →
      digestToGF tr.r2 ∉ scBadChallenge 1 (by omega)
        (bfFoldMsg 0 (by omega) m (digestToGF tr.r1))
        (bfFoldMsg 0 (by omega) W0 (digestToGF tr.r1))
        (scEval claim0 (digestToGF pf.c00) (digestToGF pf.c02) (digestToGF tr.r1))
        (digestToGF pf.c10) (digestToGF pf.c12) := by
    intro hne1 hbad
    have ho2 := hgetOut [mid0, tr.r1, tr.st1, mid1] 1
    have ha0 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10]).getD (capsOfMask mask).length 0 = pf.c00 := by
      rw [htEq, ← Nat.add_zero pf.capRoots.length, getD_append_offset]; rfl
    have ha1 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10]).getD ((capsOfMask mask).length + 1) 0 = pf.c02 := by
      rw [htEq, getD_append_offset]; rfl
    have ha3 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10]).getD ((capsOfMask mask).length + 3) 0 = pf.c10 := by
      rw [htEq, getD_append_offset]; rfl
    apply hnoAlg2
    refine mem_algBadSet_r2_sc huPref2 (by simp [htEq]) (by rw [hc0_2]; exact hdec0) ?_ ?_
    · dsimp only; rw [htake, hgetG, ho2, ha0, ha1, hcapsEq]; exact hne1
    · dsimp only; rw [htake, hgetG, ho2, ha0, ha1, ha3, hcapsEq]; exact hbad
  have hsc2 :
      let y1 := bfFoldMsg 0 (by omega) m (digestToGF tr.r1)
      let W1 := bfFoldMsg 0 (by omega) W0 (digestToGF tr.r1)
      let cl1 := scEval claim0 (digestToGF pf.c00) (digestToGF pf.c02) (digestToGF tr.r1)
      innerProd (bfFoldMsg 1 (by omega) y1 (digestToGF tr.r2))
        (bfFoldMsg 1 (by omega) W1 (digestToGF tr.r2)) ≠
      scEval cl1 (digestToGF pf.c10) (digestToGF pf.c12) (digestToGF tr.r2) →
      digestToGF tr.r3 ∉ scBadChallenge 2 (by omega)
        (bfFoldMsg 1 (by omega) y1 (digestToGF tr.r2))
        (bfFoldMsg 1 (by omega) W1 (digestToGF tr.r2))
        (scEval cl1 (digestToGF pf.c10) (digestToGF pf.c12) (digestToGF tr.r2))
        (digestToGF pf.c20) (digestToGF pf.c22) := by
    intro y1 W1 cl1 hne2 hbad
    have ho2 := hgetOut [mid0, tr.r1, tr.st1, mid1, tr.r2, tr.st2, mid2] 1
    have ho5 := hgetOut [mid0, tr.r1, tr.st1, mid1, tr.r2, tr.st2, mid2] 4
    have ha0 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20]).getD (capsOfMask mask).length 0 = pf.c00 := by
      rw [htEq, ← Nat.add_zero pf.capRoots.length, getD_append_offset]; rfl
    have ha1 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20]).getD ((capsOfMask mask).length + 1) 0 = pf.c02 := by
      rw [htEq, getD_append_offset]; rfl
    have ha3 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20]).getD ((capsOfMask mask).length + 3) 0 = pf.c10 := by
      rw [htEq, getD_append_offset]; rfl
    have ha4 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20]).getD ((capsOfMask mask).length + 4) 0 = pf.c12 := by
      rw [htEq, getD_append_offset]; rfl
    have ha6 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20]).getD ((capsOfMask mask).length + 6) 0 = pf.c20 := by
      rw [htEq, getD_append_offset]; rfl
    apply hnoAlg3
    refine mem_algBadSet_r3_sc huPref3 (by simp [htEq]) (by rw [hc0_3]; exact hdec0) ?_ ?_
    · dsimp only; rw [htake, hgetG, ho2, ho5, ha0, ha1, ha3, ha4, hcapsEq]; exact hne2
    · dsimp only; rw [htake, hgetG, ho2, ho5, ha0, ha1, ha3, ha4, ha6, hcapsEq]; exact hbad
  have hsc3 :
      let y1 := bfFoldMsg 0 (by omega) m (digestToGF tr.r1)
      let W1 := bfFoldMsg 0 (by omega) W0 (digestToGF tr.r1)
      let cl1 := scEval claim0 (digestToGF pf.c00) (digestToGF pf.c02) (digestToGF tr.r1)
      let y2 := bfFoldMsg 1 (by omega) y1 (digestToGF tr.r2)
      let W2 := bfFoldMsg 1 (by omega) W1 (digestToGF tr.r2)
      let cl2 := scEval cl1 (digestToGF pf.c10) (digestToGF pf.c12) (digestToGF tr.r2)
      innerProd (bfFoldMsg 2 (by omega) y2 (digestToGF tr.r3))
        (bfFoldMsg 2 (by omega) W2 (digestToGF tr.r3)) ≠
      scEval cl2 (digestToGF pf.c20) (digestToGF pf.c22) (digestToGF tr.r3) →
      digestToGF tr.r4 ∉ scBadChallenge 3 (by omega)
        (bfFoldMsg 2 (by omega) y2 (digestToGF tr.r3))
        (bfFoldMsg 2 (by omega) W2 (digestToGF tr.r3))
        (scEval cl2 (digestToGF pf.c20) (digestToGF pf.c22) (digestToGF tr.r3))
        (digestToGF pf.c30) (digestToGF pf.c32) := by
    intro y1 W1 cl1 y2 W2 cl2 hne3 hbad
    have ho2 := hgetOut [mid0, tr.r1, tr.st1, mid1, tr.r2, tr.st2, mid2, tr.r3, tr.st3, mid3] 1
    have ho5 := hgetOut [mid0, tr.r1, tr.st1, mid1, tr.r2, tr.st2, mid2, tr.r3, tr.st3, mid3] 4
    have ho8 := hgetOut [mid0, tr.r1, tr.st1, mid1, tr.r2, tr.st2, mid2, tr.r3, tr.st3, mid3] 7
    have ha0 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20, pf.c22, pf.rt3, pf.c30]).getD (capsOfMask mask).length 0 = pf.c00 := by
      rw [htEq, ← Nat.add_zero pf.capRoots.length, getD_append_offset]; rfl
    have ha1 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20, pf.c22, pf.rt3, pf.c30]).getD ((capsOfMask mask).length + 1) 0 = pf.c02 := by
      rw [htEq, getD_append_offset]; rfl
    have ha3 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20, pf.c22, pf.rt3, pf.c30]).getD ((capsOfMask mask).length + 3) 0 = pf.c10 := by
      rw [htEq, getD_append_offset]; rfl
    have ha4 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20, pf.c22, pf.rt3, pf.c30]).getD ((capsOfMask mask).length + 4) 0 = pf.c12 := by
      rw [htEq, getD_append_offset]; rfl
    have ha6 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20, pf.c22, pf.rt3, pf.c30]).getD ((capsOfMask mask).length + 6) 0 = pf.c20 := by
      rw [htEq, getD_append_offset]; rfl
    have ha7 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20, pf.c22, pf.rt3, pf.c30]).getD ((capsOfMask mask).length + 7) 0 = pf.c22 := by
      rw [htEq, getD_append_offset]; rfl
    have ha9 : (pf.capRoots ++ [pf.c00, pf.c02, pf.rt1, pf.c10, pf.c12, pf.rt2, pf.c20, pf.c22, pf.rt3, pf.c30]).getD ((capsOfMask mask).length + 9) 0 = pf.c30 := by
      rw [htEq, getD_append_offset]; rfl
    apply hnoAlg4
    refine mem_algBadSet_r4_sc huPref4 (by simp [htEq]) (by rw [hc0_4]; exact hdec0) ?_ ?_
    · dsimp only; rw [htake, hgetG, ho2, ho5, ho8, ha0, ha1, ha3, ha4, ha6, ha7, hcapsEq]; exact hne3
    · dsimp only; rw [htake, hgetG, ho2, ho5, ho8, ha0, ha1, ha3, ha4, ha6, ha7, ha9, hcapsEq]; exact hbad
  have hInnerEq : innerProd m W0 = claim0 := by
    have hstep : ∀ (j : Nat) (hj : j < 4) (yj Wj : Fin (bfMsgLen j) → GF256)
        (cj cj0 cj2 rj : GF256),
        (innerProd yj Wj ≠ cj → rj ∉ scBadChallenge j hj yj Wj cj cj0 cj2) →
        innerProd (bfFoldMsg j hj yj rj) (bfFoldMsg j hj Wj rj) = scEval cj cj0 cj2 rj →
        innerProd yj Wj = cj := by
      intro j hj yj Wj cj cj0 cj2 rj hgood heq
      by_contra hne
      apply hgood hne
      unfold scBadChallenge
      rw [ite_eq_right (Ne.symm hne)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ rj, heq.symm⟩
    let y1 := bfFoldMsg 0 (by omega) m (digestToGF tr.r1)
    let W1 := bfFoldMsg 0 (by omega) W0 (digestToGF tr.r1)
    let cl1 := scEval claim0 (digestToGF pf.c00) (digestToGF pf.c02) (digestToGF tr.r1)
    let y2 := bfFoldMsg 1 (by omega) y1 (digestToGF tr.r2)
    let W2 := bfFoldMsg 1 (by omega) W1 (digestToGF tr.r2)
    let cl2 := scEval cl1 (digestToGF pf.c10) (digestToGF pf.c12) (digestToGF tr.r2)
    let y3 := bfFoldMsg 2 (by omega) y2 (digestToGF tr.r3)
    let W3 := bfFoldMsg 2 (by omega) W2 (digestToGF tr.r3)
    let cl3 := scEval cl2 (digestToGF pf.c20) (digestToGF pf.c22) (digestToGF tr.r3)
    let y4 := bfFoldMsg 3 (by omega) y3 (digestToGF tr.r4)
    let W4 := bfFoldMsg 3 (by omega) W3 (digestToGF tr.r4)
    let cl4 := scEval cl3 (digestToGF pf.c30) (digestToGF pf.c32) (digestToGF tr.r4)
    have h4 : innerProd y4 W4 = cl4 := by
      unfold innerProd
      have hsum : ∑ b : Fin (bfMsgLen 4), y4 b * W4 b = y4 ⟨0, by decide⟩ * W4 ⟨0, by decide⟩ :=
        Fin.sum_univ_one (fun b : Fin 1 => y4 b * W4 b)
      rw [hsum]
      change bfFold4Msg m (digestToGF tr.r1) (digestToGF tr.r2) (digestToGF tr.r3) (digestToGF tr.r4) *
        bfFold4Msg W0 (digestToGF tr.r1) (digestToGF tr.r2) (digestToGF tr.r3) (digestToGF tr.r4) = cl4
      rw [hmFold]; exact hfinalCheck
    have h3 : innerProd y3 W3 = cl3 := hstep 3 (by omega) y3 W3 cl3 (digestToGF pf.c30) (digestToGF pf.c32) (digestToGF tr.r4) hsc3 h4
    have h2 : innerProd y2 W2 = cl2 := hstep 2 (by omega) y2 W2 cl2 (digestToGF pf.c20) (digestToGF pf.c22) (digestToGF tr.r3) hsc2 h3
    have h1 : innerProd y1 W1 = cl1 := hstep 1 (by omega) y1 W1 cl1 (digestToGF pf.c10) (digestToGF pf.c12) (digestToGF tr.r2) hsc1 h2
    exact hstep 0 (by omega) m W0 claim0 (digestToGF pf.c00) (digestToGF pf.c02) (digestToGF tr.r1) hsc0 h1
  -- Step 6: Rdx soundness at the `gamma` creation step.
  by_contra hnotAll
  push Not at hnotAll
  have hcrNe : pf.capRoots ≠ [] := by intro h; simp [h] at hcapLenT; omega
  set initCaps := pf.capRoots.dropLast
  set lastCap := pf.capRoots.getLast hcrNe
  have hcrSplit : pf.capRoots = initCaps ++ [lastCap] := (List.dropLast_append_getLast hcrNe).symm
  set prevGamma := initCaps.foldl (combine c) stInit
  have hfoldSplit : foldlInLog log stInit initCaps ∧ logCache log (lastCap ++ prevGamma) ≠ none := by
    have haux : ∀ (l : List Digest) (last : Digest) (st : Digest),
        foldlInLog log st (l ++ [last]) →
        foldlInLog log st l ∧ logCache log (last ++ l.foldl (combine c) st) ≠ none := by
      intro l
      induction l with
      | nil => intro last st ⟨h1, _⟩; exact ⟨trivial, h1⟩
      | cons hd tl ih =>
        intro last st ⟨h1, h2⟩
        have ⟨h2a, h2b⟩ := ih last (c (hd ++ st)) h2
        exact ⟨⟨h1, h2a⟩, h2b⟩
    rw [hcrSplit] at hCapsIn
    exact haux initCaps lastCap stInit hCapsIn
  have hGammaEqLast : combine c prevGamma lastCap = tr.gamma := by
    change pf.capRoots.foldl (combine c) stInit = tr.gamma at hGammaEq
    rw [hcrSplit, List.foldl_append] at hGammaEq
    simpa [prevGamma] using hGammaEq
  have hmemGamma : (lastCap ++ prevGamma, tr.gamma) ∈ log := by
    rw [← hGammaEqLast]; exact memOfIn _ hfoldSplit.2
  obtain ⟨_, _, huPrevGamma⟩ := unwindLeft_foldl hsg initCaps 1 stInit mask rt [] [stInit]
    hnotags ⟨_, hInitMem⟩ huInit hfoldSplit.1
  rw [List.nil_append] at huPrevGamma
  have hinitLen : initCaps.length + 1 = t := by
    have := congrArg List.length hcrSplit
    simp only [List.length_append, List.length_singleton] at this
    omega
  obtain ⟨prefG, hnoAlgG, huPrefG, hc0_G, _⟩ :=
    split_challenge_of_logGood hg (show 1 + initCaps.length ≤ 29 by have := capsOfMask_length_le mask; rw [hcapsEq] at this; omega) hmemGamma huPrevGamma
  apply hnoAlgG
  refine mem_algBadSet_gamma huPrefG (by rw [hcapsEq]; exact hinitLen) (by rw [hc0_G]; exact hdec0) ?_ ?_
  · rw [← hcrSplit, hcapsEq]; exact hnotAll
  · rw [← hcrSplit, hcapsEq]
    unfold rdxBadSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hInnerEq

end CommitGolfCandidate.CanopyROMSoundness
