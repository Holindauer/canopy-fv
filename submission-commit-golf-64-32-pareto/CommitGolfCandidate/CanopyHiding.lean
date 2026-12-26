import CommitGolfCandidate.CanopyHonest
import CommitGolfCandidate.HidingHeapQueries
import Mathlib.Data.Fintype.EquivFin
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! # Canopy Phase 2 Statistical Hiding (`submission_hiding`)

Proves Field 9 of `CommitGolf.Certificate`: statistical hiding of the actual RISC-V
Canopy Phase 2 commitment and opening images at the contract's `HIDING_ERROR` bound,
covering the full two-stage oracle-adaptive game and all opening sizes (empty, Mode 0,
and Mode 1 Sumcheck-VCR + BaseFold).
-/

namespace CommitGolfCandidate.CanopyHiding

local instance canopyHidingDiscreteSpace {α : Type} : MeasurableSpace α := ⊤

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec OracleComp.DeferredSampling
open CommitGolfCandidate
open CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.CanopySumcheck
open CommitGolfCandidate.CanopyHonest
open CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.OpeningExec
open CommitGolfCandidate.CheckSlices
open CommitGolfCandidate.CheckExec

/-! ## 1. Little-Endian Byte Serialization & Slot Equivalence -/

/-- Extract the `j`-th little-endian byte of a 256-bit digest. -/
def digestByte (d : Digest) (j : Nat) : BitVec 8 :=
  d.extractLsb' (8 * j) 8

private lemma proofDigest_sum_lt (proof : Proof) (off : Nat) :
    ∑ j ∈ Finset.range 32, (proof[off + j]?.getD 0).toNat * 2 ^ (8 * j) < 2 ^ 256 := by
  have haux : ∀ k, ∑ j ∈ Finset.range k, (proof[off + j]?.getD 0).toNat * 2 ^ (8 * j) < 2 ^ (8 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.mul_succ, Nat.pow_add]
      have hb : (proof[off + n]?.getD 0).toNat ≤ 255 := by
        have := (proof[off + n]?.getD 0).isLt; omega
      have hterm := Nat.mul_le_mul_right (2 ^ (8 * n)) hb
      have h256 : 2 ^ 8 = 256 := rfl
      rw [h256]; omega
  exact haux 32

private lemma proofDigest_sum_split (proof : Proof) (off j : Nat) (hj : j < 32) :
    ∑ k ∈ Finset.range 32, (proof[off + k]?.getD 0).toNat * 2 ^ (8 * k) =
      (∑ k ∈ Finset.range j, (proof[off + k]?.getD 0).toNat * 2 ^ (8 * k)) +
      2 ^ (8 * j) * ((proof[off + j]?.getD 0).toNat +
        2 ^ 8 * ∑ k ∈ Finset.range (31 - j),
          (proof[off + (j + 1 + k)]?.getD 0).toNat * 2 ^ (8 * k)) := by
  have hsplit : 32 = j + (1 + (31 - j)) := by omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one, Nat.add_zero]
  have h1 : (proof[off + j]?.getD 0).toNat * 2 ^ (8 * j) =
      2 ^ (8 * j) * (proof[off + j]?.getD 0).toNat := Nat.mul_comm _ _
  have h2 : ∑ x ∈ Finset.range (31 - j), (proof[off + (j + (1 + x))]?.getD 0).toNat * 2 ^ (8 * (j + (1 + x))) =
      2 ^ (8 * j) * (2 ^ 8 * ∑ k ∈ Finset.range (31 - j),
        (proof[off + (j + 1 + k)]?.getD 0).toNat * 2 ^ (8 * k)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hidx : off + (j + (1 + k)) = off + (j + 1 + k) := by omega
    rw [hidx, show 8 * (j + (1 + k)) = 8 * j + (8 + 8 * k) by omega, Nat.pow_add, Nat.pow_add]
    ring
  rw [h1, h2, ← Nat.mul_add]

private lemma proof_getElem_eq_digestByte (proof : Proof) (off j : Nat)
    (hj : j < 32) (hlt : off + j < proof.length) :
    proof[off + j]'hlt = digestByte (proofDigest proof off) j := by
  have hlo : ∑ k ∈ Finset.range j, (proof[off + k]?.getD 0).toNat * 2 ^ (8 * k) < 2 ^ (8 * j) := by
    have haux : ∀ m, ∑ k ∈ Finset.range m, (proof[off + k]?.getD 0).toNat * 2 ^ (8 * k) < 2 ^ (8 * m) := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.mul_succ, Nat.pow_add]
        have hb : (proof[off + n]?.getD 0).toNat ≤ 255 := by
          have := (proof[off + n]?.getD 0).isLt; omega
        have hterm := Nat.mul_le_mul_right (2 ^ (8 * n)) hb
        have h256 : 2 ^ 8 = 256 := rfl
        rw [h256]; omega
    exact haux j
  have hlt256 := proofDigest_sum_lt proof off
  have hbyteLt : (proof[off + j]?.getD 0).toNat < 2 ^ 8 := (proof[off + j]?.getD 0).isLt
  have hget : proof[off + j]?.getD 0 = proof[off + j]'hlt := by
    rw [List.getElem?_eq_getElem hlt]; rfl
  apply BitVec.eq_of_toNat_eq
  unfold digestByte proofDigest
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256,
      proofDigest_sum_split proof off j hj, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbyteLt, hget]

/-- Two 32-byte-aligned proofs of length `32 * M` are equal if every 32-byte `proofDigest`
slot matches `slotFn`. -/
private lemma proof_eq_of_slots (proof : Proof) (M : Nat) (slotFn : Nat → Digest)
    (hlen : proof.length = 32 * M)
    (hslots : ∀ u < M, proofDigest proof (32 * u) = slotFn u) :
    proof = (List.range (32 * M)).map fun off => digestByte (slotFn (off / 32)) (off % 32) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro off h1 h2
    have hoff : off < 32 * M := by omega
    have hu : off / 32 < M := by omega
    have hmod : off % 32 < 32 := Nat.mod_lt off (by decide)
    have hdecomp : 32 * (off / 32) + off % 32 = off := by omega
    simp only [List.getElem_map, List.getElem_range]
    rw [← hslots (off / 32) hu]
    have hlt' : 32 * (off / 32) + off % 32 < proof.length := by omega
    have hget := proof_getElem_eq_digestByte proof (32 * (off / 32)) (off % 32) hmod hlt'
    have hidx : proof[off]'h1 = proof[32 * (off / 32) + off % 32]'hlt' := by
      congr 1; omega
    exact hidx.trans hget

/-! ## 2. Reference Phase 2 Transcript (`canopyRefProof` & `canopyRefTranscript`) -/

/-- Select the `r`-th 32-byte digest (`r < 19`) of a `BaseFoldQueryProof`. -/
def queryProofSlot (qp : BaseFoldQueryProof) (r : Nat) : Digest :=
  match r with
  | 0 => qp.L0
  | 1 => qp.R0
  | 2 => qp.sib0[0]?.getD 0
  | 3 => qp.sib0[1]?.getD 0
  | 4 => qp.sib0[2]?.getD 0
  | 5 => qp.sib0[3]?.getD 0
  | 6 => qp.sib0[4]?.getD 0
  | 7 => qp.coset1
  | 8 => qp.sib1[0]?.getD 0
  | 9 => qp.sib1[1]?.getD 0
  | 10 => qp.sib1[2]?.getD 0
  | 11 => qp.sib1[3]?.getD 0
  | 12 => qp.coset2
  | 13 => qp.sib2[0]?.getD 0
  | 14 => qp.sib2[1]?.getD 0
  | 15 => qp.sib2[2]?.getD 0
  | 16 => qp.coset3
  | 17 => qp.sib3[0]?.getD 0
  | _ => qp.sib3[1]?.getD 0

/-- Select the `u`-th 32-byte digest (`u < t + 6662`) of a `VCRUpperProof` with `t` cap roots. -/
def upperMode1Slot (t : Nat) (pf : VCRUpperProof) (u : Nat) : Digest :=
  if u < t then pf.capRoots[u]?.getD 0
  else if u < t + 12 then
    match u - t with
    | 0 => pf.c00 | 1 => pf.c02 | 2 => pf.rt1
    | 3 => pf.c10 | 4 => pf.c12 | 5 => pf.rt2
    | 6 => pf.c20 | 7 => pf.c22 | 8 => pf.rt3
    | 9 => pf.c30 | 10 => pf.c32 | _ => pf.zeta'
  else
    let q := (u - (t + 12)) / 19
    let r := (u - (t + 12)) % 19
    if hq : q < vcrNumQueries then queryProofSlot (pf.queries ⟨q, hq⟩) r else 0

/-- Select the `p`-th 32-byte digest (`p < 21`) of the `k`-th bottom opening record. -/
def bottomRecordSlot (heap : Nat → Digest) (salt : Index → Digest)
    (positions : Positions) (k p : Nat) : Digest :=
  if hk : k < positions.card then
    let idx : Index := (positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)
    if p = 0 then salt idx
    else heap (((LENGTH + idx.val) / 2 ^ (p - 1)) ^^^ 1)
  else 0

/-- Slot-indexed digest function for the Mode 0 proof (`16 + 21 * positions.card` slots). -/
def mode0ProofSlot (heap : Nat → Digest) (salt : Index → Digest)
    (positions : Positions) (u : Nat) : Digest :=
  if u < 16 then heap (16 + u)
  else bottomRecordSlot heap salt positions ((u - 16) / 21) ((u - 16) % 21)

/-- Slot-indexed digest function for the Mode 1 proof (`t + 6662 + 21 * positions.card` slots). -/
def mode1ProofSlot (pf : VCRUpperProof) (heap : Nat → Digest) (salt : Index → Digest)
    (positions : Positions) (u : Nat) : Digest :=
  let t := (touchedCaps positions).length
  if u < t + 6662 then upperMode1Slot t pf u
  else bottomRecordSlot heap salt positions ((u - (t + 6662)) / 21) ((u - (t + 6662)) % 21)

/-- Reference proof serialized from `(upperMode1Pf, heap, salt, positions)`. -/
def serializeCanopyProof (pf : VCRUpperProof) (heap : Nat → Digest) (salt : Index → Digest)
    (positions : Positions) : Proof :=
  if positions.card = 0 then []
  else if positions.card < canopyModeThreshold then
    (List.range (32 * (16 + 21 * positions.card))).map fun off =>
      digestByte (mode0ProofSlot heap salt positions (off / 32)) (off % 32)
  else
    let t := (touchedCaps positions).length
    (List.range (32 * (t + 6662 + 21 * positions.card))).map fun off =>
      digestByte (mode1ProofSlot pf heap salt positions (off / 32)) (off % 32)

/-- Complete mathematical Phase 2 Canopy transcript `(commitment, proof)` for a fixed oracle
compression function, message, salt vector, and opened position set. -/
noncomputable def canopyRefTranscript (compress : Compression) (message : Message)
    (salt : Index → Digest) (positions : Positions) : Commitment × Proof :=
  let heap := saltedHeap compress message salt
  let y : Fin 16 → GF256 := fun v => ⟨heap (16 + v.val)⟩
  let rt := cosetTreeRoot compress 0 (by decide) (bfEncode 0 y)
  let pf := proveUpperMode1 compress positions y
  (rt, serializeCanopyProof pf heap salt positions)

lemma bottomRecordSlot_salt_congr (heap : Nat → Digest) (s1 s2 : Index → Digest)
    (positions : Positions) (agree : ∀ i ∈ positions, s1 i = s2 i) (k p : Nat) :
    bottomRecordSlot heap s1 positions k p = bottomRecordSlot heap s2 positions k p := by
  unfold bottomRecordSlot
  split_ifs with hk hp
  · apply agree
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  · rfl
  · rfl

lemma serializeCanopyProof_salt_congr (pf : VCRUpperProof) (heap : Nat → Digest)
    (s1 s2 : Index → Digest) (positions : Positions) (agree : ∀ i ∈ positions, s1 i = s2 i) :
    serializeCanopyProof pf heap s1 positions = serializeCanopyProof pf heap s2 positions := by
  unfold serializeCanopyProof
  split_ifs with h0 hM0
  · rfl
  · apply List.map_congr_left; intro off _
    unfold mode0ProofSlot
    split_ifs
    · rfl
    · rw [bottomRecordSlot_salt_congr heap s1 s2 positions agree]
  · apply List.map_congr_left; intro off _
    unfold mode1ProofSlot
    dsimp only
    split_ifs
    · rfl
    · rw [bottomRecordSlot_salt_congr heap s1 s2 positions agree]

lemma serializeCanopyProof_hidden_salt (pf : VCRUpperProof) (heap : Nat → Digest)
    (salt : Index → Digest) (positions : Positions) (hidden : Index) (unopened : hidden ∉ positions)
    (fresh : Digest) :
    serializeCanopyProof pf heap (Function.update salt hidden fresh) positions =
      serializeCanopyProof pf heap salt positions := by
  apply serializeCanopyProof_salt_congr
  intro i hi
  exact Function.update_of_ne (fun h => unopened (by rw [← h]; exact hi)) _ _

/-! ## 3. Machine Refinement: Actual Commit + Opening = `canopyRefTranscript` -/

private lemma commitHeapDet_eq_saltedHeap (oracle : Oracle) (message : Message)
    (salts : Nat → Digest) (salt : Index → Digest) (hagree : ∀ i : Index, salts i.val = salt i)
    (u : Nat) (h16 : 16 ≤ u) (hhi : u < 2 * LENGTH) :
    commitHeapDet oracle message salts u =
      saltedHeap oracle.compression message salt u := by
  apply heap_eq_reference_from oracle.compression LENGTH 15 _ _ _ _ u (by omega) hhi
  · intro p hp1 hp2
    rw [commitHeapDet, dite_eq_right (by omega), dite_eq_left ⟨by omega, hp2⟩]
  · intro i hi
    rw [commitHeapDet, dite_eq_left ⟨by omega, by omega⟩]
    simp only [Nat.add_sub_cancel_left, hi, ↓reduceDIte]
    rw [hagree ⟨i, hi⟩]

private lemma list_map_range_getElem?_getD {α : Type} (f : Nat → α) (n k : Nat) (hk : k < n) (d : α) :
    (((List.range n).map f)[k]?).getD d = f k := by
  simp [List.getElem?_map, List.getElem?_range hk]

private lemma queryProofSlot_proofQueryProof (proof : Proof) (base r : Nat) (hr : r < 19) :
    queryProofSlot (proofQueryProof proof base) r = proofDigest proof (base + 32 * r) := by
  have h5 (k : Nat) (hk : k < 5) :
      (((List.range 5).map fun d => proofDigest proof (base + 64 + 32 * d))[k]?).getD 0 =
        proofDigest proof (base + 64 + 32 * k) :=
    list_map_range_getElem?_getD _ 5 k hk 0
  have h4 (k : Nat) (hk : k < 4) :
      (((List.range 4).map fun d => proofDigest proof (base + 256 + 32 * d))[k]?).getD 0 =
        proofDigest proof (base + 256 + 32 * k) :=
    list_map_range_getElem?_getD _ 4 k hk 0
  have h3 (k : Nat) (hk : k < 3) :
      (((List.range 3).map fun d => proofDigest proof (base + 416 + 32 * d))[k]?).getD 0 =
        proofDigest proof (base + 416 + 32 * k) :=
    list_map_range_getElem?_getD _ 3 k hk 0
  have h2 (k : Nat) (hk : k < 2) :
      (((List.range 2).map fun d => proofDigest proof (base + 544 + 32 * d))[k]?).getD 0 =
        proofDigest proof (base + 544 + 32 * k) :=
    list_map_range_getElem?_getD _ 2 k hk 0
  match r with
  | 0 => apply congrArg (proofDigest proof); omega
  | 1 => apply congrArg (proofDigest proof); omega
  | 2 => exact (h5 0 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 3 => exact (h5 1 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 4 => exact (h5 2 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 5 => exact (h5 3 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 6 => exact (h5 4 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 7 => apply congrArg (proofDigest proof); omega
  | 8 => exact (h4 0 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 9 => exact (h4 1 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 10 => exact (h4 2 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 11 => exact (h4 3 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 12 => apply congrArg (proofDigest proof); omega
  | 13 => exact (h3 0 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 14 => exact (h3 1 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 15 => exact (h3 2 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 16 => apply congrArg (proofDigest proof); omega
  | 17 => exact (h2 0 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | 18 => exact (h2 1 (by decide)).trans (congrArg (proofDigest proof) (by omega))
  | r + 19 => omega

private lemma upperMode1Slot_proofUpperMode1 (t : Nat) (proof : Proof) (u : Nat)
    (hu : u < t + 6662) :
    upperMode1Slot t (proofUpperMode1 t proof) u = proofDigest proof (32 * u) := by
  unfold upperMode1Slot
  split_ifs with h1 h2
  · exact list_map_range_getElem?_getD (fun k => proofDigest proof (32 * k)) t u h1 0
  · have h12 : u - t = 0 ∨ u - t = 1 ∨ u - t = 2 ∨ u - t = 3 ∨ u - t = 4 ∨ u - t = 5 ∨
        u - t = 6 ∨ u - t = 7 ∨ u - t = 8 ∨ u - t = 9 ∨ u - t = 10 ∨ u - t = 11 := by omega
    rcases h12 with h | h | h | h | h | h | h | h | h | h | h | h <;>
      · rw [h]; apply congrArg (proofDigest proof); omega
  · have hq : (u - (t + 12)) / 19 < vcrNumQueries := by
      unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega
    have hr : (u - (t + 12)) % 19 < 19 := Nat.mod_lt _ (by decide)
    rw [dite_eq_left hq]
    dsimp only [proofUpperMode1]
    rw [queryProofSlot_proofQueryProof proof _ _ hr]
    congr 1
    unfold bfQueryBytes
    omega

private lemma proofBottomRecord_slot (proof : Proof) (base p : Nat) (hp : p < 21) :
    (if p = 0 then (proofBottomRecord proof base).1
     else ((proofBottomRecord proof base).2[p - 1]?).getD 0) =
      proofDigest proof (base + 32 * p) := by
  by_cases hp0 : p = 0
  · subst hp0; simp [proofBottomRecord]
  · have hlt : p - 1 < vcrBottomDepth := by unfold vcrBottomDepth; omega
    simp only [hp0, ↓reduceIte, proofBottomRecord, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some]
    congr 1; omega

/-- Every byte emitted by the Phase 2 opening image on a valid trapdoor matches
`serializeCanopyProof` applied to `(proveUpperMode1, heap, salt, positions)`. -/
private theorem opening_readProof_eq_serialize (oracle : Oracle)
    (trapdoor : BitVec (8 * submission.sizes.trapdoor)) (positions : Positions)
    (heap : Nat → Digest) (salt : Index → Digest)
    (hheap : ∀ u, 16 ≤ u → u < 2 * LENGTH → trapdoorSlot trapdoor u = heap u)
    (hsalt : ∀ i : Index, trapdoorSlot trapdoor (2 * LENGTH + i.val) = salt i) :
    fixedOracleRun oracle (submission.scheme.opening trapdoor positions) =
      pure (serializeCanopyProof
        (proveUpperMode1 oracle.compression positions (fun v => ⟨heap (16 + v.val)⟩))
        heap salt positions) := by
  rcases execute_opening oracle trapdoor positions with ⟨s', hrun, hx11, hM0, hM1, hBot⟩
  have hscheme : submission.scheme.opening trapdoor positions =
      submission.readProof <$> submission.run .opening (trapdoor, positions) := rfl
  rw [hscheme, fixed_oracle_run_map]
  unfold fixedOracleRun
  rw [hrun, map_pure, map_pure]
  congr 1
  set t := (touchedCaps positions).length
  set cy := if positions.card = 0 then OpeningDispatchBottom.openEmptyTotalSteps
    else if positions.card < canopyModeThreshold then openMode0Cycles positions.card
    else openMode1Cycles positions.card t
  set oc := if positions.card < canopyModeThreshold then 0 else openMode1Calls t
  have htLe : t ≤ 16 := touchedCaps_length_le positions
  have hqLe : positions.card ≤ LENGTH := by
    simpa [Index, Fintype.card_fin] using Finset.card_le_univ positions
  have hlenLe : expectedProofBytes positions.card t ≤ submission.sizes.proof :=
    expectedProofBytes_le_max positions.card t hqLe htLe
  have hlenEq : (submission.readProof ⟨.success, s', cy, oc⟩).length =
      expectedProofBytes positions.card t :=
    readProof_length_eq s' cy oc (expectedProofBytes positions.card t) hx11 hlenLe
  set proof := submission.readProof ⟨.success, s', cy, oc⟩
  have hyEq : (fun v : Fin 16 => (⟨trapdoorSlot trapdoor (16 + v.val)⟩ : GF256)) =
      (fun v : Fin 16 => ⟨heap (16 + v.val)⟩) := by
    funext v
    exact congrArg GF256.mk (hheap (16 + v.val) (by omega) (by change 16 + v.val < 2 * 16777216; omega))
  unfold serializeCanopyProof
  by_cases hq0 : positions.card = 0
  · simp only [hq0, ↓reduceIte]
    have hl0 : proof.length = 0 := by
      rw [hlenEq]; simp [expectedProofBytes, hq0]
    exact List.eq_nil_of_length_eq_zero hl0
  · simp only [hq0, ↓reduceIte]
    by_cases hlt : positions.card < canopyModeThreshold
    · simp only [hlt, ↓reduceIte]
      have hlenM0 : proof.length = 32 * (16 + 21 * positions.card) := by
        rw [hlenEq]; unfold expectedProofBytes mode0HeaderBytes bottomRecordBytes
        simp only [hq0, ↓reduceIte, hlt]; omega
      apply proof_eq_of_slots proof (16 + 21 * positions.card)
        (mode0ProofSlot heap salt positions) hlenM0
      intro u hu
      unfold mode0ProofSlot
      by_cases hu16 : u < 16
      · simp only [hu16, ↓reduceIte]
        have hup := proofUpperMode0_readProof s' cy oc (expectedProofBytes positions.card t)
          hx11 hlenLe (by unfold expectedProofBytes mode0HeaderBytes; simp [hq0, hlt])
        have heq := congrFun (hup.trans (hM0 (by omega) hlt)) ⟨u, hu16⟩
        simpa only [proofUpperMode0] using
          heq.trans (hheap (16 + u) (by omega) (by change 16 + u < 2 * 16777216; omega))
      · simp only [hu16, ↓reduceIte]
        have hk : (u - 16) / 21 < positions.card := by omega
        have hp : (u - 16) % 21 < 21 := Nat.mod_lt _ (by decide)
        unfold bottomRecordSlot
        rw [dite_eq_left hk]
        set idx : Index := (positions.sort (· ≤ ·))[(u - 16) / 21]'(by rw [Finset.length_sort]; exact hk)
        have hrec_pf := proofBottomRecord_readProof s' cy oc (expectedProofBytes positions.card t)
          (mode0HeaderBytes + bottomRecordBytes * ((u - 16) / 21)) hx11 hlenLe
          (by unfold mode0HeaderBytes bottomRecordBytes; omega)
          (by unfold expectedProofBytes mode0HeaderBytes bottomRecordBytes; simp only [hq0, ↓reduceIte, hlt]; omega)
        have hrec_m := hBot (by omega) ((u - 16) / 21) hk
        simp only [hlt, ↓reduceIte] at hrec_m
        rw [Nat.add_assoc] at hrec_m
        have hrec : proofBottomRecord proof (mode0HeaderBytes + bottomRecordBytes * ((u - 16) / 21)) =
            (trapdoorSlot trapdoor (2 * LENGTH + idx.val),
             (List.range vcrBottomDepth).map fun l => trapdoorSlot trapdoor (((LENGTH + idx.val) / 2 ^ l) ^^^ 1)) := by
          rw [hrec_pf]; exact hrec_m
        have hslot := proofBottomRecord_slot proof (mode0HeaderBytes + bottomRecordBytes * ((u - 16) / 21))
          ((u - 16) % 21) hp
        have hoffEq : mode0HeaderBytes + bottomRecordBytes * ((u - 16) / 21) + 32 * ((u - 16) % 21) = 32 * u := by
          unfold mode0HeaderBytes bottomRecordBytes; omega
        rw [hoffEq] at hslot
        rw [← hslot, hrec]
        by_cases hp0 : (u - 16) % 21 = 0
        · simp only [hp0, ↓reduceIte]
          exact hsalt idx
        · simp only [hp0, ↓reduceIte]
          have hl : (u - 16) % 21 - 1 < vcrBottomDepth := by unfold vcrBottomDepth; omega
          simp only [List.getElem?_map, List.getElem?_range hl, Option.map_some, Option.getD_some]
          have hpow : 2 ^ ((u - 16) % 21 - 1) ≤ 2 ^ 19 :=
            Nat.pow_le_pow_right (by decide) (by unfold vcrBottomDepth at hl; omega)
          have hpowPos : 0 < 2 ^ ((u - 16) % 21 - 1) := by positivity
          have hdivLo : 32 ≤ (LENGTH + idx.val) / 2 ^ ((u - 16) % 21 - 1) :=
            (Nat.le_div_iff_mul_le hpowPos).mpr (by change 32 * 2 ^ ((u - 16) % 21 - 1) ≤ 2 ^ 24 + idx.val; omega)
          have hdivHi : (LENGTH + idx.val) / 2 ^ ((u - 16) % 21 - 1) < 2 * LENGTH :=
            lt_of_le_of_lt (Nat.div_le_self _ _) (by have := idx.isLt; omega)
          have hxorLo : 16 ≤ ((LENGTH + idx.val) / 2 ^ ((u - 16) % 21 - 1)) ^^^ 1 := by
            set node := (LENGTH + idx.val) / 2 ^ ((u - 16) % 21 - 1)
            by_cases heven : node % 2 = 0
            · rw [Nat.xor_one_of_even (Nat.even_iff.mpr heven)]; omega
            · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))]; omega
          have hxorHi : ((LENGTH + idx.val) / 2 ^ ((u - 16) % 21 - 1)) ^^^ 1 < 2 * LENGTH :=
            (heap_sibling_bounds LENGTH _ (by omega) hdivHi).2
          exact hheap _ hxorLo hxorHi
    · simp only [hlt, ↓reduceIte]
      have hlenM1 : proof.length = 32 * (t + 6662 + 21 * positions.card) := by
        rw [hlenEq]; unfold expectedProofBytes mode1HeaderBytes bottomRecordBytes
        simp only [hq0, ↓reduceIte, hlt]; omega
      apply proof_eq_of_slots proof (t + 6662 + 21 * positions.card)
        (mode1ProofSlot (proveUpperMode1 oracle.compression positions (fun v => ⟨heap (16 + v.val)⟩))
          heap salt positions) hlenM1
      intro u hu
      unfold mode1ProofSlot
      dsimp only
      change proofDigest proof (32 * u) =
        if u < t + 6662 then upperMode1Slot t (proveUpperMode1 oracle.compression positions (fun v => ⟨heap (16 + v.val)⟩)) u
        else bottomRecordSlot heap salt positions ((u - (t + 6662)) / 21) ((u - (t + 6662)) % 21)
      by_cases huHdr : u < t + 6662
      · simp only [huHdr, ↓reduceIte]
        have hup := proofUpperMode1_readProof t s' cy oc (expectedProofBytes positions.card t)
          hx11 hlenLe (by unfold expectedProofBytes mode1HeaderBytes; simp [hq0, hlt])
        have hupEq : proofUpperMode1 t proof =
            proveUpperMode1 oracle.compression positions (fun v => ⟨heap (16 + v.val)⟩) := by
          rw [hup, hM1 (by omega), hyEq]
        rw [← hupEq, upperMode1Slot_proofUpperMode1 t proof u huHdr]
      · simp only [huHdr, ↓reduceIte]
        have hk : (u - (t + 6662)) / 21 < positions.card := by omega
        have hp : (u - (t + 6662)) % 21 < 21 := Nat.mod_lt _ (by decide)
        unfold bottomRecordSlot
        rw [dite_eq_left hk]
        set idx : Index := (positions.sort (· ≤ ·))[(u - (t + 6662)) / 21]'(by rw [Finset.length_sort]; exact hk)
        have hrec_pf := proofBottomRecord_readProof s' cy oc (expectedProofBytes positions.card t)
          (mode1HeaderBytes t + bottomRecordBytes * ((u - (t + 6662)) / 21)) hx11 hlenLe
          (by unfold mode1HeaderBytes bottomRecordBytes; omega)
          (by unfold expectedProofBytes mode1HeaderBytes bottomRecordBytes; simp only [hq0, ↓reduceIte, hlt]; omega)
        have hrec_m := hBot (by omega) ((u - (t + 6662)) / 21) hk
        simp only [hlt, ↓reduceIte] at hrec_m
        rw [Nat.add_assoc] at hrec_m
        have hrec : proofBottomRecord proof (mode1HeaderBytes t + bottomRecordBytes * ((u - (t + 6662)) / 21)) =
            (trapdoorSlot trapdoor (2 * LENGTH + idx.val),
             (List.range vcrBottomDepth).map fun l => trapdoorSlot trapdoor (((LENGTH + idx.val) / 2 ^ l) ^^^ 1)) := by
          rw [hrec_pf]; exact hrec_m
        have hslot := proofBottomRecord_slot proof
          (mode1HeaderBytes t + bottomRecordBytes * ((u - (t + 6662)) / 21))
          ((u - (t + 6662)) % 21) hp
        have hoffEq : mode1HeaderBytes t + bottomRecordBytes * ((u - (t + 6662)) / 21) +
            32 * ((u - (t + 6662)) % 21) = 32 * u := by
          unfold mode1HeaderBytes bottomRecordBytes; omega
        rw [hoffEq] at hslot
        rw [← hslot, hrec]
        by_cases hp0 : (u - (t + 6662)) % 21 = 0
        · simp only [hp0, ↓reduceIte]
          exact hsalt idx
        · simp only [hp0, ↓reduceIte]
          have hl : (u - (t + 6662)) % 21 - 1 < vcrBottomDepth := by unfold vcrBottomDepth; omega
          simp only [List.getElem?_map, List.getElem?_range hl, Option.map_some, Option.getD_some]
          have hpow : 2 ^ ((u - (t + 6662)) % 21 - 1) ≤ 2 ^ 19 :=
            Nat.pow_le_pow_right (by decide) (by unfold vcrBottomDepth at hl; omega)
          have hpowPos : 0 < 2 ^ ((u - (t + 6662)) % 21 - 1) := by positivity
          have hdivLo : 32 ≤ (LENGTH + idx.val) / 2 ^ ((u - (t + 6662)) % 21 - 1) :=
            (Nat.le_div_iff_mul_le hpowPos).mpr (by change 32 * 2 ^ ((u - (t + 6662)) % 21 - 1) ≤ 2 ^ 24 + idx.val; omega)
          have hdivHi : (LENGTH + idx.val) / 2 ^ ((u - (t + 6662)) % 21 - 1) < 2 * LENGTH :=
            lt_of_le_of_lt (Nat.div_le_self _ _) (by have := idx.isLt; omega)
          have hxorLo : 16 ≤ ((LENGTH + idx.val) / 2 ^ ((u - (t + 6662)) % 21 - 1)) ^^^ 1 := by
            set node := (LENGTH + idx.val) / 2 ^ ((u - (t + 6662)) % 21 - 1)
            by_cases heven : node % 2 = 0
            · rw [Nat.xor_one_of_even (Nat.even_iff.mpr heven)]; omega
            · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))]; omega
          have hxorHi : ((LENGTH + idx.val) / 2 ^ ((u - (t + 6662)) % 21 - 1)) ^^^ 1 < 2 * LENGTH :=
            (heap_sibling_bounds LENGTH _ (by omega) hdivHi).2
          exact hheap _ hxorLo hxorHi

/-- The honest commit + opening transcript computation. -/
def honestTranscript (message : Message) (positions : Positions) :
    OracleComp World (Commitment × Proof) := do
  let (root, trapdoor) ← submission.scheme.commit message
  let proof ← submission.scheme.opening trapdoor positions
  return (root, proof)

/-- Split a packed `256 * LENGTH`-bit random draw into `LENGTH` independent 256-bit salts. -/
def splitSalts (packed : BitVec (256 * LENGTH)) : Index → Digest :=
  fun i => packed.extractLsb' (256 * i.val) 256

private lemma splitSalts_bijective : Function.Bijective splitSalts := by
  have hinj : Function.Injective splitSalts := by
    intro a b hab
    apply BitVec.eq_of_getLsbD_eq
    intro bit hlt
    have hblk : bit / 256 < LENGTH :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [Nat.mul_comm] using hlt)
    have hoff : bit % 256 < 256 := Nat.mod_lt _ (by decide)
    have halign : 256 * (bit / 256) + bit % 256 = bit := Nat.div_add_mod bit 256
    have heq := congrArg (fun d : Digest => d.getLsbD (bit % 256)) (congrFun hab ⟨bit / 256, hblk⟩)
    simpa only [splitSalts, BitVec.getLsbD_extractLsb', hoff, decide_true, Bool.true_and, halign] using heq
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨hinj, ?_⟩
  have card (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by simp
  simp only [Fintype.card_fun, Fintype.card_fin, card, Index]
  exact pow_mul 2 256 LENGTH

private lemma splitSalts_uniform_bind {α : Type} (next : (Index → Digest) → ProbComp α) :
    𝒟[($ᵗ BitVec (256 * LENGTH)) >>= fun packed => next (splitSalts packed)] =
      𝒟[($ᵗ (Index → Digest)) >>= next] := by
  rw [← bind_map_left]
  exact ((SampleableType.map_uniformSample_evalDistEq_of_bijective splitSalts_bijective).bind_left next).evalDist_eq

private lemma fixed_oracle_run_coins (oracle : Oracle) {α : Type} (coins : ProbComp α) :
    fixedOracleRun oracle (liftM coins : OracleComp World α) = coins := by
  rw [fixedOracleRun, oracle_run_coins, Functor.map_map]
  exact id_map coins

/-- For every fixed oracle, message, and positions, the actual RISC-V commit + opening transcript
has the exact same distribution as sampling `256 * LENGTH` bits and evaluating `canopyRefTranscript`. -/
theorem honest_transcript_distribution (oracle : Oracle) (message : Message)
    (positions : Positions) :
    fixedOracleRun oracle (honestTranscript message positions) =
      (($ᵗ BitVec (256 * LENGTH)) >>= fun answer =>
        pure (canopyRefTranscript oracle.compression message (splitSalts answer) positions)) := by
  rcases commit_execution message with ⟨finOf, hpost, hex⟩
  unfold honestTranscript
  rw [fixed_run_eq_simulate, simulateQ_bind]
  change (simulateQ oracle.world (submission.readCommit <$> submission.run .commit message) >>= fun res =>
      simulateQ oracle.world (do let proof ← submission.scheme.opening res.2 positions; pure (res.1, proof))) = _
  rw [simulateQ_map, bind_map_left, hex, simulateQ_bind]
  have hcoins : simulateQ oracle.world
      (liftM ($ᵗ BitVec (256 * LENGTH) : ProbComp (BitVec (256 * LENGTH))) : OracleComp World _) =
      ($ᵗ BitVec (256 * LENGTH)) := by
    rw [← fixed_run_eq_simulate, fixed_oracle_run_coins]
  rw [hcoins, bind_assoc]
  apply bind_congr
  intro answer
  rcases commitBodyOracle_simulate oracle message answer with ⟨leaves, heap, mt, hsim, hheap_det, hmt_root⟩
  rw [simulateQ_bind, hsim, pure_bind, simulateQ_pure, pure_bind]
  change (simulateQ oracle.world (do
      let proof ← submission.scheme.opening (submission.readCommit
        ⟨.success, finOf answer (leaves, heap, mt), commitTotalCycles, commitTotalCalls⟩).2 positions
      pure ((submission.readCommit
        ⟨.success, finOf answer (leaves, heap, mt), commitTotalCycles, commitTotalCalls⟩).1, proof))) = _
  have hmem_body : (leaves, heap, mt) ∈ support (commitBodyOracle message answer) :=
    support_simulateQ_subset oracle.world (commitBodyOracle message answer)
      (by rw [hsim]; exact Set.mem_singleton _)
  have hfp := hpost answer (leaves, heap, mt) hmem_body
  set s := finOf answer (leaves, heap, mt)
  have hrt_eq : readBuffer s submission.layout.commitment 32 =
      cosetTreeRoot oracle.compression 0 (by decide)
        (bfEncode 0 fun v => ⟨saltedHeap oracle.compression message (splitSalts answer) (16 + v.val)⟩) := by
    have hcm_eq : submission.layout.commitment = commitRootAddr := commit_layout_eq.2.1
    rw [hcm_eq, Rv64Macros.readBuffer_32_eq_readDigest s commitRootAddr (by decide), hfp.1]
    dsimp only
    rw [hmt_root]
    apply congrArg (cosetTreeRoot oracle.compression 0 (by decide))
    apply congrArg (bfEncode 0)
    funext v
    apply congrArg GF256.mk
    exact commitHeapDet_eq_saltedHeap oracle message _ (splitSalts answer) (fun _ => rfl)
      (16 + v.val) (by omega) (by change 16 + v.val < 2 * 16777216; omega)
  have htrap_size : submission.sizes.trapdoor = 32 * (3 * LENGTH) := by decide
  have htrap_addr : submission.layout.trapdoor = commitTrapdoorAddr := commit_layout_eq.2.2.1
  have htrap_heap : ∀ u, 16 ≤ u → u < 2 * LENGTH →
      trapdoorSlot (readBuffer s submission.layout.trapdoor submission.sizes.trapdoor) u =
        saltedHeap oracle.compression message (splitSalts answer) u := by
    intro u hu1 hu2
    unfold trapdoorSlot
    rw [readBuffer_extract_slot s submission.layout.trapdoor submission.sizes.trapdoor u
      (by rw [htrap_size]; omega) (by rw [htrap_addr]; decide)]
    rw [htrap_addr, hfp.2.1 u hu1 hu2]
    dsimp only
    rw [hheap_det u hu1 hu2]
    exact commitHeapDet_eq_saltedHeap oracle message _ (splitSalts answer) (fun _ => rfl) u hu1 hu2
  have htrap_salt : ∀ i : Index,
      trapdoorSlot (readBuffer s submission.layout.trapdoor submission.sizes.trapdoor) (2 * LENGTH + i.val) =
        splitSalts answer i := by
    intro i
    unfold trapdoorSlot
    rw [readBuffer_extract_slot s submission.layout.trapdoor submission.sizes.trapdoor (2 * LENGTH + i.val)
      (by rw [htrap_size]; have := i.isLt; omega) (by rw [htrap_addr]; decide)]
    rw [htrap_addr]
    have haddr : commitTrapdoorAddr + 32 * (2 * LENGTH + i.val) = commitSaltAddr + 32 * i.val := by
      unfold commitTrapdoorAddr commitSaltAddr LENGTH LOG_LENGTH; omega
    rw [haddr, hfp.2.2 i.val i.isLt]
    rfl
  have hrc : submission.readCommit ⟨.success, s, commitTotalCycles, commitTotalCalls⟩ =
      (readBuffer s submission.layout.commitment 32,
       readBuffer s submission.layout.trapdoor submission.sizes.trapdoor) := by
    simp [Submission.readCommit, DIGEST_BYTES]; rfl
  rw [hrc]
  dsimp only
  rw [simulateQ_bind]
  have hop := opening_readProof_eq_serialize oracle
    (readBuffer s submission.layout.trapdoor submission.sizes.trapdoor) positions
    (saltedHeap oracle.compression message (splitSalts answer)) (splitSalts answer)
    htrap_heap htrap_salt
  rw [fixed_run_eq_simulate] at hop
  erw [hop]
  rw [pure_bind, simulateQ_pure]
  exact congrArg pure (Prod.ext hrt_eq rfl)

/-! ## 4. Bounded Oracle Continuation for `canopyRefTranscript` -/

/-- Execute a list of oracle computations sequentially. -/
def queryList {α β : Type} (f : α → OracleComp World β) : List α → OracleComp World (List β)
  | [] => pure []
  | a :: rest => do
    let b ← f a
    let bs ← queryList f rest
    pure (b :: bs)

private lemma queryList_bound {α β : Type} (f : α → OracleComp World β) (B : Nat)
    (hf : ∀ a, PublicQueryBound (f a) B) (xs : List α) :
    PublicQueryBound (queryList f xs) (xs.length * B) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    have h := public_query_bound_bind (hf a) fun b =>
      public_query_bound_bind ih fun bs =>
        (show PublicQueryBound (pure (b :: bs) : OracleComp World _) 0 from trivial)
    simpa only [queryList, List.length_cons, Nat.add_zero, Nat.add_mul, Nat.one_mul, Nat.add_comm] using h

private lemma queryList_reference (oracle : Oracle) {α β : Type}
    (f : α → OracleComp World β) (v : α → β) (xs : List α)
    (hf : ∀ a ∈ xs, fixedOracleRun oracle (f a) = pure (v a)) :
    fixedOracleRun oracle (queryList f xs) = pure (xs.map v) := by
  induction xs with
  | nil => exact fixed_oracle_run_pure _ _
  | cons a rest ih =>
    rw [queryList, fixed_oracle_run_bind, hf a List.mem_cons_self, pure_bind,
        fixed_oracle_run_bind, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)), pure_bind]
    exact fixed_oracle_run_pure _ _

/-- Single compression query `combine L R = compress (R ++ L)`. -/
def queryCombine (L R : Digest) : OracleComp World Digest :=
  hashBlocks [R] L

private lemma queryCombine_bound (L R : Digest) : PublicQueryBound (queryCombine L R) 1 := by
  simpa only [queryCombine, List.length_singleton] using hash_blocks_bound [R] L

private lemma queryCombine_reference (oracle : Oracle) (L R : Digest) :
    fixedOracleRun oracle (queryCombine L R) = pure (combine oracle.compression L R) := by
  have h := fixed_hash_blocks oracle [R] L pure
  simp only [bind_pure, List.foldl_cons, List.foldl_nil, fixed_oracle_run_pure] at h
  exact h

/-- Bottom-up internal-node Merkle loop filling slots `rem, ..., 1` from leaves in `t`. -/
def queryTreeLoop : Nat → (Nat → Digest) → OracleComp World (Nat → Digest)
  | 0, t => pure t
  | node + 1, t => do
    let ans ← queryCombine (t (2 * (node + 1))) (t (2 * (node + 1) + 1))
    queryTreeLoop node (fun k => if k = node + 1 then ans else t k)

private lemma queryTreeLoop_bound : ∀ rem t, PublicQueryBound (queryTreeLoop rem t) rem
  | 0, _ => trivial
  | rem + 1, t => by
    have h := public_query_bound_bind
      (queryCombine_bound (t (2 * (rem + 1))) (t (2 * (rem + 1) + 1))) fun ans =>
        queryTreeLoop_bound rem (fun k => if k = rem + 1 then ans else t k)
    simpa only [queryTreeLoop, Nat.add_comm 1 rem] using h

private lemma queryTreeLoop_reference (oracle : Oracle) (j : Nat) (hj : j < 4)
    (w : Fin (bfCodeLen j) → GF256) :
    ∀ rem, rem < bfCodeLen (j + 1) → ∀ t : Nat → Digest,
      (∀ k, rem < k → k < 2 * bfCodeLen (j + 1) → t k = cosetNode oracle.compression j hj w k) →
      ∃ tf, fixedOracleRun oracle (queryTreeLoop rem t) = pure tf ∧
        ∀ k, 0 < k → k < 2 * bfCodeLen (j + 1) → tf k = cosetNode oracle.compression j hj w k := by
  intro rem
  induction rem with
  | zero =>
    intro _ t ht
    exact ⟨t, fixed_oracle_run_pure _ _, fun k h1 h2 => ht k h1 h2⟩
  | succ rem ih =>
    intro hrem t ht
    have hl := ht (2 * (rem + 1)) (by omega) (by omega)
    have hr := ht (2 * (rem + 1) + 1) (by omega) (by omega)
    let ans := combine oracle.compression (t (2 * (rem + 1))) (t (2 * (rem + 1) + 1))
    let t' : Nat → Digest := fun k => if k = rem + 1 then ans else t k
    have ht' : ∀ k, rem < k → k < 2 * bfCodeLen (j + 1) → t' k = cosetNode oracle.compression j hj w k := by
      intro k hk1 hk2
      dsimp only [t']
      by_cases heq : k = rem + 1
      · subst heq
        simp only [↓reduceIte, ans, hl, hr]
        exact (cosetNode_step oracle.compression j hj w (rem + 1) (by omega) hrem).symm
      · simp only [heq, ↓reduceIte]
        exact ht k (by omega) hk2
    obtain ⟨tf, hrun, hfin⟩ := ih (by omega) t' ht'
    refine ⟨tf, ?_, hfin⟩
    rw [queryTreeLoop, fixed_oracle_run_bind, queryCombine_reference, pure_bind]
    exact hrun

/-- Compute the complete coset Merkle tree table `MT_j` (`2 * bfCodeLen (j + 1) - 1` queries). -/
noncomputable def queryCosetTree (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256) :
    OracleComp World (Nat → Digest) := do
  let m := bfCodeLen (j + 1)
  let leaves ← queryList (fun x : Fin m =>
    queryCombine
      (gfToDigest (w ⟨x.val, by have := bfCodeLen_succ j hj; omega⟩))
      (gfToDigest (w ⟨x.val + m, by have := bfCodeLen_succ j hj; omega⟩))) (List.finRange m)
  let initT : Nat → Digest := fun k =>
    if m ≤ k ∧ k < 2 * m then leaves[k - m]?.getD 0 else 0
  queryTreeLoop (m - 1) initT

private lemma queryCosetTree_bound (j : Nat) (hj : j < 4) (w : Fin (bfCodeLen j) → GF256) :
    PublicQueryBound (queryCosetTree j hj w) (2 * bfCodeLen (j + 1) - 1) := by
  unfold queryCosetTree
  dsimp only
  have hmPos : 1 ≤ bfCodeLen (j + 1) := by
    have hpow : 1 ≤ 2 ^ (4 - (j + 1)) := Nat.one_le_pow _ _ (by omega)
    unfold bfCodeLen; omega
  have h1 := queryList_bound (fun x : Fin (bfCodeLen (j + 1)) =>
    queryCombine
      (gfToDigest (w ⟨x.val, by have := bfCodeLen_succ j hj; omega⟩))
      (gfToDigest (w ⟨x.val + bfCodeLen (j + 1), by have := bfCodeLen_succ j hj; omega⟩)))
    1 (fun _ => queryCombine_bound _ _) (List.finRange (bfCodeLen (j + 1)))
  rw [List.length_finRange, Nat.mul_one] at h1
  have h2 := public_query_bound_bind h1 fun leaves =>
    queryTreeLoop_bound (bfCodeLen (j + 1) - 1) (fun k =>
      if bfCodeLen (j + 1) ≤ k ∧ k < 2 * bfCodeLen (j + 1) then
        leaves[k - bfCodeLen (j + 1)]?.getD 0
      else 0)
  have hsum : bfCodeLen (j + 1) + (bfCodeLen (j + 1) - 1) = 2 * bfCodeLen (j + 1) - 1 := by omega
  rwa [hsum] at h2

private lemma list_map_finRange_getElem? {α : Type} {n : Nat} (f : Fin n → α) (k : Nat) (hk : k < n) :
    ((List.finRange n).map f)[k]? = some (f ⟨k, hk⟩) := by
  simp [hk]

private lemma queryCosetTree_reference (oracle : Oracle) (j : Nat) (hj : j < 4)
    (w : Fin (bfCodeLen j) → GF256) :
    ∃ tf, fixedOracleRun oracle (queryCosetTree j hj w) = pure tf ∧
      ∀ k, 0 < k → k < 2 * bfCodeLen (j + 1) → tf k = cosetNode oracle.compression j hj w k := by
  unfold queryCosetTree
  dsimp only
  set m := bfCodeLen (j + 1)
  have hmPos : 1 ≤ m := by
    have hpow : 1 ≤ 2 ^ (4 - (j + 1)) := Nat.one_le_pow _ _ (by omega)
    unfold m bfCodeLen; omega
  have hleaves := queryList_reference oracle
    (fun x : Fin m =>
      queryCombine
        (gfToDigest (w ⟨x.val, by have := bfCodeLen_succ j hj; omega⟩))
        (gfToDigest (w ⟨x.val + m, by have := bfCodeLen_succ j hj; omega⟩)))
    (fun x : Fin m => cosetNode oracle.compression j hj w (m + x.val))
    (List.finRange m)
    (fun x _ => by
      rw [queryCombine_reference, cosetNode_leaf oracle.compression j hj w x])
  let leavesVal := (List.finRange m).map (fun x : Fin m => cosetNode oracle.compression j hj w (m + x.val))
  let initT : Nat → Digest := fun k =>
    if m ≤ k ∧ k < 2 * m then leavesVal[k - m]?.getD 0 else 0
  have hinit : ∀ k, m - 1 < k → k < 2 * m → initT k = cosetNode oracle.compression j hj w k := by
    intro k hk1 hk2
    have hmk1 : m ≤ k := by omega
    have hkm : k - m < m := by omega
    have hadd : m + (k - m) = k := by omega
    have hcond : m ≤ k ∧ k < 2 * m := ⟨hmk1, hk2⟩
    dsimp only [initT, leavesVal]
    rw [ite_eq_left hcond, list_map_finRange_getElem? _ (k - m) hkm, Option.getD_some, hadd]
  obtain ⟨tf, hloop, hfin⟩ := queryTreeLoop_reference oracle j hj w (m - 1) (by omega) initT hinit
  refine ⟨tf, ?_, hfin⟩
  rw [fixed_oracle_run_bind, hleaves, pure_bind]
  exact hloop

/-- Look up the coset Merkle siblings for `x < bfCodeLen (j + 1)` directly from tree table `t`. -/
def tableCosetSiblings (j : Nat) (t : Nat → Digest) (x : Nat) : List Digest :=
  (List.range (cosetTreeDepth j)).map fun lvl =>
    t (((bfCodeLen (j + 1) + x) / 2 ^ lvl) ^^^ 1)

private lemma tableCosetSiblings_eq (c : Compression) (j : Nat) (hj : j < 4)
    (w : Fin (bfCodeLen j) → GF256) (t : Nat → Digest)
    (ht : ∀ k, 0 < k → k < 2 * bfCodeLen (j + 1) → t k = cosetNode c j hj w k)
    (x : Nat) (hx : x < bfCodeLen (j + 1)) :
    tableCosetSiblings j t x = cosetSiblings c j hj w x := by
  unfold tableCosetSiblings cosetSiblings
  apply List.map_congr_left
  intro lvl hlvl
  have hlvlLt := List.mem_range.mp hlvl
  have hpowPos : 0 < 2 ^ lvl := by positivity
  have hm_pow : bfCodeLen (j + 1) = 2 ^ cosetTreeDepth j := bfCodeLen_next_eq_pow j hj
  have hpowLe : 2 * 2 ^ lvl ≤ bfCodeLen (j + 1) := by
    rw [hm_pow, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hge2 : 2 ≤ (bfCodeLen (j + 1) + x) / 2 ^ lvl :=
    (Nat.le_div_iff_mul_le hpowPos).mpr (by omega)
  have hlt2m : (bfCodeLen (j + 1) + x) / 2 ^ lvl < 2 * bfCodeLen (j + 1) :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hb := heap_sibling_bounds (bfCodeLen (j + 1)) _ hge2 hlt2m
  exact ht _ hb.1 hb.2

/-- One folding round (`j ∈ {0, 1, 2}`) of `queryProveUpperMode1`. -/
noncomputable def queryUpperRound (j : Nat) (hj : j < 3) (st : Digest)
    (y W : Fin (bfMsgLen j) → GF256) (c : Fin (bfCodeLen j) → GF256) :
    OracleComp World
      (Digest × Digest × (Nat → Digest) × Digest ×
        (Fin (bfMsgLen (j + 1)) → GF256) × (Fin (bfMsgLen (j + 1)) → GF256) ×
        (Fin (bfCodeLen (j + 1)) → GF256)) := do
  let c0 := gfToDigest (scCoeff0 j (by omega) y W)
  let c2 := gfToDigest (scCoeff2 j (by omega) y W)
  let mid ← queryCombine st c0
  let r ← queryCombine mid c2
  let rGF := digestToGF r
  let yNext := bfFoldMsg j (by omega) y rGF
  let WNext := bfFoldMsg j (by omega) W rGF
  let cNext := bfFold j (by omega) c rGF
  let tNext ← queryCosetTree (j + 1) (by omega) cNext
  let stNext ← queryCombine r (tNext 1)
  pure (c0, c2, tNext, stNext, yNext, WNext, cNext)

private lemma queryUpperRound_bound (j : Nat) (hj : j < 3) (st : Digest)
    (y W : Fin (bfMsgLen j) → GF256) (c : Fin (bfCodeLen j) → GF256) :
    PublicQueryBound (queryUpperRound j hj st y W c) (2 * bfCodeLen (j + 2) + 2) := by
  unfold queryUpperRound
  have hlen : 1 + (1 + ((2 * bfCodeLen (j + 2) - 1) + (1 + 0))) = 2 * bfCodeLen (j + 2) + 2 := by
    have hpos : 1 ≤ bfCodeLen (j + 2) := by
      have : 1 ≤ 2 ^ (4 - (j + 2)) := Nat.one_le_pow _ _ (by omega)
      unfold bfCodeLen; omega
    omega
  rw [← hlen]
  refine public_query_bound_bind (queryCombine_bound _ _) fun _ => ?_
  refine public_query_bound_bind (queryCombine_bound _ _) fun _ => ?_
  refine public_query_bound_bind (queryCosetTree_bound (j + 1) (by omega) _) fun _ => ?_
  refine public_query_bound_bind (queryCombine_bound _ _) fun _ => trivial

private lemma queryUpperRound_reference (oracle : Oracle) (j : Nat) (hj : j < 3) (st : Digest)
    (y W : Fin (bfMsgLen j) → GF256) (c : Fin (bfCodeLen j) → GF256) :
    let c0 := gfToDigest (scCoeff0 j (by omega) y W)
    let c2 := gfToDigest (scCoeff2 j (by omega) y W)
    let r := combine oracle.compression (combine oracle.compression st c0) c2
    let rGF := digestToGF r
    let yNext := bfFoldMsg j (by omega) y rGF
    let WNext := bfFoldMsg j (by omega) W rGF
    let cNext := bfFold j (by omega) c rGF
    ∃ tNext,
      fixedOracleRun oracle (queryUpperRound j hj st y W c) =
        pure (c0, c2, tNext, combine oracle.compression r (cosetTreeRoot oracle.compression (j + 1) (by omega) cNext),
          yNext, WNext, cNext) ∧
      (∀ k, 0 < k → k < 2 * bfCodeLen (j + 2) → tNext k = cosetNode oracle.compression (j + 1) (by omega) cNext k) ∧
      tNext 1 = cosetTreeRoot oracle.compression (j + 1) (by omega) cNext := by
  unfold queryUpperRound
  dsimp only
  set c0 := gfToDigest (scCoeff0 j (by omega) y W)
  set c2 := gfToDigest (scCoeff2 j (by omega) y W)
  set r := combine oracle.compression (combine oracle.compression st c0) c2
  set cNext := bfFold j (by omega) c (digestToGF r)
  rcases queryCosetTree_reference oracle (j + 1) (by omega) cNext with ⟨tNext, ht_run, ht_eq⟩
  have hrt : tNext 1 = cosetTreeRoot oracle.compression (j + 1) (by omega) cNext :=
    ht_eq 1 (by decide) (by
      have : 1 ≤ 2 ^ (4 - (j + 1 + 1)) := Nat.one_le_pow _ _ (by omega)
      unfold bfCodeLen; omega)
  refine ⟨tNext, ?_, ht_eq, hrt⟩
  rw [fixed_oracle_run_bind, queryCombine_reference, pure_bind]
  rw [fixed_oracle_run_bind, queryCombine_reference, pure_bind]
  rw [fixed_oracle_run_bind, ht_run, pure_bind]
  rw [fixed_oracle_run_bind, queryCombine_reference, pure_bind, fixed_oracle_run_pure, hrt]

/-- Final round (round 3 + seed expansion) of `queryProveUpperMode1`. -/
noncomputable def queryUpperFinish (st3 : Digest)
    (y3 W3 : Fin (bfMsgLen 3) → GF256) :
    OracleComp World (Digest × Digest × Digest × (Fin vcrNumSeeds → Digest)) := do
  let c30 := gfToDigest (scCoeff0 3 (by omega) y3 W3)
  let c32 := gfToDigest (scCoeff2 3 (by omega) y3 W3)
  let mid3 ← queryCombine st3 c30
  let r4 ← queryCombine mid3 c32
  let y4 := bfFoldMsg 3 (by omega) y3 (digestToGF r4)
  let zeta' := gfToDigest (y4 ⟨0, by unfold bfMsgLen; decide⟩)
  let trFinal ← queryCombine r4 zeta'
  let seedList ← queryList (fun m : Fin vcrNumSeeds => queryCombine trFinal (querySeedTag m.val))
    (List.finRange vcrNumSeeds)
  pure (c30, c32, zeta', fun m => seedList[m.val]?.getD 0)

private lemma queryUpperFinish_bound (st3 : Digest) (y3 W3 : Fin (bfMsgLen 3) → GF256) :
    PublicQueryBound (queryUpperFinish st3 y3 W3) 10 := by
  unfold queryUpperFinish
  have h10 : 1 + (1 + (1 + ((List.finRange vcrNumSeeds).length * 1 + 0))) = 10 := by
    rw [List.length_finRange]; unfold vcrNumSeeds; decide
  rw [← h10]
  refine public_query_bound_bind (queryCombine_bound _ _) fun _ => ?_
  refine public_query_bound_bind (queryCombine_bound _ _) fun _ => ?_
  refine public_query_bound_bind (queryCombine_bound _ _) fun trFinal => ?_
  refine public_query_bound_bind
    (queryList_bound (fun m : Fin vcrNumSeeds => queryCombine trFinal (querySeedTag m.val))
      1 (fun _ => queryCombine_bound _ _) (List.finRange vcrNumSeeds)) fun _ => trivial

private lemma queryUpperFinish_reference (oracle : Oracle) (st3 : Digest)
    (y3 W3 : Fin (bfMsgLen 3) → GF256) :
    let c30 := gfToDigest (scCoeff0 3 (by omega) y3 W3)
    let c32 := gfToDigest (scCoeff2 3 (by omega) y3 W3)
    let r4 := combine oracle.compression (combine oracle.compression st3 c30) c32
    let y4 := bfFoldMsg 3 (by omega) y3 (digestToGF r4)
    let zeta' := gfToDigest (y4 ⟨0, by unfold bfMsgLen; decide⟩)
    let trFinal := combine oracle.compression r4 zeta'
    fixedOracleRun oracle (queryUpperFinish st3 y3 W3) =
      pure (c30, c32, zeta', fun m => combine oracle.compression trFinal (querySeedTag m.val)) := by
  unfold queryUpperFinish
  dsimp only
  set c30 := gfToDigest (scCoeff0 3 (by omega) y3 W3)
  set c32 := gfToDigest (scCoeff2 3 (by omega) y3 W3)
  set r4 := combine oracle.compression (combine oracle.compression st3 c30) c32
  set y4 := bfFoldMsg 3 (by omega) y3 (digestToGF r4)
  set zeta' := gfToDigest (y4 ⟨0, by unfold bfMsgLen; decide⟩)
  set trFinal := combine oracle.compression r4 zeta'
  rw [fixed_oracle_run_bind, queryCombine_reference, pure_bind]
  rw [fixed_oracle_run_bind, queryCombine_reference, pure_bind]
  rw [fixed_oracle_run_bind, queryCombine_reference, pure_bind]
  rw [fixed_oracle_run_bind,
    queryList_reference oracle (fun m : Fin vcrNumSeeds => queryCombine trFinal (querySeedTag m.val))
      (fun m : Fin vcrNumSeeds => combine oracle.compression trFinal (querySeedTag m.val))
      (List.finRange vcrNumSeeds)
      (fun m _ => queryCombine_reference oracle trFinal (querySeedTag m.val)),
    pure_bind, fixed_oracle_run_pure]
  apply congrArg pure
  congr 1; congr 1; congr 1
  funext m
  rw [list_map_finRange_getElem? _ m.val m.isLt]; rfl

/-- Parameterized upper-proof oracle continuation taking abstract `(caps, mask)` to keep
`touchedCaps` opaque during query-bound and reference proofs. -/
noncomputable def queryProveUpperMode1Aux (caps : List (Fin 16)) (mask : Nat) (y : Fin 16 → GF256)
    (t0 : Nat → Digest) : OracleComp World VCRUpperProof := do
  let c0 : Fin (bfCodeLen 0) → GF256 := bfEncode 0 y
  let capRoots := caps.map fun v => gfToDigest (y v)
  let stInit ← queryCombine (fsInitTag mask) (t0 1)
  let gamma ← hashBlocks capRoots stInit
  let W0 : Fin (bfMsgLen 0) → GF256 := rdxWeight (caps.zip (capRoots.map digestToGF)) (digestToGF gamma)
  let (c00, c02, t1, st1, y1, W1, c1) ← queryUpperRound 0 (by decide) gamma y W0 c0
  let (c10, c12, t2, st2, y2, W2, c2) ← queryUpperRound 1 (by decide) st1 y1 W1 c1
  let (c20, c22, t3, st3, y3, W3, c3) ← queryUpperRound 2 (by decide) st2 y2 W2 c2
  let (c30, c32, zeta', seeds) ← queryUpperFinish st3 y3 W3
  let queries : Fin vcrNumQueries → BaseFoldQueryProof := fun idx =>
    let q := extractQueryIndex seeds idx
    let q0 := q.val
    let q1 := q.val % 16
    let q2 := q.val % 8
    let q3 := q.val % 4
    let L0 := gfToDigest (c0 ⟨q0, by have := q.isLt; unfold bfCodeLen; omega⟩)
    let R0 := gfToDigest (c0 ⟨q0 + 32, by have := q.isLt; unfold bfCodeLen; omega⟩)
    let sib0 := tableCosetSiblings 0 t0 q0
    let coset1 := gfToDigest (c1 ⟨if 16 ≤ q0 then q1 else q1 + 16, by unfold bfCodeLen; split_ifs <;> omega⟩)
    let sib1 := tableCosetSiblings 1 t1 q1
    let coset2 := gfToDigest (c2 ⟨if 8 ≤ q1 then q2 else q2 + 8, by unfold bfCodeLen; split_ifs <;> omega⟩)
    let sib2 := tableCosetSiblings 2 t2 q2
    let coset3 := gfToDigest (c3 ⟨if 4 ≤ q2 then q3 else q3 + 4, by unfold bfCodeLen; split_ifs <;> omega⟩)
    let sib3 := tableCosetSiblings 3 t3 q3
    ⟨L0, R0, sib0, coset1, sib1, coset2, sib2, coset3, sib3⟩
  pure ⟨capRoots, c00, c02, t1 1, c10, c12, t2 1, c20, c22, t3 1, c30, c32, zeta', queries⟩

/-- Oracle continuation computing `proveUpperMode1 positions y` in `≤ 89` compression queries
given `y : Fin 16 → GF256` and `t0` (the precomputed level-0 coset tree table). -/
noncomputable def queryProveUpperMode1 (positions : Positions) (y : Fin 16 → GF256)
    (t0 : Nat → Digest) : OracleComp World VCRUpperProof :=
  queryProveUpperMode1Aux (touchedCaps positions) (touchedMask positions) y t0

private lemma queryProveUpperMode1Aux_bound (caps : List (Fin 16)) (hcaps : caps.length ≤ 16)
    (mask : Nat) (y : Fin 16 → GF256) (t0 : Nat → Digest) :
    PublicQueryBound (queryProveUpperMode1Aux caps mask y t0) 89 := by
  unfold queryProveUpperMode1Aux
  have hcapLen : (caps.map fun v => gfToDigest (y v)).length ≤ 16 := by
    rw [List.length_map]; exact hcaps
  apply PublicQueryBound.mono (budget :=
    1 + ((caps.map fun v => gfToDigest (y v)).length +
      ((2 * bfCodeLen 2 + 2) + ((2 * bfCodeLen 3 + 2) + ((2 * bfCodeLen 4 + 2) + (10 + 0))))))
  · refine public_query_bound_bind (queryCombine_bound _ _) fun stInit => ?_
    refine public_query_bound_bind (hash_blocks_bound (caps.map fun v => gfToDigest (y v)) stInit) fun _ => ?_
    refine public_query_bound_bind (queryUpperRound_bound 0 (by decide) _ _ _ _) fun _ => ?_
    refine public_query_bound_bind (queryUpperRound_bound 1 (by decide) _ _ _ _) fun _ => ?_
    refine public_query_bound_bind (queryUpperRound_bound 2 (by decide) _ _ _ _) fun _ => ?_
    refine public_query_bound_bind (queryUpperFinish_bound _ _ _) fun _ => trivial
  · unfold bfCodeLen; omega

private lemma queryProveUpperMode1_bound (positions : Positions) (y : Fin 16 → GF256)
    (t0 : Nat → Digest) :
    PublicQueryBound (queryProveUpperMode1 positions y t0) 89 :=
  queryProveUpperMode1Aux_bound (touchedCaps positions) (touchedCaps_length_le positions)
    (touchedMask positions) y t0

private lemma queryProveUpperMode1_reference (oracle : Oracle) (positions : Positions)
    (y : Fin 16 → GF256) (t0 : Nat → Digest)
    (ht0 : ∀ k, 0 < k → k < 2 * bfCodeLen 1 → t0 k = cosetNode oracle.compression 0 (by omega) (bfEncode 0 y) k) :
    fixedOracleRun oracle (queryProveUpperMode1 positions y t0) =
      pure (proveUpperMode1 oracle.compression positions y) := by
  unfold queryProveUpperMode1 queryProveUpperMode1Aux
  have hrt0 : t0 1 = cosetTreeRoot oracle.compression 0 (by omega) (bfEncode 0 y) :=
    ht0 1 (by decide) (by unfold bfCodeLen; decide)
  set c0 : Fin (bfCodeLen 0) → GF256 := bfEncode 0 y
  let caps := touchedCaps positions
  let mask := touchedMask positions
  let capRoots := caps.map fun v => gfToDigest (y v)
  rw [fixed_oracle_run_bind, queryCombine_reference, pure_bind]
  have hgam : fixedOracleRun oracle (hashBlocks capRoots
      (combine oracle.compression (fsInitTag mask) (t0 1))) =
      pure (fsAbsorbCaps oracle.compression (cosetTreeRoot oracle.compression 0 (by omega) c0)
        mask capRoots) := by
    have h := fixed_hash_blocks oracle capRoots
      (combine oracle.compression (fsInitTag mask) (t0 1)) pure
    simp only [bind_pure, fixed_oracle_run_pure] at h
    rw [h, hrt0]; rfl
  rw [fixed_oracle_run_bind, hgam, pure_bind]
  let gamma := fsAbsorbCaps oracle.compression (cosetTreeRoot oracle.compression 0 (by omega) c0)
    mask capRoots
  let W0 : Fin (bfMsgLen 0) → GF256 := rdxWeight (caps.zip (capRoots.map digestToGF)) (digestToGF gamma)
  rcases queryUpperRound_reference oracle 0 (by decide) gamma y W0 c0 with ⟨t1, hr0, ht1_eq, hrt1⟩
  rw [fixed_oracle_run_bind, hr0, pure_bind]
  rcases queryUpperRound_reference oracle 1 (by decide) _ _ _ _ with ⟨t2, hr1, ht2_eq, hrt2⟩
  rw [fixed_oracle_run_bind, hr1, pure_bind]
  rcases queryUpperRound_reference oracle 2 (by decide) _ _ _ _ with ⟨t3, hr2, ht3_eq, hrt3⟩
  rw [fixed_oracle_run_bind, hr2, pure_bind]
  rw [fixed_oracle_run_bind, queryUpperFinish_reference oracle _ _ _, pure_bind, fixed_oracle_run_pure]
  rw [hrt1, hrt2, hrt3]
  apply congrArg pure
  unfold proveUpperMode1 proveUpperMode1Aux
  refine congrArg (VCRUpperProof.mk _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  funext idx
  dsimp only
  set q := extractQueryIndex _ idx
  have hq0 : q.val < bfCodeLen 1 := q.isLt
  have hq1 : q.val % 16 < bfCodeLen 2 := Nat.mod_lt _ (by decide)
  have hq2 : q.val % 8 < bfCodeLen 3 := Nat.mod_lt _ (by decide)
  have hq3 : q.val % 4 < bfCodeLen 4 := Nat.mod_lt _ (by decide)
  rw [tableCosetSiblings_eq oracle.compression 0 (by omega) c0 t0 ht0 q.val hq0,
      tableCosetSiblings_eq oracle.compression 1 (by omega) _ t1 ht1_eq (q.val % 16) hq1,
      tableCosetSiblings_eq oracle.compression 2 (by omega) _ t2 ht2_eq (q.val % 8) hq2,
      tableCosetSiblings_eq oracle.compression 3 (by omega) _ t3 ht3_eq (q.val % 4) hq3]
  rfl

/-- Query one bottom record (`salt` + 20 sibling digests from `heap`). -/
def queryBottomSibs (heap : Nat → OracleComp World Digest) (pos : Nat) :
    OracleComp World (List Digest) :=
  queryList (fun l => heap (((LENGTH + pos) / 2 ^ l) ^^^ 1)) (List.range vcrBottomDepth)

/-- Public oracle continuation computing `(rt, serializeCanopyProof ...)` from any `heap` oracle
computation, `salt`, and `positions`. -/
noncomputable def queryCanopyTranscript (heap : Nat → OracleComp World Digest)
    (salt : Index → Digest) (positions : Positions) : OracleComp World (Commitment × Proof) := do
  let capList ← queryList (fun v : Fin 16 => heap (16 + v.val)) (List.finRange 16)
  let capFn : Fin 16 → Digest := fun v => capList[v.val]?.getD 0
  let y : Fin 16 → GF256 := fun v => ⟨capFn v⟩
  let t0 ← queryCosetTree 0 (by omega) (bfEncode 0 y)
  let rt := t0 1
  if positions.card = 0 then
    pure (rt, [])
  else if positions.card < canopyModeThreshold then
    let sibRows ← queryList (fun idx : Index => queryBottomSibs heap idx.val) (positions.sort (· ≤ ·))
    let slotFn : Nat → Digest := fun u =>
      if hu : u < 16 then capFn ⟨u, hu⟩
      else
        let k := (u - 16) / 21
        let p := (u - 16) % 21
        if hk : k < positions.card then
          let idx := (positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)
          if p = 0 then salt idx
          else ((sibRows[k]?).getD [])[p - 1]?.getD 0
        else 0
    pure (rt, (List.range (32 * (16 + 21 * positions.card))).map fun off =>
      digestByte (slotFn (off / 32)) (off % 32))
  else
    let pf ← queryProveUpperMode1 positions y t0
    let sibRows ← queryList (fun idx : Index => queryBottomSibs heap idx.val) (positions.sort (· ≤ ·))
    let t := (touchedCaps positions).length
    let slotFn : Nat → Digest := fun u =>
      if u < t + 6662 then upperMode1Slot t pf u
      else
        let k := (u - (t + 6662)) / 21
        let p := (u - (t + 6662)) % 21
        if hk : k < positions.card then
          let idx := (positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)
          if p = 0 then salt idx
          else ((sibRows[k]?).getD [])[p - 1]?.getD 0
        else 0
    pure (rt, (List.range (32 * (t + 6662 + 21 * positions.card))).map fun off =>
      digestByte (slotFn (off / 32)) (off % 32))

/-- Public query budget of `queryCanopyTranscript` when each `heap` node costs `B` queries. -/
def canopyTranscriptBudget (qLen B : Nat) : Nat :=
  (16 + 20 * qLen) * B + 152

theorem queryCanopyTranscript_bound (heap : Nat → OracleComp World Digest) (B : Nat)
    (hB : ∀ node, PublicQueryBound (heap node) B)
    (salt : Index → Digest) (positions : Positions) :
    PublicQueryBound (queryCanopyTranscript heap salt positions)
      (canopyTranscriptBudget positions.card B) := by
  have hcaps : PublicQueryBound (queryList (fun v : Fin 16 => heap (16 + v.val)) (List.finRange 16)) (16 * B) := by
    simpa only [List.length_finRange] using queryList_bound _ B (fun v => hB (16 + v.val)) (List.finRange 16)
  have hsib : ∀ idx : Index, PublicQueryBound (queryBottomSibs heap idx.val) (20 * B) := fun idx => by
    simpa only [queryBottomSibs, List.length_range, vcrBottomDepth] using
      queryList_bound _ B (fun _ => hB _) (List.range vcrBottomDepth)
  have hsibs : PublicQueryBound (queryList (fun idx : Index => queryBottomSibs heap idx.val) (positions.sort (· ≤ ·)))
      (positions.card * (20 * B)) := by
    simpa only [Finset.length_sort] using queryList_bound _ (20 * B) hsib (positions.sort (· ≤ ·))
  unfold queryCanopyTranscript
  apply PublicQueryBound.mono (budget := 16 * B + (63 + (89 + (positions.card * (20 * B) + 0))))
  · refine public_query_bound_bind hcaps fun capList => ?_
    dsimp only
    let y0 : Fin 16 → GF256 := fun v => ⟨(capList[v.val]?).getD 0⟩
    have h63 : 2 * bfCodeLen (0 + 1) - 1 = 63 := by unfold bfCodeLen; decide
    have ht0 : PublicQueryBound (queryCosetTree 0 (by omega) (bfEncode 0 y0)) 63 := by
      rw [← h63]; exact queryCosetTree_bound 0 (by omega) (bfEncode 0 y0)
    refine public_query_bound_bind ht0 fun t0 => ?_
    split_ifs
    · exact PublicQueryBound.mono trivial (Nat.zero_le _)
    · apply PublicQueryBound.mono (budget := positions.card * (20 * B) + 0)
      · exact public_query_bound_bind hsibs fun _ => trivial
      · omega
    · refine public_query_bound_bind (queryProveUpperMode1_bound positions _ t0) fun _ => ?_
      exact public_query_bound_bind hsibs fun _ => trivial
  · unfold canopyTranscriptBudget
    rw [Nat.add_mul]
    have hmul : positions.card * (20 * B) = 20 * positions.card * B := by ring
    omega

theorem queryCanopyTranscript_reference (oracle : Oracle) (heap : Nat → OracleComp World Digest)
    (values : Nat → Digest)
    (hheap : ∀ node, 0 < node → node < 2 * LENGTH → fixedOracleRun oracle (heap node) = pure (values node))
    (salt : Index → Digest) (positions : Positions) :
    fixedOracleRun oracle (queryCanopyTranscript heap salt positions) =
      let y : Fin 16 → GF256 := fun v => ⟨values (16 + v.val)⟩
      pure (cosetTreeRoot oracle.compression 0 (by decide) (bfEncode 0 y),
            serializeCanopyProof (proveUpperMode1 oracle.compression positions y) values salt positions) := by
  unfold queryCanopyTranscript
  have hcaps := queryList_reference oracle (fun v : Fin 16 => heap (16 + v.val))
    (fun v : Fin 16 => values (16 + v.val)) (List.finRange 16)
    (fun v _ => hheap (16 + v.val) (by omega) (by change 16 + v.val < 2 * 16777216; omega))
  rw [fixed_oracle_run_bind, hcaps, pure_bind]
  dsimp only
  have hcapFn : (fun v : Fin 16 => (((List.finRange 16).map fun v : Fin 16 => values (16 + v.val))[v.val]?).getD 0) =
      (fun v : Fin 16 => values (16 + v.val)) := by
    funext v
    rw [list_map_finRange_getElem? _ v.val v.isLt]; rfl
  have hcapAt : ∀ (u : Nat) (hu : u < 16),
      (((List.finRange 16).map fun v : Fin 16 => values (16 + v.val))[u]?).getD 0 = values (16 + u) := by
    intro u hu
    rw [list_map_finRange_getElem? _ u hu]; rfl
  have hbfEq : (fun v : Fin (bfMsgLen 0) =>
      (⟨(((List.finRange 16).map fun v : Fin 16 => values (16 + v.val))[v.val]?).getD 0⟩ : GF256)) =
      (fun v : Fin (bfMsgLen 0) => ⟨values (16 + v.val)⟩) := by
    funext v; exact congrArg GF256.mk (hcapAt v.val v.isLt)
  have hyFn : (fun v : Fin 16 =>
      (⟨(((List.finRange 16).map fun v : Fin 16 => values (16 + v.val))[v.val]?).getD 0⟩ : GF256)) =
      (fun v : Fin 16 => ⟨values (16 + v.val)⟩) := by
    funext v; exact congrArg GF256.mk (hcapAt v.val v.isLt)
  erw [hbfEq]
  set y : Fin 16 → GF256 := fun v => ⟨values (16 + v.val)⟩
  rcases queryCosetTree_reference oracle 0 (by omega) (bfEncode 0 y) with ⟨t0, ht0_run, ht0_eq⟩
  rw [fixed_oracle_run_bind]
  erw [ht0_run]
  rw [pure_bind]
  have hrt0 : t0 1 = cosetTreeRoot oracle.compression 0 (by decide) (bfEncode 0 y) :=
    ht0_eq 1 (by decide) (by unfold bfCodeLen; decide)
  have hsibs : fixedOracleRun oracle
      (queryList (fun idx : Index => queryBottomSibs heap idx.val) (positions.sort (· ≤ ·))) =
      pure ((positions.sort (· ≤ ·)).map fun idx =>
        (List.range vcrBottomDepth).map fun l => values (((LENGTH + idx.val) / 2 ^ l) ^^^ 1)) := by
    apply queryList_reference
    intro idx _
    unfold queryBottomSibs
    apply queryList_reference
    intro l hl
    have hl20 : l < 20 := List.mem_range.mp hl
    have hpow : 2 ^ l ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpowPos : 0 < 2 ^ l := by positivity
    have hdivLo : 32 ≤ (LENGTH + idx.val) / 2 ^ l :=
      (Nat.le_div_iff_mul_le hpowPos).mpr (by change 32 * 2 ^ l ≤ 2 ^ 24 + idx.val; omega)
    have hdivHi : (LENGTH + idx.val) / 2 ^ l < 2 * LENGTH :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (by have := idx.isLt; omega)
    have hb := heap_sibling_bounds LENGTH _ (by omega) hdivHi
    exact hheap _ hb.1 hb.2
  unfold serializeCanopyProof
  by_cases hq0 : positions.card = 0
  · simp only [hq0, ↓reduceIte, fixed_oracle_run_pure, hrt0]; rfl
  · simp only [hq0, ↓reduceIte]
    by_cases hM0 : positions.card < canopyModeThreshold
    · simp only [hM0, ↓reduceIte]
      rw [fixed_oracle_run_bind, hsibs, pure_bind, fixed_oracle_run_pure]
      apply congrArg pure
      refine Prod.ext hrt0 ?_
      apply List.map_congr_left; intro off hoff
      have hoffLt := List.mem_range.mp hoff
      apply congrArg (fun d => digestByte d (off % 32))
      unfold mode0ProofSlot
      by_cases hu16 : off / 32 < 16
      · simp only [hu16, ↓reduceIte, ↓reduceDIte]
        exact hcapAt (off / 32) hu16
      · simp only [hu16, ↓reduceIte, ↓reduceDIte]
        unfold bottomRecordSlot
        have hk : (off / 32 - 16) / 21 < positions.card := by omega
        have hp : (off / 32 - 16) % 21 < 21 := Nat.mod_lt _ (by decide)
        rw [dite_eq_left hk, dite_eq_left hk]
        by_cases hp0 : (off / 32 - 16) % 21 = 0
        · simp [hp0]
        · simp only [hp0, ↓reduceIte]
          have hkLen : (off / 32 - 16) / 21 < (positions.sort (· ≤ ·)).length := by
            rw [Finset.length_sort]; exact hk
          have hl : (off / 32 - 16) % 21 - 1 < vcrBottomDepth := by unfold vcrBottomDepth; omega
          simp only [List.getElem?_map, List.getElem?_eq_getElem hkLen, Option.map_some, Option.getD_some,
            List.getElem?_range hl]
    · simp only [hM0, ↓reduceIte]
      rw [fixed_oracle_run_bind]
      erw [queryProveUpperMode1_reference oracle positions y t0 ht0_eq]
      rw [pure_bind, fixed_oracle_run_bind, hsibs, pure_bind, fixed_oracle_run_pure]
      apply congrArg pure
      refine Prod.ext hrt0 ?_
      apply List.map_congr_left; intro off hoff
      have hoffLt := List.mem_range.mp hoff
      apply congrArg (fun d => digestByte d (off % 32))
      unfold mode1ProofSlot
      dsimp only
      by_cases huHdr : off / 32 < (touchedCaps positions).length + 6662
      · simp [huHdr]
      · simp only [huHdr, ↓reduceIte]
        unfold bottomRecordSlot
        have hk : (off / 32 - ((touchedCaps positions).length + 6662)) / 21 < positions.card := by omega
        have hp : (off / 32 - ((touchedCaps positions).length + 6662)) % 21 < 21 := Nat.mod_lt _ (by decide)
        rw [dite_eq_left hk, dite_eq_left hk]
        by_cases hp0 : (off / 32 - ((touchedCaps positions).length + 6662)) % 21 = 0
        · simp [hp0]
        · simp only [hp0, ↓reduceIte]
          have hkLen : (off / 32 - ((touchedCaps positions).length + 6662)) / 21 < (positions.sort (· ≤ ·)).length := by
            rw [Finset.length_sort]; exact hk
          have hl : (off / 32 - ((touchedCaps positions).length + 6662)) % 21 - 1 < vcrBottomDepth := by unfold vcrBottomDepth; omega
          simp only [List.getElem?_map, List.getElem?_eq_getElem hkLen, Option.map_some, Option.getD_some,
            List.getElem?_range hl]

/-! ## 5. Single-Leaf Isolation, Hybrid, & Two-Stage Game Reduction -/

/-- Query one 8-block salted leaf (`8` queries). -/
def queryLeaf (message : Message) (salt : Index → Digest) (index : Nat) : OracleComp World Digest :=
  if inside : index < LENGTH then
    hashBlocks ((List.range 8).map fun block => (message ⟨index, inside⟩).extractLsb' (256 * block) 256)
      (salt ⟨index, inside⟩)
  else pure 0

def queryLeafExcept (message : Message) (salt : Index → Digest) (hidden : Index)
    (digest : Digest) (index : Nat) : OracleComp World Digest :=
  if index = hidden.val then pure digest else queryLeaf message salt index

def leafValues (compress : Compression) (message : Message) (salt : Index → Digest)
    (index : Nat) : Digest :=
  if inside : index < LENGTH then leafDigest compress (salt ⟨index, inside⟩) (message ⟨index, inside⟩)
  else 0

def leafValuesExcept (compress : Compression) (message : Message) (salt : Index → Digest)
    (hidden : Index) (digest : Digest) (index : Nat) : Digest :=
  if index = hidden.val then digest else leafValues compress message salt index

private lemma queryLeaf_bound (message : Message) (salt : Index → Digest) (index : Nat) :
    PublicQueryBound (queryLeaf message salt index) 8 := by
  unfold queryLeaf
  split
  · rename_i inside
    have h := hash_blocks_bound
      ((List.range 8).map fun block => (message ⟨index, inside⟩).extractLsb' (256 * block) 256)
      (salt ⟨index, inside⟩)
    simp only [List.length_map, List.length_range] at h
    exact h
  · trivial

private lemma queryLeafExcept_bound (message : Message) (salt : Index → Digest)
    (hidden : Index) (digest : Digest) (index : Nat) :
    PublicQueryBound (queryLeafExcept message salt hidden digest index) 8 := by
  unfold queryLeafExcept
  split
  · trivial
  · exact queryLeaf_bound message salt index

private lemma queryLeaf_reference (oracle : Oracle) (message : Message) (salt : Index → Digest)
    (index : Nat) :
    fixedOracleRun oracle (queryLeaf message salt index) =
      pure (leafValues oracle.compression message salt index) := by
  unfold queryLeaf leafValues
  split
  · have h := fixed_hash_blocks oracle
      ((List.range 8).map fun block => (message ⟨index, by assumption⟩).extractLsb' (256 * block) 256)
      (salt ⟨index, by assumption⟩) pure
    simpa only [bind_pure, List.foldl_map, fixed_oracle_run_pure, leafDigest] using h
  · exact fixed_oracle_run_pure _ _

private lemma queryLeafExcept_reference (oracle : Oracle) (message : Message) (salt : Index → Digest)
    (hidden : Index) (digest : Digest) (index : Nat) :
    fixedOracleRun oracle (queryLeafExcept message salt hidden digest index) =
      pure (leafValuesExcept oracle.compression message salt hidden digest index) := by
  unfold queryLeafExcept leafValuesExcept
  split
  · exact fixed_oracle_run_pure _ _
  · exact queryLeaf_reference oracle message salt index

private lemma leafValuesExcept_update (compress : Compression) (message : Message)
    (salt : Index → Digest) (hidden : Index) (value : Entry) (fresh : Digest) :
    leafValuesExcept compress message salt hidden (leafDigest compress fresh value) =
      leafValues compress (Function.update message hidden value) (Function.update salt hidden fresh) := by
  funext index
  unfold leafValuesExcept leafValues
  by_cases same : index = hidden.val
  · subst same
    simp only [dite_eq_left hidden.isLt, Function.update_self, ↓reduceIte]
  · rw [ite_eq_right same]
    split
    · rename_i inside
      have hne : (⟨index, inside⟩ : Index) ≠ hidden := fun h => same (congrArg Fin.val h)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    · rfl

noncomputable def queryActualTranscript (message : Message) (salt : Index → Digest)
    (positions : Positions) : OracleComp World (Commitment × Proof) :=
  queryCanopyTranscript (queryHeap LENGTH (queryLeaf message salt) LOG_LENGTH) salt positions

noncomputable def queryTranscriptExcept (message : Message) (salt : Index → Digest)
    (positions : Positions) (hidden : Index) (digest : Digest) : OracleComp World (Commitment × Proof) :=
  queryCanopyTranscript (queryHeap LENGTH (queryLeafExcept message salt hidden digest) LOG_LENGTH)
    (Function.update salt hidden 0) positions

attribute [local irreducible] heapQueryBudget queryHeap queryCanopyTranscript

private lemma queryActualTranscript_reference (oracle : Oracle) (message : Message)
    (salt : Index → Digest) (positions : Positions) :
    fixedOracleRun oracle (queryActualTranscript message salt positions) =
      pure (canopyRefTranscript oracle.compression message salt positions) := by
  have correct (node : Nat) (pos : 0 < node) (inside : node < 2 * LENGTH) :=
    query_heap_reference oracle LENGTH (queryLeaf message salt)
      (leafValues oracle.compression message salt) (queryLeaf_reference oracle message salt)
      LOG_LENGTH node pos inside (by
        change LENGTH ≤ LENGTH * node
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left LENGTH pos)
  exact queryCanopyTranscript_reference oracle _ _ correct salt positions

private lemma queryTranscriptExcept_bound (message : Message) (salt : Index → Digest)
    (positions : Positions) (hidden : Index) (digest : Digest) :
    PublicQueryBound (queryTranscriptExcept message salt positions hidden digest)
      (canopyTranscriptBudget positions.card (heapQueryBudget 8 LOG_LENGTH)) := by
  unfold queryTranscriptExcept
  apply queryCanopyTranscript_bound
  intro node
  exact query_heap_bound LENGTH _ 8 (queryLeafExcept_bound message salt hidden digest) LOG_LENGTH node

private lemma queryTranscriptExcept_hidden_update (oracle : Oracle) (message : Message)
    (salt : Index → Digest) (positions : Positions) (hidden : Index) (unopened : hidden ∉ positions)
    (value : Entry) (fresh : Digest) :
    fixedOracleRun oracle
      (queryTranscriptExcept message salt positions hidden (leafDigest oracle.compression fresh value)) =
      pure (canopyRefTranscript oracle.compression
        (Function.update message hidden value) (Function.update salt hidden fresh) positions) := by
  have correct (node : Nat) (pos : 0 < node) (inside : node < 2 * LENGTH) :=
    query_heap_reference oracle LENGTH _ _
      (queryLeafExcept_reference oracle message salt hidden (leafDigest oracle.compression fresh value))
      LOG_LENGTH node pos inside (by
        change LENGTH ≤ LENGTH * node
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left LENGTH pos)
  rw [queryTranscriptExcept, queryCanopyTranscript_reference oracle _ _ correct,
      leafValuesExcept_update]
  dsimp only
  unfold canopyRefTranscript
  dsimp only
  rw [serializeCanopyProof_hidden_salt _ _ salt positions hidden unopened 0,
      serializeCanopyProof_hidden_salt _ _ salt positions hidden unopened fresh]
  rfl

private theorem uniform_coordinate_bind {D R α : Type} [DecidableEq D] [Finite D] [Finite R]
    [Nonempty R] [SampleableType R] [SampleableType (D → R)]
    (index : D) (next : (D → R) → ProbComp α) :
    𝒟[do let values ← $ᵗ (D → R)
         let value ← $ᵗ R
         next (Function.update values index value)] =
    𝒟[do let values ← $ᵗ (D → R); next values] := by
  have marginal : 𝒟[do let value ← $ᵗ R
                        let values ← $ᵗ (D → R)
                        pure (Function.update values index value)] = 𝒟[$ᵗ (D → R)] := by
    simpa only [bind_pure] using evalDist_uniformSample_bind_update_map
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample index
      (fun values : D → R => values)
  trans 𝒟[do let value ← $ᵗ R
              let values ← $ᵗ (D → R)
              next (Function.update values index value)]
  · exact distribution_bind_comm _ _ _
  · trans 𝒟[(do let value ← $ᵗ R
                let values ← $ᵗ (D → R)
                pure (Function.update values index value)) >>= next]
    · simp only [bind_assoc, pure_bind]
    · rw [evalDist_bind_of_discrete, marginal, ← evalDist_bind_of_discrete]

noncomputable def observeTranscript {α : Type} (oracle : Oracle) (message : Message)
    (salt : Index → Digest) (positions : Positions)
    (observe : Commitment → Proof → OracleComp World α) : ProbComp α :=
  let transcript := canopyRefTranscript oracle.compression message salt positions
  fixedOracleRun oracle (observe transcript.1 transcript.2)

noncomputable def referenceObservation {α : Type} (permutation : Perm) (cache : CompressionCache)
    (message : Message) (positions : Positions)
    (observe : Commitment → Proof → OracleComp World α) : ProbComp α := do
  let table ← $ᵗ Compression
  let salt ← $ᵗ (Index → Digest)
  observeTranscript ⟨tableExtending cache table, permutation⟩ message salt positions observe

noncomputable def observeExcept {α : Type} (message : Message) (salt : Index → Digest)
    (positions : Positions) (hidden : Index)
    (observe : Commitment → Proof → OracleComp World α) (digest : Digest) : OracleComp World α := do
  let transcript ← queryTranscriptExcept message salt positions hidden digest
  observe transcript.1 transcript.2

private lemma observeExcept_bound {α : Type} (message : Message) (salt : Index → Digest)
    (positions : Positions) (hidden : Index) (observe : Commitment → Proof → OracleComp World α)
    (budget : Nat) (bounded : ∀ root proof, PublicQueryBound (observe root proof) budget)
    (digest : Digest) :
    PublicQueryBound (observeExcept message salt positions hidden observe digest)
      (canopyTranscriptBudget positions.card (heapQueryBudget 8 LOG_LENGTH) + budget) :=
  public_query_bound_bind (queryTranscriptExcept_bound message salt positions hidden digest)
    (fun tr => bounded tr.1 tr.2)

private lemma observeExcept_reference {α : Type} (oracle : Oracle) (message : Message)
    (salt : Index → Digest) (positions : Positions) (hidden : Index) (unopened : hidden ∉ positions)
    (observe : Commitment → Proof → OracleComp World α) (value : Entry) (fresh : Digest) :
    fixedOracleRun oracle
      (observeExcept message salt positions hidden observe (leafDigest oracle.compression fresh value)) =
      observeTranscript oracle (Function.update message hidden value)
        (Function.update salt hidden fresh) positions observe := by
  rw [observeExcept, fixed_oracle_run_bind,
      queryTranscriptExcept_hidden_update oracle message salt positions hidden unopened, pure_bind]
  rfl

private lemma referenceObservation_update {α : Type} (permutation : Perm) (cache : CompressionCache)
    (message : Message) (positions : Positions) (observe : Commitment → Proof → OracleComp World α)
    (hidden : Index) (unopened : hidden ∉ positions) (value : Entry) :
    𝒟[referenceObservation permutation cache (Function.update message hidden value) positions observe] =
      𝒟[do let salt ← $ᵗ (Index → Digest)
           let table ← $ᵗ Compression
           let fresh ← $ᵗ Digest
           fixedOracleRun ⟨tableExtending cache table, permutation⟩
             (observeExcept message salt positions hidden observe
               (leafDigest (tableExtending cache table) fresh value))] := by
  have hsplit :
      𝒟[referenceObservation permutation cache (Function.update message hidden value) positions observe] =
        𝒟[do let salt ← $ᵗ (Index → Digest)
             let table ← $ᵗ Compression
             let fresh ← $ᵗ Digest
             observeTranscript ⟨tableExtending cache table, permutation⟩
               (Function.update message hidden value)
               (Function.update salt hidden fresh) positions observe] := by
    unfold referenceObservation
    trans 𝒟[do let table ← $ᵗ Compression
                let salt ← $ᵗ (Index → Digest)
                let fresh ← $ᵗ Digest
                observeTranscript ⟨tableExtending cache table, permutation⟩
                  (Function.update message hidden value)
                  (Function.update salt hidden fresh) positions observe]
    · apply _root_.evalDist_bind_congr; intro table
      exact (uniform_coordinate_bind hidden (fun salt =>
        observeTranscript ⟨tableExtending cache table, permutation⟩
          (Function.update message hidden value) salt positions observe)).symm
    · exact distribution_bind_comm _ _ _
  rw [hsplit]
  apply _root_.evalDist_bind_congr; intro salt
  apply _root_.evalDist_bind_congr; intro table
  apply _root_.evalDist_bind_congr; intro fresh
  rw [observeExcept_reference _ message salt positions hidden unopened]

private lemma referenceObservation_coordinate_distance {α : Type}
    (permutation : Perm) (cache : CompressionCache) (keys : Finset (BitVec 512))
    (covered : ∀ input, cache input ≠ none → input ∈ keys)
    (message : Message) (positions : Positions) (observe : Commitment → Proof → OracleComp World α)
    (budget : Nat) (bounded : ∀ root proof, PublicQueryBound (observe root proof) budget)
    (hidden : Index) (unopened : hidden ∉ positions) (left right : Entry) :
    measureTVDist
      (referenceObservation permutation cache (Function.update message hidden left) positions observe)
      (referenceObservation permutation cache (Function.update message hidden right) positions observe) ≤
      16 * ((keys.card + (canopyTranscriptBudget positions.card (heapQueryBudget 8 LOG_LENGTH) + budget) + 8 : Nat) : ℝ) / 2 ^ 256 := by
  have distance := measureTVDist_bind_left_le_of_forall_le ($ᵗ (Index → Digest))
    (fun salt => do
      let table ← $ᵗ Compression
      let fresh ← $ᵗ Digest
      fixedOracleRun ⟨tableExtending cache table, permutation⟩
        (observeExcept message salt positions hidden observe (leafDigest (tableExtending cache table) fresh left)))
    (fun salt => do
      let table ← $ᵗ Compression
      let fresh ← $ᵗ Digest
      fixedOracleRun ⟨tableExtending cache table, permutation⟩
        (observeExcept message salt positions hidden observe (leafDigest (tableExtending cache table) fresh right)))
    (by positivity) (fun salt => cached_leaf_indistinguishable permutation cache keys covered left right
      (observeExcept message salt positions hidden observe)
      (canopyTranscriptBudget positions.card (heapQueryBudget 8 LOG_LENGTH) + budget)
      (observeExcept_bound message salt positions hidden observe budget bounded))
  simpa only [measureTVDist, referenceObservation_update permutation cache message positions observe hidden unopened]
    using distance

private def hybridMessage (left right : Message) (indices : List Index) : Message :=
  fun i => if i ∈ indices then right i else left i

private lemma referenceObservation_distance {α : Type}
    (permutation : Perm) (cache : CompressionCache) (keys : Finset (BitVec 512))
    (covered : ∀ input, cache input ≠ none → input ∈ keys)
    (left right : Message) (positions : Positions)
    (agree : ∀ index ∈ positions, left index = right index)
    (observe : Commitment → Proof → OracleComp World α)
    (budget : Nat) (bounded : ∀ root proof, PublicQueryBound (observe root proof) budget) :
    measureTVDist (referenceObservation permutation cache left positions observe)
      (referenceObservation permutation cache right positions observe) ≤
      (LENGTH : ℝ) *
        (16 * ((keys.card + (canopyTranscriptBudget positions.card (heapQueryBudget 8 LOG_LENGTH) + budget) + 8 : Nat) : ℝ) / 2 ^ 256) := by
  let loss : ℝ := 16 * ((keys.card + (canopyTranscriptBudget positions.card (heapQueryBudget 8 LOG_LENGTH) + budget) + 8 : Nat) : ℝ) / 2 ^ 256
  have hnonneg : 0 ≤ loss := by positivity
  have hhyb : ∀ indices : List Index,
      measureTVDist (referenceObservation permutation cache left positions observe)
        (referenceObservation permutation cache (hybridMessage left right indices) positions observe) ≤
        (indices.length : ℝ) * loss := by
    intro indices
    induction indices with
    | nil =>
      have hnil : hybridMessage left right [] = left := by funext i; simp [hybridMessage]
      simp only [hnil, measureTVDist_self, List.length_nil, Nat.cast_zero, zero_mul, le_refl]
    | cons index indices ih =>
      have hcons : hybridMessage left right (index :: indices) =
          Function.update (hybridMessage left right indices) index (right index) := by
        funext j
        by_cases h : j = index
        · subst h; simp [hybridMessage]
        · simp [hybridMessage, h]
      have hstep : measureTVDist
          (referenceObservation permutation cache (hybridMessage left right indices) positions observe)
          (referenceObservation permutation cache (hybridMessage left right (index :: indices)) positions observe) ≤ loss := by
        rw [hcons]
        by_cases opened : index ∈ positions
        · have same : right index = hybridMessage left right indices index := by
            unfold hybridMessage
            split_ifs
            · rfl
            · exact (agree index opened).symm
          rw [same, Function.update_eq_self, measureTVDist_self]
          exact hnonneg
        · have hch := referenceObservation_coordinate_distance permutation cache keys covered
            (hybridMessage left right indices) positions observe budget bounded index opened
            (hybridMessage left right indices index) (right index)
          simpa only [Function.update_eq_self] using hch
      refine ((measureTVDist_triangle _ _ _).trans (add_le_add ih hstep)).trans ?_
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
  have hall : hybridMessage left right (Finset.univ.toList : List Index) = right := by
    funext i; simp [hybridMessage]
  have hres := hhyb (Finset.univ.toList : List Index)
  simpa only [hall, Finset.length_toList, Finset.card_univ, Index, Fintype.card_fin] using hres

/-! ## 6. Staged Compression Sampling & Main Theorem (`submission_hiding`) -/

private theorem staged_compression_sampling (permutation : Perm) {α β : Type}
    (first : OracleComp World α) (next : α → OracleComp World β) :
    𝒟[do let table ← $ᵗ Compression
         fixedOracleRun ⟨table, permutation⟩ (first >>= next)] =
    𝒟[do let (value, cache) ← compressionRun permutation first ∅
         let table ← $ᵗ Compression
         fixedOracleRun ⟨tableExtending cache table, permutation⟩ (next value)] := by
  rw [← compression_sampling_empty]
  have hbind : compressionRun permutation (first >>= next) ∅ =
      (compressionRun permutation first ∅ >>= fun r => compressionRun permutation (next r.1) r.2) := by
    simp only [compressionRun, simulateQ_bind, StateT.run_bind]
  rw [hbind, map_bind]
  apply _root_.evalDist_bind_congr
  intro result
  cases result with
  | mk value cache => exact compression_sampling_equivalence permutation (next value) cache

private theorem compression_cache_covered (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (bounded : PublicQueryBound computation budget) (cache : CompressionCache)
    (known : Finset CompressionSpec.Domain) (covered : ∀ key, cache key ≠ none → key ∈ known)
    (result : α × CompressionCache)
    (reached : result ∈ support (compressionRun permutation computation cache)) :
    ∃ keys : Finset CompressionSpec.Domain, keys.card ≤ known.card + budget ∧
      ∀ key, result.2 key ≠ none → key ∈ keys := by
  classical
  induction computation using OracleComp.inductionOn generalizing budget cache known result with
  | pure value =>
    rw [compression_run_pure] at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    subst result
    exact ⟨known, by omega, covered⟩
  | query_bind query next ih =>
    change Oracle.callCost query ≤ budget ∧
      (∀ answer, PublicQueryBound (next answer) (budget - Oracle.callCost query)) at bounded
    rcases query with coins | publicQuery
    · rw [compression_run_private] at reached
      obtain ⟨answer, _, reached⟩ := (mem_support_bind_iff _ _ _).mp reached
      exact ih answer budget (by simpa only [Oracle.callCost, Nat.sub_zero] using bounded.2 answer)
        cache known covered result reached
    · have positive : 1 ≤ budget := bounded.1
      have tails : ∀ answer, PublicQueryBound (next answer) (budget - 1) := bounded.2
      rcases publicQuery with input | permQuery
      · rw [compression_run_compress] at reached
        cases cached : cache input with
        | some answer =>
          rw [cached] at reached
          obtain ⟨keys, size, covers⟩ := ih answer (budget - 1) (tails answer) cache known covered result reached
          exact ⟨keys, by omega, covers⟩
        | none =>
          rw [cached] at reached
          obtain ⟨answer, _, reached⟩ := (mem_support_bind_iff _ _ _).mp reached
          have nextCovered : ∀ key, (cache.cacheQuery input answer) key ≠ none →
              key ∈ insert input known := by
            intro key populated
            by_cases same : key = input
            · exact same ▸ Finset.mem_insert_self _ _
            · rw [QueryCache.cacheQuery_of_ne _ _ same] at populated
              exact Finset.mem_insert_of_mem (covered key populated)
          obtain ⟨keys, size, covers⟩ := ih answer (budget - 1) (tails answer)
            (cache.cacheQuery input answer) (insert input known) nextCovered result reached
          have inserted := Finset.card_insert_le input known
          exact ⟨keys, by omega, covers⟩
      · rcases permQuery with input | input
        · rw [compression_run_permute] at reached
          obtain ⟨keys, size, covers⟩ := ih _ (budget - 1) (tails _) cache known covered result reached
          exact ⟨keys, by omega, covers⟩
        · rw [compression_run_inverse] at reached
          obtain ⟨keys, size, covers⟩ := ih _ (budget - 1) (tails _) cache known covered result reached
          exact ⟨keys, by omega, covers⟩

private theorem first_stage_cache_bound (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (bounded : PublicQueryBound computation budget) (result : α × CompressionCache)
    (reached : result ∈ support (compressionRun permutation computation ∅)) :
    ∃ keys : Finset CompressionSpec.Domain, keys.card ≤ budget ∧
      ∀ key, result.2 key ≠ none → key ∈ keys := by
  have h := compression_cache_covered permutation computation budget bounded ∅ ∅ (by simp) result reached
  simpa only [Finset.card_empty, Nat.zero_add] using h

noncomputable def referenceContinuation {α : Type} (message : Message) (positions : Positions)
    (observe : Commitment → Proof → OracleComp World α) : OracleComp World α := do
  let salt ← (liftM ($ᵗ (Index → Digest)) : OracleComp World (Index → Digest))
  let transcript ← queryActualTranscript message salt positions
  observe transcript.1 transcript.2

private lemma referenceContinuation_run {α : Type} (oracle : Oracle) (message : Message)
    (positions : Positions) (observe : Commitment → Proof → OracleComp World α) :
    fixedOracleRun oracle (referenceContinuation message positions observe) =
      (($ᵗ (Index → Digest)) >>= fun salt => observeTranscript oracle message salt positions observe) := by
  rw [referenceContinuation, fixed_oracle_run_bind, fixed_oracle_run_coins]
  apply bind_congr; intro salt
  rw [fixed_oracle_run_bind, queryActualTranscript_reference, pure_bind]
  rfl

noncomputable def referenceExperiment {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (selectSecond : Bool) :
    OracleComp World Output := do
  let challenge ← adversary.choose
  referenceContinuation (if selectSecond then challenge.message₁ else challenge.message₀)
    challenge.positions (adversary.observe challenge.aux)

noncomputable def stagedHiding {State Output : Type} {openingSize : Nat} (permutation : Perm)
    (adversary : Hiding.HidingAdversary State Output openingSize) (selectSecond : Bool) : ProbComp Output := do
  let (challenge, cache) ← compressionRun permutation adversary.choose ∅
  referenceObservation permutation cache
    (if selectSecond then challenge.message₁ else challenge.message₀)
    challenge.positions (adversary.observe challenge.aux)

private theorem hiding_staged_distribution {State Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary State Output openingSize) (selectSecond : Bool) :
    𝒟[Hiding.runHiding (Hiding.hidingExperiment submission.scheme adversary selectSecond)] =
      𝒟[($ᵗ Perm) >>= fun permutation => stagedHiding permutation adversary selectSecond] := by
  have hfixed : ∀ oracle : Oracle,
      𝒟[fixedOracleRun oracle (Hiding.hidingExperiment submission.scheme adversary selectSecond)] =
        𝒟[fixedOracleRun oracle (referenceExperiment adversary selectSecond)] := by
    intro oracle
    have hexp : Hiding.hidingExperiment submission.scheme adversary selectSecond =
        (do let challenge ← adversary.choose
            let message := if selectSecond then challenge.message₁ else challenge.message₀
            let (root, proof) ← honestTranscript message challenge.positions
            adversary.observe challenge.aux root proof) := by
      simp only [Hiding.hidingExperiment, honestTranscript, bind_assoc, pure_bind]
    rw [hexp, referenceExperiment, fixed_oracle_run_bind, fixed_oracle_run_bind]
    apply _root_.evalDist_bind_congr; intro challenge
    rw [fixed_oracle_run_bind, honest_transcript_distribution, bind_assoc, referenceContinuation_run]
    simp only [pure_bind]
    exact splitSalts_uniform_bind (fun salt => observeTranscript oracle
      (if selectSecond then challenge.message₁ else challenge.message₀)
      salt challenge.positions (adversary.observe challenge.aux))
  have hrun : 𝒟[Hiding.runHiding (Hiding.hidingExperiment submission.scheme adversary selectSecond)] =
      𝒟[Oracle.sample >>= fun oracle => fixedOracleRun oracle (referenceExperiment adversary selectSecond)] := by
    unfold Hiding.runHiding
    apply _root_.evalDist_bind_congr; intro oracle
    have hsame : (do let (output, _) ← oracle.run (Hiding.hidingExperiment submission.scheme adversary selectSecond)
                     pure output) =
        fixedOracleRun oracle (Hiding.hidingExperiment submission.scheme adversary selectSecond) := by
      unfold fixedOracleRun
      rw [map_eq_bind_pure_comp]
      apply bind_congr; intro r; cases r; rfl
    rw [hsame]
    exact hfixed oracle
  rw [hrun]
  simp only [Oracle.sample, bind_assoc, pure_bind]
  trans 𝒟[do let permutation ← $ᵗ Perm
              let table ← $ᵗ Compression
              fixedOracleRun ⟨table, permutation⟩ (referenceExperiment adversary selectSecond)]
  · exact distribution_bind_comm _ _ _
  · apply _root_.evalDist_bind_congr; intro permutation
    rw [referenceExperiment, staged_compression_sampling]
    unfold stagedHiding referenceObservation
    apply _root_.evalDist_bind_congr; intro result
    cases result with
    | mk challenge cache =>
      apply _root_.evalDist_bind_congr; intro table
      rw [referenceContinuation_run]

private theorem staged_observe_query_bound {State Output : Type} {openingSize budget : Nat}
    (permutation : Perm) (adversary : Hiding.HidingAdversary State Output openingSize)
    (bounded : Hiding.QueryBound adversary budget)
    (result : Hiding.HidingChallenge State openingSize × CompressionCache)
    (reached : result ∈ support (compressionRun permutation adversary.choose ∅))
    (root : Commitment) (proof : Proof) :
    PublicQueryBound (adversary.observe result.1.aux root proof) budget := by
  have projected : result.1 ∈ support
      ((simulateQ (compressionHandler permutation) adversary.choose).run' ∅) := by
    rw [StateT.run'_eq, support_map]
    exact ⟨result, reached, rfl⟩
  have possible := support_simulateQ_run'_subset (compressionHandler permutation) adversary.choose ∅ projected
  have instrumented : result.1 ∈ support (Prod.fst <$> Hiding.counted adversary.choose) := by
    have projection : Prod.fst <$> Hiding.counted adversary.choose = adversary.choose :=
      fst_map_costDist adversary.choose ⟨Oracle.callCost⟩
    rw [projection]
    exact possible
  rw [support_map] at instrumented
  obtain ⟨⟨challenge, calls⟩, counted, equal⟩ := instrumented
  change challenge = result.1 at equal
  subst challenge
  exact (hiding_observe_query_bound adversary bounded (result.1, calls) counted root proof).mono
    (Nat.sub_le _ _)

private theorem canopy_hiding_loss_le_target (positions : Positions) (known budget : Nat)
    (knownBound : known ≤ budget) :
    (LENGTH : ℝ) *
      (16 * ((known + (canopyTranscriptBudget positions.card (heapQueryBudget 8 LOG_LENGTH) + budget) + 8 : Nat) : ℝ) / 2 ^ 256) ≤
      ((budget : ℝ) + 1) / 2 ^ HIDING_SECURITY_BITS := by
  have cardinal : positions.card ≤ LENGTH := by
    simpa only [Index, Fintype.card_fin] using Finset.card_le_univ positions
  have treeFormula := heap_query_budget_formula 8 LOG_LENGTH
  have treeBound : heapQueryBudget 8 LOG_LENGTH ≤ 9 * LENGTH := by
    change heapQueryBudget 8 LOG_LENGTH + 1 = 9 * LENGTH at treeFormula
    omega
  have queryBound : canopyTranscriptBudget positions.card (heapQueryBudget 8 LOG_LENGTH) ≤
      (16 + 20 * LENGTH) * (9 * LENGTH) + 152 := by
    unfold canopyTranscriptBudget
    have hmul : (16 + 20 * positions.card) * heapQueryBudget 8 LOG_LENGTH ≤
        (16 + 20 * LENGTH) * (9 * LENGTH) :=
      Nat.mul_le_mul (by omega) treeBound
    omega
  have total : known + (canopyTranscriptBudget positions.card (heapQueryBudget 8 LOG_LENGTH) + budget) + 8 ≤
      2 * budget + 2 ^ 57 := by
    have hconst : (16 + 20 * LENGTH) * (9 * LENGTH) + 152 + 8 ≤ 2 ^ 57 := by decide
    omega
  have hnum : (LENGTH : ℝ) * (16 * ((2 * budget + 2 ^ 57 : Nat) : ℝ)) ≤
      (2 : ℝ) ^ 136 * ((budget : ℝ) + 1) := by
    have hL : (LENGTH : ℝ) = (2 : ℝ) ^ 24 := by unfold LENGTH LOG_LENGTH; norm_num
    rw [hL]
    push_cast
    have hc1 : (2 : ℝ) ^ 24 * 16 * 2 ≤ (2 : ℝ) ^ 136 := by
      calc (2 : ℝ) ^ 24 * 16 * 2 = (2 : ℝ) ^ 24 * (2 : ℝ) ^ 4 * (2 : ℝ) ^ 1 := by norm_num
        _ = (2 : ℝ) ^ 29 := by rw [← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ 136 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (2 : ℝ) ^ 24 * (16 * (2 * (budget : ℝ))) ≤ (2 : ℝ) ^ 136 * (budget : ℝ) := by
      have hb : (0 : ℝ) ≤ budget := Nat.cast_nonneg budget
      calc (2 : ℝ) ^ 24 * (16 * (2 * (budget : ℝ)))
          = ((2 : ℝ) ^ 24 * 16 * 2) * (budget : ℝ) := by ring
        _ ≤ (2 : ℝ) ^ 136 * (budget : ℝ) := mul_le_mul_of_nonneg_right hc1 hb
    have h2 : (2 : ℝ) ^ 24 * (16 * (2 : ℝ) ^ 57) ≤ (2 : ℝ) ^ 136 := by
      calc (2 : ℝ) ^ 24 * (16 * (2 : ℝ) ^ 57) = (2 : ℝ) ^ 24 * ((2 : ℝ) ^ 4 * (2 : ℝ) ^ 57) := by norm_num
        _ = (2 : ℝ) ^ 85 := by rw [← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ 136 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hpow256 : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 136 * (2 : ℝ) ^ HIDING_SECURITY_BITS := by
    unfold HIDING_SECURITY_BITS; rw [← pow_add]
  calc
    (LENGTH : ℝ) *
        (16 * ((known + (canopyTranscriptBudget positions.card (heapQueryBudget 8 LOG_LENGTH) + budget) + 8 : Nat) : ℝ) / 2 ^ 256)
      ≤ (LENGTH : ℝ) * (16 * ((2 * budget + 2 ^ 57 : Nat) : ℝ) / 2 ^ 256) := by
        gcongr
    _ = ((LENGTH : ℝ) * (16 * ((2 * budget + 2 ^ 57 : Nat) : ℝ))) / (2 : ℝ) ^ 256 := by ring
    _ ≤ ((2 : ℝ) ^ 136 * ((budget : ℝ) + 1)) / (2 : ℝ) ^ 256 := by
        exact div_le_div_of_nonneg_right hnum (by positivity)
    _ = ((budget : ℝ) + 1) / (2 : ℝ) ^ HIDING_SECURITY_BITS := by
        rw [hpow256, mul_div_mul_left _ _ (by positivity)]

private theorem staged_hiding_distance {State Output : Type} {openingSize budget : Nat}
    (permutation : Perm) (adversary : Hiding.HidingAdversary State Output openingSize)
    (bounded : Hiding.QueryBound adversary budget) :
    measureTVDist (stagedHiding permutation adversary false) (stagedHiding permutation adversary true) ≤
      ((budget : ℝ) + 1) / 2 ^ HIDING_SECURITY_BITS := by
  unfold stagedHiding
  rw [bind_eq_attach_bind (compressionRun permutation adversary.choose ∅)]
  rw [bind_eq_attach_bind (compressionRun permutation adversary.choose ∅)]
  apply measureTVDist_bind_left_le_of_forall_le _ _ _ (by positivity)
  rintro ⟨result, reached⟩
  obtain ⟨keys, size, covered⟩ := first_stage_cache_bound permutation adversary.choose budget
    (hiding_choose_query_bound adversary bounded) result reached
  have agree : ∀ index ∈ result.1.positions, result.1.message₀ index = result.1.message₁ index := by
    intro index member
    exact congrFun result.1.agree ⟨index, member⟩
  have distance := referenceObservation_distance permutation result.2 keys covered
    result.1.message₀ result.1.message₁ result.1.positions agree
    (adversary.observe result.1.aux) budget
    (staged_observe_query_bound permutation adversary bounded result reached)
  exact distance.trans (canopy_hiding_loss_le_target result.1.positions keys.card budget size)

/-- Field 9 of `CommitGolf.Certificate`: statistical hiding of the submitted Phase 2
Canopy RISC-V commitment and opening images at `HIDING_ERROR`. -/
theorem submission_hiding : submission.scheme.Hiding HIDING_ERROR := by
  constructor
  · intro openingSize budget
    unfold HIDING_ERROR
    apply le_min (by norm_num)
    positivity
  · intro openingSize budget _ State Output adversary bounded
    apply le_min (measureTVDist_le_one _ _) ?_
    have distance := measureTVDist_bind_left_le_of_forall_le ($ᵗ Perm)
      (fun permutation => stagedHiding permutation adversary false)
      (fun permutation => stagedHiding permutation adversary true) (by positivity)
      (fun permutation => staged_hiding_distance permutation adversary bounded)
    simpa only [measureTVDist, hiding_staged_distribution] using distance

end CommitGolfCandidate.CanopyHiding
