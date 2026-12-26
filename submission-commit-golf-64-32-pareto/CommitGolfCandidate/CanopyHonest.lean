import CommitGolfCandidate.CommitExec
import CommitGolfCandidate.OpeningExec
import CommitGolfCandidate.CheckExec
import CommitGolfCandidate.Counting

/-! # Canopy Phase 2 Honest Execution & Certificate Bounds

Proves six of the nine `CommitGolf.Certificate` fields directly from the kernel-verified
RV64IM execution theorems `CommitExec.commit_oracle_committed`, `OpeningExec.execute_opening`,
and `CheckExec.execute_check_det` / `CheckExec.scheme_check_eval`:

1. `submission_machine_success` (`MachineSuccess`)
2. `submission_termination` (`Termination`)
3. `submission_completeness` (`Completeness`)
4. `submission_honest_budgets` (`HonestBudgets`)
5. `submission_proof_size` (`ProofSize 299712`)
6. `submission_prover_cycles` (`ProverCycles 3960257368 2222089`)
-/

namespace CommitGolfCandidate.CanopyHonest

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate
open CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.CanopyProximity
open CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubGfMul
open CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.OpeningDispatchBottom
open CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.OpeningExec
open CommitGolfCandidate.CheckSlices
open CommitGolfCandidate.CheckExec

/-! ## 1. Concrete Constants & Arithmetic Lemmas -/

def canopyOpeningBatchCycles : Nat := openMode1Cycles BATCH 16

theorem canopyOpeningBatchCycles_val : canopyOpeningBatchCycles = 2222089 := by
  decide

theorem openMode1Cycles_batch_le (t : Nat) (ht : t ≤ 16) :
    openMode1Cycles BATCH t ≤ canopyOpeningBatchCycles := by
  unfold canopyOpeningBatchCycles openMode1Cycles om1SetupCycles
    om1CapsSteps om1FsCycles om1W0InitSteps
  have h1 : 10 * t ≤ 10 * 16 := Nat.mul_le_mul_left 10 ht
  have h2 : (31 + COMPRESSION_CYCLES) * t ≤ (31 + COMPRESSION_CYCLES) * 16 :=
    Nat.mul_le_mul_left _ ht
  have h3 : (14 + gfMulStepCount) * t ≤ (14 + gfMulStepCount) * 16 :=
    Nat.mul_le_mul_left _ ht
  omega

private theorem trapdoor_size_val : submission.sizes.trapdoor = 32 * (3 * LENGTH) := by
  decide

private theorem proof_size_val : submission.sizes.proof = 213696 + 672 * LENGTH := by
  decide

private theorem open_proof_layout : submission.layout.proof = openProofAddr := rfl

private theorem expectedProofBytes_lt_pow64 (qLen t : Nat) (hq : qLen ≤ LENGTH) (ht : t ≤ 16) :
    expectedProofBytes qLen t < 2 ^ 64 := by
  have hle := expectedProofBytes_le_max qLen t hq ht
  rw [proof_size_val] at hle
  have hL : LENGTH = 2 ^ 24 := rfl
  omega

/-! ## 2. Buffer Serialization Bridges -/

private def byteSum (s : MachineState) (base count : Nat) : Nat :=
  ∑ j ∈ Finset.range count, (s.getByte (BitVec.ofNat 64 (base + j))).toNat * 2 ^ (8 * j)

private theorem byteSum_add (s : MachineState) (base left right : Nat) :
    byteSum s base (left + right) =
      byteSum s base left + 2 ^ (8 * left) * byteSum s (base + left) right := by
  unfold byteSum
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Nat.mul_add, Nat.pow_add, Nat.add_assoc]
  ring

private theorem byteSum_lt (s : MachineState) (base count : Nat) :
    byteSum s base count < 2 ^ (8 * count) := by
  induction count with
  | zero => simp [byteSum]
  | succ k ih =>
    have hb : (s.getByte (BitVec.ofNat 64 (base + k))).toNat ≤ 255 := by
      have := (s.getByte (BitVec.ofNat 64 (base + k))).isLt; omega
    have hterm := Nat.mul_le_mul_right (2 ^ (8 * k)) hb
    rw [byteSum, Finset.sum_range_succ]
    change byteSum s base k + _ < _
    rw [Nat.mul_succ, Nat.pow_add]
    have h256 : 2 ^ 8 = 256 := rfl
    rw [h256]; omega

/-- Extracting the `u`-th 32-byte slot from a `readBuffer` yields `readDigest` at `base + 32 * u`. -/
theorem readBuffer_extract_slot (s : MachineState) (base total u : Nat)
    (hu : 32 * u + 32 ≤ total) (halign : base % 8 = 0) :
    (readBuffer s base total).extractLsb' (256 * u) 256 = readDigest s (base + 32 * u) := by
  rw [← readBuffer_32_eq_readDigest s (base + 32 * u) (by omega)]
  unfold readBuffer
  change (BitVec.ofNat (8 * total) (byteSum s base total)).extractLsb' (256 * u) 256 =
    BitVec.ofNat (8 * 32) (byteSum s (base + 32 * u) 32)
  have hlt_total : byteSum s base total < 2 ^ (8 * total) := byteSum_lt s base total
  have hsplit : total = 32 * u + (32 + (total - (32 * u + 32))) := by omega
  have hval : byteSum s base total =
      byteSum s base (32 * u) +
      2 ^ (256 * u) * (byteSum s (base + 32 * u) 32 +
        2 ^ 256 * byteSum s (base + 32 * u + 32) (total - (32 * u + 32))) := by
    conv_lhs => rw [hsplit]
    rw [byteSum_add, byteSum_add]
    simp only [show 8 * (32 * u) = 256 * u by ring, show 8 * 32 = 256 by decide, Nat.add_assoc]
  have hlt_lo : byteSum s base (32 * u) < 2 ^ (256 * u) := by
    simpa [show 8 * (32 * u) = 256 * u by ring] using byteSum_lt s base (32 * u)
  have hlt_mid : byteSum s (base + 32 * u) 32 < 2 ^ 256 := by
    simpa [show 8 * 32 = 256 by decide] using byteSum_lt s (base + 32 * u) 32
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt_total, hval, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlt_lo, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_mid]

/-- On an opening result that succeeded with `x11 = len ≤ sizes.proof`, `proofDigest` on
`submission.readProof` equals `readDigest` in the final opening machine state. -/
theorem proofDigest_readProof_eq (sf : MachineState) (cy oc len off : Nat)
    (hx11 : sf.getReg .x11 = BitVec.ofNat 64 len)
    (hlenLe : len ≤ submission.sizes.proof)
    (halign : off % 8 = 0) (hoff : off + 32 ≤ len) :
    proofDigest (submission.readProof ⟨.success, sf, cy, oc⟩) off =
      readDigest sf (openProofAddr + off) := by
  have hlenLt64 : len < 2 ^ 64 := by
    rw [proof_size_val] at hlenLe; have hL : LENGTH = 2 ^ 24 := rfl; omega
  have hx11Nat : (sf.getReg .x11).toNat = len := by
    rw [hx11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt64]
  have hsuc : submission.openingSucceeded ⟨.success, sf, cy, oc⟩ = true := by
    simp only [Submission.openingSucceeded, beq_self_eq_true, Bool.true_and,
      decide_eq_true_eq, hx11Nat]
    exact hlenLe
  have hpfEq : submission.readProof ⟨.success, sf, cy, oc⟩ =
      (List.range len).map fun j => sf.getByte (BitVec.ofNat 64 (openProofAddr + j)) := by
    simp only [Submission.readProof, hsuc, ↓reduceIte, hx11Nat, open_proof_layout]
  rw [← readBuffer_32_eq_readDigest sf (openProofAddr + off) (by unfold openProofAddr; omega)]
  rw [hpfEq]
  unfold proofDigest readBuffer
  apply congrArg (BitVec.ofNat 256)
  apply Finset.sum_congr rfl
  intro j hj
  have hj32 : j < 32 := Finset.mem_range.mp hj
  have hlt : off + j < len := by omega
  simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some,
    Nat.add_assoc]

/-- Length of `submission.readProof` when `opening` halts cleanly with `x11 = len ≤ sizes.proof`. -/
theorem readProof_length_eq (sf : MachineState) (cy oc len : Nat)
    (hx11 : sf.getReg .x11 = BitVec.ofNat 64 len)
    (hlenLe : len ≤ submission.sizes.proof) :
    (submission.readProof ⟨.success, sf, cy, oc⟩).length = len := by
  have hlenLt64 : len < 2 ^ 64 := by
    rw [proof_size_val] at hlenLe; have hL : LENGTH = 2 ^ 24 := rfl; omega
  have hx11Nat : (sf.getReg .x11).toNat = len := by
    rw [hx11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt64]
  have hsuc : submission.openingSucceeded ⟨.success, sf, cy, oc⟩ = true := by
    simp only [Submission.openingSucceeded, beq_self_eq_true, Bool.true_and,
      decide_eq_true_eq, hx11Nat]
    exact hlenLe
  simp only [Submission.readProof, hsuc, ↓reduceIte, hx11Nat, List.length_map, List.length_range]

theorem openingSucceeded_of_x11 (sf : MachineState) (cy oc len : Nat)
    (hx11 : sf.getReg .x11 = BitVec.ofNat 64 len)
    (hlenLe : len ≤ submission.sizes.proof) :
    submission.openingSucceeded ⟨.success, sf, cy, oc⟩ = true := by
  have hlenLt64 : len < 2 ^ 64 := by
    rw [proof_size_val] at hlenLe; have hL : LENGTH = 2 ^ 24 := rfl; omega
  have hx11Nat : (sf.getReg .x11).toNat = len := by
    rw [hx11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt64]
  simp only [Submission.openingSucceeded, beq_self_eq_true, Bool.true_and,
    decide_eq_true_eq, hx11Nat]
  exact hlenLe

/-- `proofUpperMode0` on `submission.readProof` equals `readUpperMode0` on `sf`. -/
theorem proofUpperMode0_readProof (sf : MachineState) (cy oc len : Nat)
    (hx11 : sf.getReg .x11 = BitVec.ofNat 64 len)
    (hlenLe : len ≤ submission.sizes.proof) (hlen512 : 512 ≤ len) :
    proofUpperMode0 (submission.readProof ⟨.success, sf, cy, oc⟩) =
      readUpperMode0 sf openProofAddr := by
  funext c
  exact proofDigest_readProof_eq sf cy oc len (32 * c.val) hx11 hlenLe (by omega)
    (by have := c.isLt; omega)

/-- `proofUpperMode1` on `submission.readProof` equals `readUpperMode1` on `sf`. -/
theorem proofUpperMode1_readProof (t : Nat) (sf : MachineState) (cy oc len : Nat)
    (hx11 : sf.getReg .x11 = BitVec.ofNat 64 len)
    (hlenLe : len ≤ submission.sizes.proof) (hlenHdr : mode1HeaderBytes t ≤ len) :
    proofUpperMode1 t (submission.readProof ⟨.success, sf, cy, oc⟩) =
      readUpperMode1 t sf openProofAddr := by
  have hqTot : 384 + bfQueryBytes * vcrNumQueries = 213184 := by decide
  have hhdr : 32 * t + 213184 ≤ len := by unfold mode1HeaderBytes at hlenHdr; omega
  have hrd : ∀ off, off % 8 = 0 → off + 32 ≤ mode1HeaderBytes t →
      proofDigest (submission.readProof ⟨.success, sf, cy, oc⟩) off =
      readDigest sf (openProofAddr + off) := fun off hA hB =>
    proofDigest_readProof_eq sf cy oc len off hx11 hlenLe hA (by omega)
  unfold proofUpperMode1 readUpperMode1
  simp only [VCRUpperProof.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply List.map_congr_left; intro k hk
    have hkt := List.mem_range.mp hk
    exact hrd (32 * k) (by omega) (by unfold mode1HeaderBytes; omega)
  · exact hrd (32 * t) (by omega) (by unfold mode1HeaderBytes; omega)
  · simpa only [Nat.add_assoc] using hrd (32 * t + 32) (by omega) (by unfold mode1HeaderBytes; omega)
  · simpa only [Nat.add_assoc] using hrd (32 * t + 64) (by omega) (by unfold mode1HeaderBytes; omega)
  · simpa only [Nat.add_assoc] using hrd (32 * t + 96) (by omega) (by unfold mode1HeaderBytes; omega)
  · simpa only [Nat.add_assoc] using hrd (32 * t + 128) (by omega) (by unfold mode1HeaderBytes; omega)
  · simpa only [Nat.add_assoc] using hrd (32 * t + 160) (by omega) (by unfold mode1HeaderBytes; omega)
  · simpa only [Nat.add_assoc] using hrd (32 * t + 192) (by omega) (by unfold mode1HeaderBytes; omega)
  · simpa only [Nat.add_assoc] using hrd (32 * t + 224) (by omega) (by unfold mode1HeaderBytes; omega)
  · simpa only [Nat.add_assoc] using hrd (32 * t + 256) (by omega) (by unfold mode1HeaderBytes; omega)
  · simpa only [Nat.add_assoc] using hrd (32 * t + 288) (by omega) (by unfold mode1HeaderBytes; omega)
  · simpa only [Nat.add_assoc] using hrd (32 * t + 320) (by omega) (by unfold mode1HeaderBytes; omega)
  · simpa only [Nat.add_assoc] using hrd (32 * t + 352) (by omega) (by unfold mode1HeaderBytes; omega)
  · funext idx
    have hltQ : idx.val < 350 := idx.isLt
    have hqB : bfQueryBytes = 608 := rfl
    have hq : ∀ off, off % 8 = 0 → off + 32 ≤ bfQueryBytes →
        proofDigest (submission.readProof ⟨.success, sf, cy, oc⟩)
          (32 * t + 384 + bfQueryBytes * idx.val + off) =
        readDigest sf (openProofAddr + 32 * t + 384 + bfQueryBytes * idx.val + off) := fun off hA hB => by
      simpa only [Nat.add_assoc] using
        hrd (32 * t + 384 + bfQueryBytes * idx.val + off) (by rw [hqB]; omega)
          (by unfold mode1HeaderBytes; rw [hqB]; omega)
    unfold proofQueryProof readBaseFoldQueryProof
    simp only [BaseFoldQueryProof.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.add_zero] using hq 0 (by omega) (by decide)
    · exact hq 32 (by omega) (by decide)
    · apply List.map_congr_left; intro d hd
      have hd5 := List.mem_range.mp hd
      simpa only [Nat.add_assoc] using hq (64 + 32 * d) (by omega) (by rw [hqB]; omega)
    · exact hq 224 (by omega) (by decide)
    · apply List.map_congr_left; intro d hd
      have hd4 := List.mem_range.mp hd
      simpa only [Nat.add_assoc] using hq (256 + 32 * d) (by omega) (by rw [hqB]; omega)
    · exact hq 384 (by omega) (by decide)
    · apply List.map_congr_left; intro d hd
      have hd3 := List.mem_range.mp hd
      simpa only [Nat.add_assoc] using hq (416 + 32 * d) (by omega) (by rw [hqB]; omega)
    · exact hq 512 (by omega) (by decide)
    · apply List.map_congr_left; intro d hd
      have hd2 := List.mem_range.mp hd
      simpa only [Nat.add_assoc] using hq (544 + 32 * d) (by omega) (by rw [hqB]; omega)

/-- `proofBottomRecord` on `submission.readProof` equals `readBottomRecord` on `sf`. -/
theorem proofBottomRecord_readProof (sf : MachineState) (cy oc len base : Nat)
    (hx11 : sf.getReg .x11 = BitVec.ofNat 64 len)
    (hlenLe : len ≤ submission.sizes.proof)
    (hbaseA : base % 8 = 0) (hbaseHi : base + 672 ≤ len) :
    proofBottomRecord (submission.readProof ⟨.success, sf, cy, oc⟩) base =
      readBottomRecord sf (openProofAddr + base) := by
  unfold proofBottomRecord readBottomRecord
  refine Prod.ext (proofDigest_readProof_eq sf cy oc len base hx11 hlenLe hbaseA (by omega)) ?_
  dsimp only
  apply List.map_congr_left; intro l hl
  have hl20 : l < 20 := List.mem_range.mp hl
  simpa only [Nat.add_assoc] using
    proofDigest_readProof_eq sf cy oc len (base + 32 + 32 * l) hx11 hlenLe (by omega) (by omega)

/-! ## 3. Bottom Forest Climbing Lemma -/

/-- Climbing `steps` Merkle levels from node `u` (with `16 * 2^steps ≤ u`) in a valid bottom-forest
heap reaches `heap (u / 2 ^ steps)`. -/
theorem climbPath_heap (compress : Compression) (heap : Nat → Digest)
    (hparent : ∀ p, 16 ≤ p → p < LENGTH → heap p = combine compress (heap (2 * p)) (heap (2 * p + 1))) :
    ∀ (steps u : Nat), 16 * 2 ^ steps ≤ u → u < 2 * LENGTH →
      climbPath compress (heap u) u ((List.range steps).map fun l => heap ((u / 2 ^ l) ^^^ 1)) =
        heap (u / 2 ^ steps)
  | 0, u, _, _ => by simp [climbPath]
  | steps + 1, u, hlo, hhi => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, climbPath]
    simp only [pow_zero, Nat.div_one]
    have hp_lo : 16 ≤ u / 2 := by
      have : 2 ^ (steps + 1) = 2 * 2 ^ steps := by rw [pow_succ']
      have : 1 ≤ 2 ^ steps := Nat.one_le_pow _ _ (by omega)
      omega
    have hp_hi : u / 2 < LENGTH := by omega
    have hstep :
        (if u % 2 = 1 then combine compress (heap (u ^^^ 1)) (heap u)
         else combine compress (heap u) (heap (u ^^^ 1))) = heap (u / 2) := by
      rw [hparent (u / 2) hp_lo hp_hi]
      by_cases hodd : u % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hxor : u ^^^ 1 = 2 * (u / 2) := by
          apply Nat.eq_of_testBit_eq; intro i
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
      · simp only [hodd, ↓reduceIte]
        have heven : u % 2 = 0 := by omega
        have hxor : u ^^^ 1 = 2 * (u / 2) + 1 := by
          apply Nat.eq_of_testBit_eq; intro i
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
    have hmap : List.map ((fun l => heap ((u / 2 ^ l) ^^^ 1)) ∘ Nat.succ) (List.range steps) =
        (List.range steps).map fun l => heap (((u / 2) / 2 ^ l) ^^^ 1) := by
      apply List.map_congr_left; intro l _
      simp only [Function.comp_def, pow_succ', Nat.div_div_eq_div_mul]
    rw [hmap]
    have ih := climbPath_heap compress heap hparent steps (u / 2)
      (by have : 2 ^ (steps + 1) = 2 * 2 ^ steps := pow_succ' 2 steps; omega) (by omega)
    rw [ih, pow_succ', Nat.div_div_eq_div_mul]

/-- `climbPath` only inspects the low `sibs.length` bits of `pos`, so adding `2 ^ sibs.length * k`
does not change the result. -/
private theorem climbPath_add_pow (compress : Compression) :
    ∀ (sibs : List Digest) (cur : Digest) (pos k : Nat),
      climbPath compress cur (2 ^ sibs.length * k + pos) sibs =
        climbPath compress cur pos sibs
  | [], _, _, _ => rfl
  | sib :: rest, cur, pos, k => by
    simp only [List.length_cons, climbPath]
    have hpow : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by rw [pow_succ']
    have hmod : (2 ^ (rest.length + 1) * k + pos) % 2 = pos % 2 := by
      rw [hpow, Nat.mul_assoc]; omega
    have hdiv : (2 ^ (rest.length + 1) * k + pos) / 2 = 2 ^ rest.length * k + pos / 2 := by
      rw [hpow, Nat.mul_assoc]; omega
    simp only [hmod, hdiv]
    exact climbPath_add_pow compress rest _ (pos / 2) k

/-- Full 20-level bottom path climb from leaf `pos < LENGTH` to cap `16 + pos / 2^20`. -/
theorem climbPath_bottom_leaf (compress : Compression) (heap : Nat → Digest)
    (hparent : ∀ p, 16 ≤ p → p < LENGTH → heap p = combine compress (heap (2 * p)) (heap (2 * p + 1)))
    (pos : Nat) (hpos : pos < LENGTH) :
    climbPath compress (heap (LENGTH + pos)) pos
      ((List.range vcrBottomDepth).map fun l => heap (((LENGTH + pos) / 2 ^ l) ^^^ 1)) =
      heap (16 + pos / 2 ^ 20) := by
  have hL : LENGTH = 2 ^ 20 * 16 := by decide
  have hlen : ((List.range vcrBottomDepth).map fun l => heap (((LENGTH + pos) / 2 ^ l) ^^^ 1)).length = 20 := by
    simp [vcrBottomDepth]
  have hshift := climbPath_add_pow compress
    ((List.range vcrBottomDepth).map fun l => heap (((LENGTH + pos) / 2 ^ l) ^^^ 1))
    (heap (LENGTH + pos)) pos 16
  rw [hlen, ← hL] at hshift
  rw [← hshift]
  have hclimb := climbPath_heap compress heap hparent vcrBottomDepth (LENGTH + pos)
    (by unfold vcrBottomDepth; rw [hL]; omega) (by omega)
  rw [hclimb]
  congr 1
  unfold vcrBottomDepth; rw [hL]; omega

/-! ## 4. Six Certificate Fields -/

private theorem touchedCaps_le_16 (positions : Positions) :
    (touchedCaps positions).length ≤ 16 := by
  have : (touchedCaps positions).length = (capsOf (touchedPred positions)).length := by
    rw [capsOf_touchedPred]
  rw [this]; exact capsOf_length_le _

/-- **Certificate Field 2: `MachineSuccess`.** -/
theorem submission_machine_success : submission.MachineSuccess := by
  intro oracle message positions
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro res hres
  have hcard : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have htLe : (touchedCaps positions).length ≤ 16 := touchedCaps_le_16 positions
  simp only [Submission.honestMachine, oracle_run_bind, mem_support_bind_iff] at hres
  rcases hres with ⟨⟨committed, cCalls⟩, hcomm, hrest⟩
  have hc := commit_oracle_committed oracle message (committed, cCalls) hcomm
  rcases execute_opening oracle (submission.readCommit committed).2 positions with
    ⟨sf, hop_run, hsf_x11, _, _, _⟩
  simp only [hop_run, oracle_run_pure, support_pure, Set.mem_singleton_iff, exists_eq_left] at hrest
  subst hrest
  let opCy := if positions.card = 0 then openEmptyTotalSteps
    else if positions.card < canopyModeThreshold then openMode0Cycles positions.card
    else openMode1Cycles positions.card (touchedCaps positions).length
  let opCa := if positions.card < canopyModeThreshold then 0 else openMode1Calls (touchedCaps positions).length
  have hsuc := openingSucceeded_of_x11 sf opCy opCa (expectedProofBytes positions.card (touchedCaps positions).length)
    hsf_x11 (expectedProofBytes_le_max _ _ hcard htLe)
  change (committed.exit == .success &&
    submission.openingSucceeded ⟨.success, sf, opCy, opCa⟩) = true
  rw [Bool.and_eq_true, beq_iff_eq]
  exact ⟨hc.1, hsuc⟩

/-- **Certificate Field 3: `Termination`.** -/
theorem submission_termination : submission.Termination := by
  intro oracle program input
  cases program with
  | commit =>
    apply (OracleComp.prEvent_eq_one_iff _ _).mpr
    intro res hres
    have hc := commit_oracle_committed oracle input res hres
    rw [hc.1]; decide
  | opening =>
    rcases input with ⟨trapdoor, positions⟩
    rcases execute_opening oracle trapdoor positions with ⟨sf, hop_run, _, _, _, _⟩
    rw [hop_run, prEvent_pure]
    simp
  | check =>
    exact check_termination oracle input

/-- Helper: the cap containing the `k`-th sorted opened position satisfies `touchedPred`. -/
private theorem touchedPred_of_sorted_pos_honest (positions : Positions) (k : Nat) (hk : k < positions.card) :
    let idx := (positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)
    touchedPred positions ⟨idx.val / 2 ^ 20, by have := idx.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩ = true := by
  intro idx
  have hmem : idx ∈ positions := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  unfold touchedPred
  rw [decide_eq_true_eq]
  exact ⟨idx, hmem, rfl⟩

/-- Helper: if `p ⟨c, hc⟩ = true`, then `(capsBefore p c).length < (capsOf p).length` and
`(capsOf p)[(capsBefore p c).length]? = some ⟨c, hc⟩`. -/
private theorem capsOf_getElem?_capsBefore (p : Fin 16 → Bool) (c : Nat) (hc : c < 16)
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

/-- **Certificate Field 4: `Completeness`.** -/
theorem submission_completeness : submission.scheme.Completeness := by
  intro oracle message positions
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro res hres
  have hcard : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have htLe : (touchedCaps positions).length ≤ 16 := touchedCaps_le_16 positions
  simp only [Scheme.honest, mem_support_bind_iff] at hres
  rcases hres with ⟨⟨⟨rt, td⟩, cCalls⟩, hcomm, hrest⟩
  change ((rt, td), cCalls) ∈ support (oracle.run (submission.readCommit <$>
    submission.run .commit (message : Input submission.sizes .commit))) at hcomm
  rw [oracle_run_map, support_map] at hcomm
  rcases hcomm with ⟨⟨committed, cCalls'⟩, hcomm', hpair⟩
  have hrt_eq : rt = readBuffer committed.state submission.layout.commitment DIGEST_BYTES := by
    have := congrArg (fun p => p.1.1) hpair; exact this.symm
  have htd_eq : td = readBuffer committed.state submission.layout.trapdoor submission.sizes.trapdoor := by
    have := congrArg (fun p => p.1.2) hpair; exact this.symm
  have hc := commit_oracle_committed oracle message (committed, cCalls') hcomm'
  rcases execute_opening oracle td positions with
    ⟨sf, hop_run, hsf_x11, hsf_m0, hsf_m1, hsf_bot⟩
  let opCy := if positions.card = 0 then openEmptyTotalSteps
    else if positions.card < canopyModeThreshold then openMode0Cycles positions.card
    else openMode1Cycles positions.card (touchedCaps positions).length
  let opCa := if positions.card < canopyModeThreshold then 0 else openMode1Calls (touchedCaps positions).length
  have hscheme_op : oracle.run (submission.scheme.opening td positions) =
      pure (submission.readProof ⟨.success, sf, opCy, opCa⟩, opCa) := by
    change oracle.run (submission.readProof <$> submission.run .opening (td, positions)) = _
    rw [oracle_run_map, hop_run, map_pure]
  simp only [hscheme_op, support_pure, Set.mem_singleton_iff, exists_eq_left] at hrest
  subst hrest
  let pf := submission.readProof ⟨.success, sf, opCy, opCa⟩
  let input : CheckInput := ⟨rt, positions, message.restrict positions, pf⟩
  change (oracle.eval (submission.scheme.check input.commitment input.positions input.values input.proof)).1 = true
  rw [(scheme_check_eval oracle input).1]
  have hlenPf : pf.length = expectedProofBytes positions.card (touchedCaps positions).length :=
    readProof_length_eq sf _ _ _ hsf_x11 (expectedProofBytes_le_max _ _ hcard htLe)
  have hrt_dig : rt = readDigest committed.state commitRootAddr := by
    rw [hrt_eq, commit_layout_eq.2.1]
    exact readBuffer_32_eq_readDigest committed.state commitRootAddr (by unfold commitRootAddr; omega)
  have hslot : ∀ u < 3 * LENGTH,
      trapdoorSlot td u = readDigest committed.state (commitTrapdoorAddr + 32 * u) := fun u hu => by
    rw [htd_eq, trapdoorSlot, commit_layout_eq.2.2.1]
    exact readBuffer_extract_slot committed.state commitTrapdoorAddr submission.sizes.trapdoor u
      (by rw [trapdoor_size_val]; omega) (by unfold commitTrapdoorAddr; omega)
  have hsalt_eq : ∀ i < LENGTH,
      trapdoorSlot td (2 * LENGTH + i) = readDigest committed.state (commitSaltAddr + 32 * i) := fun i hi => by
    rw [hslot (2 * LENGTH + i) (by omega),
        show commitTrapdoorAddr + 32 * (2 * LENGTH + i) = commitTrapdoorAddr + 64 * LENGTH + 32 * i by ring,
        commit_layout_eq.2.2.2.2]
  have hheap_par : ∀ p, 16 ≤ p → p < LENGTH →
      trapdoorSlot td p = combine oracle.compression (trapdoorSlot td (2 * p)) (trapdoorSlot td (2 * p + 1)) :=
    fun p hp1 hp2 => by
      rw [hslot p (by omega), hslot (2 * p) (by omega), hslot (2 * p + 1) (by omega)]
      exact hc.2.2.2.2.2.1 p hp1 hp2
  have hheap_leaf : ∀ i : Index,
      trapdoorSlot td (LENGTH + i.val) =
        CheckExec.leafDigest oracle.compression (trapdoorSlot td (2 * LENGTH + i.val)) (message i) := fun i => by
    rw [hslot (LENGTH + i.val) (by omega), hsalt_eq i.val i.isLt]
    exact hc.2.2.2.2.2.2 i
  have hrt_root : rt = cosetTreeRoot oracle.compression 0 (by decide)
      (bfEncode 0 (fun c : Fin 16 => ⟨trapdoorSlot td (16 + c.val)⟩)) := by
    rw [hrt_dig, hc.2.2.2.2.1]
    congr 1; congr 1; funext c
    exact congrArg GF256.mk (hslot (16 + c.val) (by have hL : LENGTH = 2 ^ 24 := rfl; omega)).symm
  unfold checkSpec
  dsimp only [input]
  by_cases hq0 : positions.card = 0
  · simp only [hq0, ↓reduceIte]
    rw [hlenPf]; simp [expectedProofBytes, hq0]
  · simp only [hq0, ↓reduceIte]
    by_cases hqM0 : positions.card < canopyModeThreshold
    · simp only [hqM0, ↓reduceIte]
      have hlen512 : pf.length = mode0HeaderBytes + 672 * positions.card := by
        rw [hlenPf]; simp [expectedProofBytes, hq0, hqM0, bottomRecordBytes]
      have hup0 : proofUpperMode0 pf = fun v : Fin 16 => trapdoorSlot td (16 + v.val) := by
        rw [proofUpperMode0_readProof sf _ _ _ hsf_x11
              (expectedProofBytes_le_max _ _ hcard htLe)
              (by rw [← hlenPf, hlen512]; unfold mode0HeaderBytes; omega)]
        exact hsf_m0 (by omega) hqM0
      refine ⟨hlen512, ?_, ?_⟩
      · rw [hup0, hrt_root]; rfl
      · intro k hk
        dsimp only at hk ⊢
        let idx := (positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)
        have hbrec : proofBottomRecord pf (mode0HeaderBytes + 672 * k) =
            (trapdoorSlot td (2 * LENGTH + idx.val),
             (List.range vcrBottomDepth).map fun l => trapdoorSlot td (((LENGTH + idx.val) / 2 ^ l) ^^^ 1)) := by
          rw [proofBottomRecord_readProof sf _ _ _ (mode0HeaderBytes + 672 * k) hsf_x11
                (expectedProofBytes_le_max _ _ hcard htLe)
                (by unfold mode0HeaderBytes; omega) (by rw [← hlenPf, hlen512]; omega)]
          have h := hsf_bot (by omega) k hk
          simpa only [hqM0, ↓reduceIte, bottomRecordBytes, Nat.add_assoc] using h
        rw [hbrec, hup0]
        change climbPath oracle.compression
          (CheckExec.leafDigest oracle.compression (trapdoorSlot td (2 * LENGTH + idx.val)) (message idx))
          idx.val _ = trapdoorSlot td (16 + idx.val / 2 ^ 20)
        rw [← hheap_leaf idx]
        exact climbPath_bottom_leaf oracle.compression (trapdoorSlot td) hheap_par idx.val idx.isLt
    · simp only [hqM0, ↓reduceIte]
      have hlenM1 : pf.length = mode1HeaderBytes (touchedCaps positions).length + 672 * positions.card := by
        rw [hlenPf]; simp [expectedProofBytes, hq0, hqM0, bottomRecordBytes]
      have hup1 : proofUpperMode1 (touchedCaps positions).length pf =
          proveUpperMode1 oracle.compression positions (fun v : Fin 16 => ⟨trapdoorSlot td (16 + v.val)⟩) := by
        rw [proofUpperMode1_readProof (touchedCaps positions).length sf _ _ _ hsf_x11
              (expectedProofBytes_le_max _ _ hcard htLe)
              (by rw [← hlenPf, hlenM1]; omega)]
        exact hsf_m1 (by omega)
      refine ⟨hlenM1, ?_, ?_⟩
      · rw [hup1, hrt_root]
        exact verifyUpperMode1_proveUpperMode1 oracle.compression positions _
      · intro k hk
        dsimp only at hk ⊢
        let idx := (positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)
        have hbrec : proofBottomRecord pf (mode1HeaderBytes (touchedCaps positions).length + 672 * k) =
            (trapdoorSlot td (2 * LENGTH + idx.val),
             (List.range vcrBottomDepth).map fun l => trapdoorSlot td (((LENGTH + idx.val) / 2 ^ l) ^^^ 1)) := by
          rw [proofBottomRecord_readProof sf _ _ _
                (mode1HeaderBytes (touchedCaps positions).length + 672 * k) hsf_x11
                (expectedProofBytes_le_max _ _ hcard htLe)
                (by unfold mode1HeaderBytes; omega) (by rw [← hlenPf, hlenM1]; omega)]
          have h := hsf_bot (by omega) k hk
          simpa only [hqM0, ↓reduceIte, bottomRecordBytes, Nat.add_assoc] using h
        let capIdx : Fin 16 := ⟨idx.val / 2 ^ 20, by
          have := idx.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩
        have htouch : touchedPred positions capIdx = true :=
          touchedPred_of_sorted_pos_honest positions k hk
        have hcap_eq : mode1CapMap positions pf capIdx = trapdoorSlot td (16 + capIdx.val) := by
          simp only [mode1CapMap, htouch, ↓reduceIte]
          have htc_elem : (touchedCaps positions)[(capsBefore (touchedPred positions) capIdx.val).length]? =
              some capIdx := by
            have h := capsOf_getElem?_capsBefore (touchedPred positions) capIdx.val capIdx.isLt htouch
            simpa only [capsOf_touchedPred] using h
          have hk_lt : (capsBefore (touchedPred positions) capIdx.val).length < (touchedCaps positions).length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htc_elem
            cases htc_elem
          have hcr := congrArg VCRUpperProof.capRoots hup1
          have hcrk := congrArg (fun l : List Digest => l[(capsBefore (touchedPred positions) capIdx.val).length]?) hcr
          simp only [proofUpperMode1, proveUpperMode1, proveUpperMode1Aux, List.getElem?_map,
            List.getElem?_range hk_lt, Option.map_some] at hcrk
          rw [htc_elem, Option.map_some, Option.some.injEq] at hcrk
          exact hcrk
        rw [hbrec, hcap_eq]
        change climbPath oracle.compression
          (CheckExec.leafDigest oracle.compression (trapdoorSlot td (2 * LENGTH + idx.val)) (message idx))
          idx.val _ = trapdoorSlot td (16 + idx.val / 2 ^ 20)
        rw [← hheap_leaf idx]
        exact climbPath_bottom_leaf oracle.compression (trapdoorSlot td) hheap_par idx.val idx.isLt

/-- **Certificate Field 5: `HonestBudgets`.** -/
theorem submission_honest_budgets : submission.scheme.HonestBudgets := by
  intro oracle message positions
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro res hres
  have htLe : (touchedCaps positions).length ≤ 16 := touchedCaps_le_16 positions
  simp only [Scheme.honest, mem_support_bind_iff] at hres
  rcases hres with ⟨⟨⟨rt, td⟩, cCalls⟩, hcomm, hrest⟩
  change ((rt, td), cCalls) ∈ support (oracle.run (submission.readCommit <$>
    submission.run .commit (message : Input submission.sizes .commit))) at hcomm
  rw [oracle_run_map, support_map] at hcomm
  rcases hcomm with ⟨⟨committed, cCalls'⟩, hcomm', hpair⟩
  have hcCalls_eq : cCalls = cCalls' := (congrArg Prod.snd hpair).symm
  have hc := commit_oracle_committed oracle message (committed, cCalls') hcomm'
  rcases execute_opening oracle td positions with ⟨sf, hop_run, _, _, _, _⟩
  let opCy := if positions.card = 0 then openEmptyTotalSteps
    else if positions.card < canopyModeThreshold then openMode0Cycles positions.card
    else openMode1Cycles positions.card (touchedCaps positions).length
  let opCa := if positions.card < canopyModeThreshold then 0 else openMode1Calls (touchedCaps positions).length
  have hscheme_op : oracle.run (submission.scheme.opening td positions) =
      pure (submission.readProof ⟨.success, sf, opCy, opCa⟩, opCa) := by
    change oracle.run (submission.readProof <$> submission.run .opening (td, positions)) = _
    rw [oracle_run_map, hop_run, map_pure]
  simp only [hscheme_op, support_pure, Set.mem_singleton_iff, exists_eq_left] at hrest
  subst hrest
  refine ⟨?_, ?_, ?_⟩
  · change cCalls ≤ COMMIT_BUDGET
    dsimp only at hc
    rw [hcCalls_eq, hc.2.2.2.1]; exact commit_queries_fit
  · change opCa ≤ OPEN_BUDGET positions.card
    dsimp only [opCa]; rw [openMode1Calls_eq]
    exact open_queries_fit positions.card (touchedCaps positions).length htLe
  · exact (scheme_check_eval oracle ⟨rt, positions, message.restrict positions, _⟩).2

/-- **Certificate Field 6: `ProofSize 299712`.** -/
theorem submission_proof_size : submission.scheme.ProofSize canopyBatchProofBytes := by
  intro oracle message positions hbatch
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro res hres
  have hcard : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have htLe : (touchedCaps positions).length ≤ 16 := touchedCaps_le_16 positions
  simp only [Scheme.honest, mem_support_bind_iff] at hres
  rcases hres with ⟨⟨⟨rt, td⟩, cCalls⟩, _, hrest⟩
  rcases execute_opening oracle td positions with ⟨sf, hop_run, hsf_x11, _, _, _⟩
  let opCy := if positions.card = 0 then openEmptyTotalSteps
    else if positions.card < canopyModeThreshold then openMode0Cycles positions.card
    else openMode1Cycles positions.card (touchedCaps positions).length
  let opCa := if positions.card < canopyModeThreshold then 0 else openMode1Calls (touchedCaps positions).length
  have hscheme_op : oracle.run (submission.scheme.opening td positions) =
      pure (submission.readProof ⟨.success, sf, opCy, opCa⟩, opCa) := by
    change oracle.run (submission.readProof <$> submission.run .opening (td, positions)) = _
    rw [oracle_run_map, hop_run, map_pure]
  simp only [hscheme_op, support_pure, Set.mem_singleton_iff, exists_eq_left] at hrest
  subst hrest
  change (submission.readProof _).length ≤ canopyBatchProofBytes
  rw [readProof_length_eq sf _ _ _ hsf_x11 (expectedProofBytes_le_max _ _ hcard htLe),
      hbatch, batch_proof_bytes]
  exact expectedProofBytes_batch _ htLe

/-- **Certificate Field 7: `ProverCycles 3960257368 2222089`.** -/
theorem submission_prover_cycles :
    submission.ProverCycles commitTotalCycles canopyOpeningBatchCycles := by
  intro oracle message positions hbatch
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro res hres
  have htLe : (touchedCaps positions).length ≤ 16 := touchedCaps_le_16 positions
  simp only [Submission.honestMachine, oracle_run_bind, mem_support_bind_iff] at hres
  rcases hres with ⟨⟨committed, cCalls⟩, hcomm, hrest⟩
  have hc := commit_oracle_committed oracle message (committed, cCalls) hcomm
  rcases execute_opening oracle (submission.readCommit committed).2 positions with
    ⟨sf, hop_run, _, _, _, _⟩
  simp only [hop_run, oracle_run_pure, support_pure, Set.mem_singleton_iff, exists_eq_left] at hrest
  subst hrest
  refine ⟨by change committed.cycles ≤ commitTotalCycles; rw [hc.2.1], ?_⟩
  change (if positions.card = 0 then openEmptyTotalSteps
          else if positions.card < canopyModeThreshold then openMode0Cycles positions.card
          else openMode1Cycles positions.card (touchedCaps positions).length) ≤ canopyOpeningBatchCycles
  rw [hbatch]
  have hB : BATCH = 128 := rfl
  simp only [hB, canopyModeThreshold, show ¬(128 = 0) by omega, show ¬(128 < 128) by omega, ↓reduceIte]
  exact openMode1Cycles_batch_le _ htLe

end CommitGolfCandidate.CanopyHonest
