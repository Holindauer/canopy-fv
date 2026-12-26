import CommitGolfCandidate.CheckMode0
import CommitGolfCandidate.CheckSetupMaskLen
import CommitGolfCandidate.CheckSetupCapsRdx
import CommitGolfCandidate.CheckMode1Rounds
import CommitGolfCandidate.CheckMode1Seeds
import CommitGolfCandidate.CheckMode1Queries
import CommitGolfCandidate.CheckBottom

/-!
# Top-Level RV64IM Execution Refinement of `submission.image .check`

Composes all verified `checkCode` phases into a single complete specification of
`submission.run .check` and `submission.scheme.check`:
- Oversized proof (`proof.length > submission.sizes.proof`): rejects immediately with `0` calls.
- Empty positions (`|Q| = 0`): accepts iff `proof.length = 0`, using `0` oracle calls.
- Mode 0 (`1 ≤ |Q| < 128`): accepts iff `proof.length = 512 + 672 * |Q|`,
  `cosetTreeRoot compress 0 _ (bfEncode 0 y) = commitment`, and every bottom record opens
  to its cap root `y[pos >> 20]`, using `≤ 63 + 28 * |Q|` oracle calls.
- Mode 1 (`128 ≤ |Q|`): accepts iff `proof.length = 32 * t + 213184 + 672 * |Q|`,
  `verifyUpperMode1 compress commitment positions pf`, and every bottom record opens
  to its touched cap root, using `≤ 6320 + t + 28 * |Q|` oracle calls.

Also derives:
- `check_termination`: `check` terminates on every oracle and every adversarial `CheckInput`.
- `scheme_check_eval`: exact characterization of `oracle.eval (submission.scheme.check ...)`
  and proof that its public query count is `≤ CHECK_BUDGET positions.card`.
-/

namespace CommitGolfCandidate.CheckExec

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate
open CommitGolfCandidate.CanopySumcheck
open CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.Rv64Slice
open CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.ImageSlices
open CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.OpeningSetupMask
open CommitGolfCandidate.OpeningSetupCaps
open CommitGolfCandidate.OpeningExec
open CommitGolfCandidate.CheckSlices
open CommitGolfCandidate.CheckMode0
open CommitGolfCandidate.CheckSetupMaskLen
open CommitGolfCandidate.CheckSetupCapsRdx
open CommitGolfCandidate.CheckMode1Rounds
open CommitGolfCandidate.CheckMode1Seeds
open CommitGolfCandidate.CheckMode1Queries
open CommitGolfCandidate.CheckBottom

/-! ## 1. Pure Byte-Level Proof Readers & Top-Level Acceptance Specification -/

/-- Read a 32-byte little-endian digest from a `Proof` byte list at byte offset `off`. -/
def proofDigest (proof : Proof) (off : Nat) : Digest :=
  BitVec.ofNat 256 (∑ j ∈ Finset.range 32, (proof[off + j]?.getD 0).toNat * 2 ^ (8 * j))

/-- Read a bottom opening record `(salt, sibs)` from `proof` starting at byte offset `base`. -/
def proofBottomRecord (proof : Proof) (base : Nat) : Digest × List Digest :=
  (proofDigest proof base,
   (List.range vcrBottomDepth).map fun l => proofDigest proof (base + 32 + 32 * l))

/-- Read the 16 Mode-0 cap roots from `proof[0..512)`. -/
def proofUpperMode0 (proof : Proof) : Fin 16 → Digest :=
  fun c => proofDigest proof (32 * c.val)

/-- Read one 608-byte BaseFold query proof from `proof` starting at byte offset `base`. -/
def proofQueryProof (proof : Proof) (base : Nat) : BaseFoldQueryProof where
  L0 := proofDigest proof base
  R0 := proofDigest proof (base + 32)
  sib0 := (List.range 5).map fun d => proofDigest proof (base + 64 + 32 * d)
  coset1 := proofDigest proof (base + 224)
  sib1 := (List.range 4).map fun d => proofDigest proof (base + 256 + 32 * d)
  coset2 := proofDigest proof (base + 384)
  sib2 := (List.range 3).map fun d => proofDigest proof (base + 416 + 32 * d)
  coset3 := proofDigest proof (base + 512)
  sib3 := (List.range 2).map fun d => proofDigest proof (base + 544 + 32 * d)

/-- Read the Mode-1 upper proof (`t` cap roots + 12 transcript digests + 350 BaseFold queries). -/
def proofUpperMode1 (t : Nat) (proof : Proof) : VCRUpperProof where
  capRoots := (List.range t).map fun k => proofDigest proof (32 * k)
  c00 := proofDigest proof (32 * t)
  c02 := proofDigest proof (32 * t + 32)
  rt1 := proofDigest proof (32 * t + 64)
  c10 := proofDigest proof (32 * t + 96)
  c12 := proofDigest proof (32 * t + 128)
  rt2 := proofDigest proof (32 * t + 160)
  c20 := proofDigest proof (32 * t + 192)
  c22 := proofDigest proof (32 * t + 224)
  rt3 := proofDigest proof (32 * t + 256)
  c30 := proofDigest proof (32 * t + 288)
  c32 := proofDigest proof (32 * t + 320)
  zeta' := proofDigest proof (32 * t + 352)
  queries := fun idx => proofQueryProof proof (32 * t + 384 + bfQueryBytes * idx.val)

/-- Extract the `b`-th 256-bit block of a 2048-bit `Entry`. -/
def entryBlockDigest (val : Entry) (b : Nat) : Digest :=
  val.extractLsb' (256 * b) 256

/-- Pure salted-leaf hash of `val : Entry` with `salt : Digest`. -/
def leafDigest (compress : Compression) (salt : Digest) (val : Entry) : Digest :=
  leafPure compress 8 salt (entryBlockDigest val) 0

/-- Pure specification that every bottom opening record in `input` climbs to its cap root in `caps`. -/
def checkBottomOk (compress : Compression) (input : CheckInput)
    (caps : Fin 16 → Digest) (hdr : Nat) : Prop :=
  ∀ k (hk : k < input.positions.card),
    let idx := (input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)
    let hmem : idx ∈ input.positions := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    let val := input.values ⟨idx, hmem⟩
    let brec := proofBottomRecord input.proof (hdr + 672 * k)
    let capIdx : Fin 16 := ⟨idx.val / 2 ^ 20, by have := idx.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩
    climbPath compress (leafDigest compress brec.1 val) idx.val brec.2 = caps capIdx

/-- Cap map extracted from a Mode-1 proof header (`0` on untouched caps, proof cap root on touched caps). -/
def mode1CapMap (positions : Positions) (proof : Proof) : Fin 16 → Digest :=
  fun c =>
    if touchedPred positions c then
      proofDigest proof (32 * (capsBefore (touchedPred positions) c.val).length)
    else 0

/-- Complete, exact mathematical acceptance predicate for `submission.image .check`. -/
noncomputable def checkSpec (compress : Compression) (input : CheckInput) : Prop :=
  let nQ := input.positions.card
  let t := (touchedCaps input.positions).length
  if nQ = 0 then
    input.proof.length = 0
  else if nQ < canopyModeThreshold then
    input.proof.length = mode0HeaderBytes + 672 * nQ ∧
    let y : Fin 16 → GF256 := fun c => digestToGF (proofUpperMode0 input.proof c)
    cosetTreeRoot compress 0 (by omega) (bfEncode 0 y) = input.commitment ∧
    checkBottomOk compress input (proofUpperMode0 input.proof) mode0HeaderBytes
  else
    input.proof.length = mode1HeaderBytes t + 672 * nQ ∧
    verifyUpperMode1 compress input.commitment input.positions (proofUpperMode1 t input.proof) ∧
    checkBottomOk compress input (mode1CapMap input.positions input.proof) (mode1HeaderBytes t)

/-- Worst-case public oracle call bound for `check` given `nQ = |Q|` and `t = |touchedCaps Q|`. -/
def checkMaxCalls (nQ t : Nat) : Nat :=
  if nQ = 0 then 0
  else if nQ < canopyModeThreshold then 63 + 28 * nQ
  else 6320 + t + 28 * nQ

/-! ## 2. Concrete Layout Constants & Initial State Lemmas (`depth = 24`) -/

private theorem len_val : LENGTH = 16777216 := rfl
private theorem mem_bytes_val : MEMORY_BYTES = 68719476736 := rfl
private theorem check_comm_val : checkCommitAddr = 4295032832 := rfl
private theorem check_idx_val : checkIndicesAddr = 5905645600 := rfl
private theorem check_val_val : checkValuesAddr = 6039863328 := rfl
private theorem check_proof_val : checkProofAddr = 10334830624 := rfl
private theorem proof_size_val : submission.sizes.proof = 11274502848 := by decide
private theorem check_steps_val : submission.steps .check = 214781919232 := by decide
private theorem scratch_state_val : scratchState = 10240 := rfl
private theorem scratch_w0_val : scratchW0 = 1024 := rfl
private theorem scratch_y0_val : scratchY0 = 512 := rfl
private theorem scratch_comp_val : scratchCompress = 256 := rfl

private theorem toNat_ofNat64 (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem sorted_value_indices_eq (positions : Positions) :
    (positions.attach.sort (fun i j => i.val ≤ j.val)).map Subtype.val =
      positions.sort (· ≤ ·) := by
  have mapped := Finset.map_sort (r := fun i j : {i // i ∈ positions} => i.val ≤ j.val)
    (r' := fun i j : Index => i ≤ j) (f := Function.Embedding.subtype (· ∈ positions))
    (s := positions.attach) (by intro a _ b _; rfl)
  simpa only [Finset.attach_map_val, Function.Embedding.coe_subtype] using mapped

private theorem check_init_regs (input : CheckInput) :
    let s := submission.initialState .check input
    s.pc = BitVec.ofNat 64 (0x1000 + 4 * 0) ∧
    s.getReg .x2 = BitVec.ofNat 64 (dataBase (submission.image .check)) ∧
    s.getReg .x11 = BitVec.ofNat 64 checkCommitAddr ∧
    s.getReg .x13 = BitVec.ofNat 64 checkIndicesAddr ∧
    s.getReg .x14 = BitVec.ofNat 64 checkValuesAddr ∧
    s.getReg .x15 = BitVec.ofNat 64 checkProofAddr ∧
    s.getReg .x16 = BitVec.ofNat 64 input.positions.card ∧
    s.getReg .x17 = BitVec.ofNat 64 input.proof.length := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Submission.initialState, inputCount, MachineState.getReg, MachineState.setReg]
  · simp [Submission.initialState, inputProofLength, MachineState.getReg, MachineState.setReg]

private theorem hasTwiddles_of_mem_eq (s1 s2 : MachineState)
    (h1 : HasTwiddles (submission.image .check) s1)
    (hx2 : s2.getReg .x2 = s1.getReg .x2)
    (hmem : ∀ w : Word, dataBase (submission.image .check) ≤ w.toNat → s2.getMem w = s1.getMem w) :
    HasTwiddles (submission.image .check) s2 := by
  refine ⟨hx2.trans h1.1, fun i hi => ?_⟩
  rw [hmem _ (by
    have hdb := dataBase_submission .check
    rw [toNat_ofNat64 _ (by rw [hdb, mem_bytes_val]; omega)]; omega)]
  exact h1.2 i hi

private theorem check_init_twiddles (input : CheckInput) (hpf : input.proof.length ≤ submission.sizes.proof) :
    HasTwiddles (submission.image .check) (submission.initialState .check input) :=
  hasTwiddles_initialState .check input hpf

private theorem check_init_zero_low (input : CheckInput) (addr : Nat) (hlo : addr < 4096) :
    (submission.initialState .check input).getByte (BitVec.ofNat 64 addr) = 0 := by
  have hdb : dataBase (submission.image .check) = MEMORY_BYTES - 480 := dataBase_submission .check
  have hlt64 : addr < 2 ^ 64 := by omega
  rw [initial_input_byte submission .check input addr hlt64]
  unfold inputByte
  have hout1 : ¬(submission.layout.commitment ≤ addr ∧ addr < submission.layout.commitment + (DIGEST_BITS + 7) / 8) := by
    rw [check_layout_eq.1, check_comm_val]; omega
  have hout2 : ¬(submission.layout.indices ≤ addr ∧ addr < submission.layout.indices + 8 * (input.positions.sort (· ≤ ·)).length) := by
    rw [check_layout_eq.2.1, check_idx_val]; omega
  have hout3 : ¬(submission.layout.values ≤ addr ∧ addr < submission.layout.values + (LEAF_SIZE / 8) * (input.positions.attach.sort (fun i j => i.val ≤ j.val)).length) := by
    rw [check_layout_eq.2.2.1, check_val_val]; omega
  have hout4 : ¬(submission.layout.proof ≤ addr ∧ addr < submission.layout.proof + input.proof.length) := by
    rw [check_layout_eq.2.2.2.1, check_proof_val]; omega
  have houtD : ¬(dataBase (submission.image .check) ≤ addr) := by
    rw [hdb, mem_bytes_val]; omega
  have hfind : ((submission.inputBuffers .check input).find? fun b =>
      decide (b.address ≤ addr ∧ addr < b.address + b.length)) = none := by
    simp only [Submission.inputBuffers, List.find?_cons, List.find?_nil, fixedBuffer, positionsBuffer,
      valuesBuffer, decide_eq_false hout1, decide_eq_false hout2, decide_eq_false hout3, decide_eq_false hout4]
  rw [hfind]; simp only [houtD, ↓reduceIte]

private theorem check_init_scratchW0_zero (input : CheckInput) (c : Nat) (hc : c < 16) :
    readDigest (submission.initialState .check input) (scratchW0 + 32 * c) = (0 : GF256).bits := by
  rw [← readBuffer_32_eq_readDigest _ _ (by rw [scratch_w0_val]; omega)]
  unfold readBuffer
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have hsum : (∑ j ∈ Finset.range 32,
      ((submission.initialState .check input).getByte (BitVec.ofNat 64 (scratchW0 + 32 * c + j))).toNat *
        2 ^ (8 * j)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [check_init_zero_low input _ (by have := Finset.mem_range.mp hj; rw [scratch_w0_val]; omega)]
      simp
  rw [hsum]; simp only [Nat.zero_mod, GF256.zero_eq]; simp

private theorem check_init_scratchY0_zero (input : CheckInput) (c : Nat) (hc : c < 16) :
    readDigest (submission.initialState .check input) (scratchY0 + 32 * c) = 0 := by
  rw [← readBuffer_32_eq_readDigest _ _ (by rw [scratch_y0_val]; omega)]
  unfold readBuffer
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have hsum : (∑ j ∈ Finset.range 32,
      ((submission.initialState .check input).getByte (BitVec.ofNat 64 (scratchY0 + 32 * c + j))).toNat *
        2 ^ (8 * j)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [check_init_zero_low input _ (by have := Finset.mem_range.mp hj; rw [scratch_y0_val]; omega)]
      simp
  rw [hsum]; simp

private theorem check_init_commitment (input : CheckInput) :
    readDigest (submission.initialState .check input) checkCommitAddr = input.commitment := by
  rw [← readBuffer_32_eq_readDigest _ _ (by rw [check_comm_val])]
  have hbytes : ∀ j < 32,
      (submission.initialState .check input).getByte (BitVec.ofNat 64 (checkCommitAddr + j)) =
      input.commitment.extractLsb' (8 * (0 + j)) 8 := by
    intro j hj
    have hlt64 : checkCommitAddr + j < 2 ^ 64 := by rw [check_comm_val]; omega
    rw [initial_input_byte submission .check input _ hlt64]
    unfold inputByte
    have hin : submission.layout.commitment ≤ checkCommitAddr + j ∧
        checkCommitAddr + j < submission.layout.commitment + (DIGEST_BITS + 7) / 8 := by
      rw [check_layout_eq.1, check_comm_val]; change _ ≤ _ ∧ _ < 4295032832 + 32; omega
    have hfind : ((submission.inputBuffers .check input).find? fun b =>
        decide (b.address ≤ checkCommitAddr + j ∧ checkCommitAddr + j < b.address + b.length)) =
        some (fixedBuffer submission.layout.commitment input.commitment) := by
      simp only [Submission.inputBuffers, List.find?_cons, fixedBuffer, decide_eq_true hin]
    rw [hfind]; simp only [fixedBuffer, check_layout_eq.1, Nat.add_sub_cancel_left, Nat.zero_add]
  exact (read_serialized_slice _ input.commitment checkCommitAddr 0 32 hbytes).trans BitVec.extractLsb'_eq_self

private theorem check_init_index (input : CheckInput) (k : Nat) (hk : k < input.positions.card) :
    (submission.initialState .check input).getMem (BitVec.ofNat 64 (checkIndicesAddr + 8 * k)) =
      BitVec.ofNat 64 ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val := by
  have hcard : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have hidxLt : ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val < LENGTH :=
    ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).isLt
  have hbd : ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val < 2 ^ 64 :=
    Nat.lt_trans hidxLt (by rw [len_val]; omega)
  have hlt64 : checkIndicesAddr + 8 * k < 2 ^ 64 := by rw [check_idx_val]; rw [len_val] at hcard; omega
  rw [initial_input_word submission .check input _ hlt64]
  have hbytes : ∀ j < 8,
      inputByte submission .check input (checkIndicesAddr + 8 * k + j) =
      (BitVec.ofNat 64 ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val).extractLsb' (8 * j) 8 := by
    intro j hj
    unfold inputByte
    have hout1 : ¬(submission.layout.commitment ≤ checkIndicesAddr + 8 * k + j ∧
        checkIndicesAddr + 8 * k + j < submission.layout.commitment + (DIGEST_BITS + 7) / 8) := by
      rw [check_layout_eq.1, check_comm_val, check_idx_val]; change ¬(_ ∧ _ < 4295032832 + 32); omega
    have hin2 : checkIndicesAddr ≤ checkIndicesAddr + 8 * k + j ∧
        checkIndicesAddr + 8 * k + j < checkIndicesAddr + 8 * (input.positions.sort (· ≤ ·)).length := by
      rw [Finset.length_sort]; omega
    have hfind : ((submission.inputBuffers .check input).find? fun b =>
        decide (b.address ≤ checkIndicesAddr + 8 * k + j ∧ checkIndicesAddr + 8 * k + j < b.address + b.length)) =
        some (positionsBuffer checkIndicesAddr input.positions) := by
      simp only [Submission.inputBuffers, List.find?_cons, fixedBuffer, positionsBuffer,
        check_layout_eq.2.1, decide_eq_false hout1, decide_eq_true hin2]
    rw [hfind]; simp only [positionsBuffer]
    have hq : (checkIndicesAddr + 8 * k + j - checkIndicesAddr) / 8 = k := by omega
    have hr : (checkIndicesAddr + 8 * k + j - checkIndicesAddr) % 8 = j := by omega
    rw [hq, hr, List.getElem?_eq_getElem (by rw [Finset.length_sort]; exact hk)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.extractLsb', Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hbd]
  have hsum : (∑ j ∈ Finset.range 8,
      (inputByte submission .check input (checkIndicesAddr + 8 * k + j)).toNat * 2 ^ (8 * j)) =
      ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val := by
    set v := ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val
    have heq : ∀ j ∈ Finset.range 8,
        (inputByte submission .check input (checkIndicesAddr + 8 * k + j)).toNat * 2 ^ (8 * j) =
        (v / 2 ^ (8 * j) % 256) * 2 ^ (8 * j) := by
      intro j hj
      rw [hbytes j (Finset.mem_range.mp hj)]
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hbd]
    rw [Finset.sum_congr rfl heq]
    have hbase : ∀ n, (∑ i ∈ Finset.range n, (v / 2 ^ (8 * i) % 256) * 2 ^ (8 * i)) = v % 2 ^ (8 * n) := by
      intro n; induction n with
      | zero => simp [Nat.mod_one]
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, Nat.mul_succ, Nat.pow_add, Nat.mod_mul,
            show 2 ^ 8 = 256 by decide, Nat.mul_comm (2 ^ (8 * m))]
    rw [hbase 8, Nat.mod_eq_of_lt hbd]
  rw [hsum]

private theorem check_init_value_block (input : CheckInput) (k : Nat) (hk : k < input.positions.card)
    (b : Nat) (hb : b < 8) :
    let idx := (input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)
    let hmem : idx ∈ input.positions := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    readDigest (submission.initialState .check input) (checkValuesAddr + 256 * k + 32 * b) =
      entryBlockDigest (input.values ⟨idx, hmem⟩) b := by
  intro idx hmem
  have hcard : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have hcardN : input.positions.card ≤ 16777216 := hcard
  have hlenA : (input.positions.attach.sort (fun i j => i.val ≤ j.val)).length = input.positions.card := by
    simp
  have hkA : k < (input.positions.attach.sort (fun i j => i.val ≤ j.val)).length := by omega
  have hsubEq : (input.positions.attach.sort (fun i j => i.val ≤ j.val))[k]'hkA = ⟨idx, hmem⟩ := by
    apply Subtype.ext
    have hmap := congrArg (fun l : List Index => l[k]?) (sorted_value_indices_eq input.positions)
    rw [List.getElem?_map, List.getElem?_eq_getElem hkA,
        List.getElem?_eq_getElem (by rw [Finset.length_sort]; exact hk)] at hmap
    exact Option.some.inj hmap
  rw [← readBuffer_32_eq_readDigest _ _ (by rw [check_val_val]; omega)]
  have hbytes : ∀ j < 32,
      (submission.initialState .check input).getByte (BitVec.ofNat 64 (checkValuesAddr + 256 * k + 32 * b + j)) =
      (input.values ⟨idx, hmem⟩).extractLsb' (8 * (32 * b + j)) 8 := by
    intro j hj
    have hlt64 : checkValuesAddr + 256 * k + 32 * b + j < 2 ^ 64 := by rw [check_val_val]; omega
    rw [initial_input_byte submission .check input _ hlt64]
    unfold inputByte
    have hout1 : ¬(submission.layout.commitment ≤ checkValuesAddr + 256 * k + 32 * b + j ∧
        checkValuesAddr + 256 * k + 32 * b + j < submission.layout.commitment + (DIGEST_BITS + 7) / 8) := by
      rw [check_layout_eq.1, check_comm_val, check_val_val]; change ¬(_ ∧ _ < 4295032832 + 32); omega
    have hout2 : ¬(submission.layout.indices ≤ checkValuesAddr + 256 * k + 32 * b + j ∧
        checkValuesAddr + 256 * k + 32 * b + j < submission.layout.indices + 8 * (input.positions.sort (· ≤ ·)).length) := by
      rw [check_layout_eq.2.1, check_idx_val, check_val_val, Finset.length_sort]; omega
    have hin3 : checkValuesAddr ≤ checkValuesAddr + 256 * k + 32 * b + j ∧
        checkValuesAddr + 256 * k + 32 * b + j <
          checkValuesAddr + (LEAF_SIZE / 8) * (input.positions.attach.sort (fun i j => i.val ≤ j.val)).length := by
      rw [hlenA]; change _ ≤ _ ∧ _ < checkValuesAddr + 256 * input.positions.card; omega
    have hfind : ((submission.inputBuffers .check input).find? fun b' =>
        decide (b'.address ≤ checkValuesAddr + 256 * k + 32 * b + j ∧
                checkValuesAddr + 256 * k + 32 * b + j < b'.address + b'.length)) =
        some (valuesBuffer checkValuesAddr input.positions input.values) := by
      simp only [Submission.inputBuffers, List.find?_cons, fixedBuffer, positionsBuffer, valuesBuffer,
        check_layout_eq.2.2.1, decide_eq_false hout1, decide_eq_false hout2, decide_eq_true hin3]
    rw [hfind]; simp only [valuesBuffer]
    have hq : (checkValuesAddr + 256 * k + 32 * b + j - checkValuesAddr) / (LEAF_SIZE / 8) = k := by
      change _ / 256 = k; omega
    have hr : (checkValuesAddr + 256 * k + 32 * b + j - checkValuesAddr) % (LEAF_SIZE / 8) = 32 * b + j := by
      change _ % 256 = _; omega
    rw [hq, hr, List.getElem?_eq_getElem hkA, hsubEq]
  have hser := read_serialized_slice _ (input.values ⟨idx, hmem⟩)
    (checkValuesAddr + 256 * k + 32 * b) (32 * b) 32 hbytes
  simpa only [entryBlockDigest, ← Nat.mul_assoc, Nat.reduceMul] using hser

private theorem inputByte_of_find_some (s : Submission) (prog : Program) (inp : Input s.sizes prog)
    (addr : Nat) (buf : InputBuffer)
    (h : (s.inputBuffers prog inp).find?
      (fun b => decide (b.address ≤ addr ∧ addr < b.address + b.length)) = some buf) :
    inputByte s prog inp addr = buf.byteAt (addr - buf.address) := by
  unfold inputByte; rw [h]

private theorem check_init_proof_digest (input : CheckInput) (hpf : input.proof.length ≤ submission.sizes.proof)
    (off : Nat) (halign : off % 8 = 0) (hoff : off + 32 ≤ input.proof.length) :
    readDigest (submission.initialState .check input) (checkProofAddr + off) =
      proofDigest input.proof off := by
  have hcard : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have hcardN : input.positions.card ≤ 16777216 := hcard
  have hpfN : input.proof.length ≤ 11274502848 := by rw [← proof_size_val]; exact hpf
  rw [← readBuffer_32_eq_readDigest _ _ (by rw [check_proof_val]; omega)]
  unfold readBuffer proofDigest
  apply congrArg (BitVec.ofNat 256)
  apply Finset.sum_congr rfl
  intro j hj
  have hj32 : j < 32 := Finset.mem_range.mp hj
  have hlt64 : checkProofAddr + off + j < 2 ^ 64 := by rw [check_proof_val]; omega
  rw [initial_input_byte submission .check input _ hlt64]
  let addr := checkProofAddr + off + j
  let p := fun b : InputBuffer => decide (b.address ≤ addr ∧ addr < b.address + b.length)
  have h1 : p (fixedBuffer submission.layout.commitment input.commitment) = false := by
    apply decide_eq_false
    simp only [fixedBuffer, check_layout_eq.1, check_comm_val, addr, check_proof_val]
    change ¬(_ ∧ _ < 4295032832 + 32); omega
  have h2 : p (positionsBuffer submission.layout.indices input.positions) = false := by
    apply decide_eq_false
    simp only [positionsBuffer, check_layout_eq.2.1, check_idx_val, addr, check_proof_val, Finset.length_sort]
    omega
  have h3 : p (valuesBuffer submission.layout.values input.positions input.values) = false := by
    apply decide_eq_false
    have hlen3 : (valuesBuffer submission.layout.values input.positions input.values).length = 256 * input.positions.card := by
      simp [valuesBuffer, LEAF_SIZE]
    have haddr3 : (valuesBuffer submission.layout.values input.positions input.values).address = checkValuesAddr :=
      check_layout_eq.2.2.1
    dsimp only [addr]
    rw [haddr3, hlen3, check_val_val, check_proof_val]; omega
  have h4 : p ⟨submission.layout.proof, input.proof.length, fun i => input.proof[i]?.getD 0⟩ = true := by
    apply decide_eq_true
    simp only [check_layout_eq.2.2.2.1, addr]; omega
  have hfind : (submission.inputBuffers .check input).find? p =
      some ⟨submission.layout.proof, input.proof.length, fun i => input.proof[i]?.getD 0⟩ := by
    simp only [Submission.inputBuffers]
    rw [List.find?_cons_of_neg (by simp [h1]),
        List.find?_cons_of_neg (by simp [h2]),
        List.find?_cons_of_neg (by simp [h3]),
        List.find?_cons_of_pos h4]
  rw [inputByte_of_find_some submission .check input addr _ hfind]
  dsimp only [addr]
  rw [check_layout_eq.2.2.2.1, show checkProofAddr + off + j - checkProofAddr = off + j by omega]

/-! ## 3. Helper Bridges: Mode-1 Claims & Bottom-Record Equivalence -/

private theorem capsBefore_pos_eq (P : Fin 16 → Bool) :
    ∀ (n : Nat) (hn : n ≤ 16) (j : Nat) (hj : j < (capsBefore P n).length),
      (capsBefore P ((capsBefore P n)[j]'hj).val).length = j
  | 0, _, j, hj => by simp [capsBefore] at hj
  | m + 1, hn, j, hj => by
    have hstep : capsBefore P (m + 1) =
        capsBefore P m ++ (if P ⟨m, by omega⟩ then [⟨m, by omega⟩] else []) := by
      unfold capsBefore
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
          List.filter_append, List.getElem_finRange]
      simp only [Fin.cast_mk, List.filter_cons, List.filter_nil]
    by_cases hjm : j < (capsBefore P m).length
    · have helem : (capsBefore P (m + 1))[j]'hj = (capsBefore P m)[j]'hjm := by
        simp only [hstep, List.getElem_append_left hjm]
      rw [helem]; exact capsBefore_pos_eq P m (by omega) j hjm
    · have hP : P ⟨m, by omega⟩ = true := by
        by_contra hF
        have hF' : P ⟨m, by omega⟩ = false := Bool.eq_false_iff.mpr hF
        simp only [hstep, hF', Bool.false_eq_true, ↓reduceIte, List.append_nil] at hj
        omega
      have hlenEq : (capsBefore P (m + 1)).length = (capsBefore P m).length + 1 := by
        simp [hstep, hP]
      have hjEq : j = (capsBefore P m).length := by omega
      have helem : (capsBefore P (m + 1))[j]'hj = ⟨m, by omega⟩ := by
        simp only [hstep, hP, ↓reduceIte, hjEq, List.getElem_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem_cons_zero]
      rw [helem]; exact hjEq.symm

private theorem list_getElem_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2)
    (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length) : l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

private theorem capsOf_claims_eq_zip (P : Fin 16 → Bool) (capVal : Nat → Digest) :
    let t := (capsOf P).length
    let capRoots := (List.range t).map capVal
    let y : Fin 16 → GF256 := fun c =>
      digestToGF (if P c then capVal (capsBefore P c.val).length else 0)
    (capsOf P).map (fun c => (c, y c)) =
      (capsOf P).zip (capRoots.map digestToGF) := by
  intro t capRoots y
  have hlen1 : ((capsOf P).map (fun c => (c, y c))).length = t := by simp [t]
  have hlen2 : ((capsOf P).zip (capRoots.map digestToGF)).length = t := by simp [t, capRoots]
  apply List.ext_getElem (by rw [hlen1, hlen2])
  intro k hk1 hk2
  have hkt : k < (capsOf P).length := by rw [hlen1] at hk1; exact hk1
  rw [List.getElem_map, List.getElem_zip]
  have hcapR : (capRoots.map digestToGF)[k]'(by simp [capRoots]; exact hkt) = digestToGF (capVal k) := by
    simp [capRoots]
  rw [hcapR]
  let c : Fin 16 := (capsOf P)[k]'hkt
  have hmem : c ∈ (List.finRange 16).filter P := List.getElem_mem (l := capsOf P) hkt
  have hpred : P c = true := (List.mem_filter.mp hmem).2
  have heqList : capsBefore P 16 = capsOf P := by simp [capsBefore, capsOf, List.take_of_length_le]
  have hk16 : k < (capsBefore P 16).length := by rw [heqList]; exact hkt
  have hc16 : (capsBefore P 16)[k]'hk16 = c := list_getElem_of_eq heqList k hk16 hkt
  have hpos_eq : (capsBefore P c.val).length = k := by
    rw [← hc16]; exact capsBefore_pos_eq P 16 (Nat.le_refl 16) k hk16
  change (c, y c) = (c, digestToGF (capVal k))
  simp only [y, hpred, ↓reduceIte, hpos_eq]

private theorem touched_claims_eq_zip (positions : Positions) (capVal : Nat → Digest) :
    let t := (touchedCaps positions).length
    let capRoots := (List.range t).map capVal
    let y : Fin 16 → GF256 := fun c =>
      digestToGF (if touchedPred positions c then capVal (capsBefore (touchedPred positions) c.val).length else 0)
    (touchedCaps positions).map (fun c => (c, y c)) =
      (touchedCaps positions).zip (capRoots.map digestToGF) := by
  have h := capsOf_claims_eq_zip (touchedPred positions) capVal
  rwa [capsOf_touchedPred] at h

private theorem touchedPred_of_sorted_pos (positions : Positions) (k : Nat) (hk : k < positions.card) :
    let idx := (positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)
    touchedPred positions ⟨idx.val / 2 ^ 20, by have := idx.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩ = true := by
  intro idx
  have hmem : idx ∈ positions := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  unfold touchedPred
  rw [decide_eq_true_eq]
  exact ⟨idx, hmem, rfl⟩

private theorem bottomRecordOk_iff_checkBottomOk (compress : Compression) (input : CheckInput)
    (hpf : input.proof.length ≤ submission.sizes.proof)
    (s : MachineState) (caps : Fin 16 → Digest) (hdr : Nat)
    (hhdrA : hdr % 8 = 0) (hhdrLen : hdr + 672 * input.positions.card ≤ input.proof.length)
    (hmem : ∀ w : Word, scratchState + 0x1000 ≤ w.toNat →
      s.getMem w = (submission.initialState .check input).getMem w) :
    (∀ k < input.positions.card,
      bottomRecordOk compress s caps checkIndicesAddr checkValuesAddr (checkProofAddr + hdr) k) ↔
    checkBottomOk compress input caps hdr := by
  have hcard : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have hcardN : input.positions.card ≤ 16777216 := hcard
  have hpfN : input.proof.length ≤ 11274502848 := by rw [← proof_size_val]; exact hpf
  have hread_eq : ∀ addr, scratchState + 0x1000 ≤ addr → addr + 32 < 2 ^ 64 →
      readDigest s addr = readDigest (submission.initialState .check input) addr := fun addr hlo hhi =>
    readDigest_congr s (submission.initialState .check input) addr (fun j hj =>
      hmem _ (by rw [toNat_ofNat64 _ (by omega)]; omega))
  have hitem : ∀ k (hk : k < input.positions.card),
      let idx := (input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)
      let hmemI : idx ∈ input.positions := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      let val := input.values ⟨idx, hmemI⟩
      let brec := proofBottomRecord input.proof (hdr + 672 * k)
      let capIdx : Fin 16 := ⟨idx.val / 2 ^ 20, by have := idx.isLt; unfold LENGTH LOG_LENGTH at this; omega⟩
      bottomRecordOk compress s caps checkIndicesAddr checkValuesAddr (checkProofAddr + hdr) k ↔
        climbPath compress (leafDigest compress brec.1 val) idx.val brec.2 = caps capIdx := by
    intro k hk idx hmemI val brec capIdx
    have hidxLt : idx.val < 16777216 := idx.isLt
    have hidx_w : readWord64 s (checkIndicesAddr + 8 * k) = BitVec.ofNat 64 idx.val := by
      unfold readWord64
      rw [hmem _ (by rw [toNat_ofNat64 _ (by rw [check_idx_val]; omega), check_idx_val, scratch_state_val]; omega)]
      exact check_init_index input k hk
    have hpos_val : (readWord64 s (checkIndicesAddr + 8 * k)).toNat = idx.val := by
      rw [hidx_w, toNat_ofNat64 _ (by omega)]
    have hbrec : readBottomRecord s (checkProofAddr + hdr + 672 * k) = brec := by
      dsimp only [readBottomRecord, brec, proofBottomRecord]
      apply Prod.ext <;> dsimp only
      · rw [hread_eq _ (by rw [check_proof_val, scratch_state_val]; omega) (by rw [check_proof_val]; omega),
            Nat.add_assoc]
        exact check_init_proof_digest input hpf (hdr + 672 * k) (by omega) (by omega)
      · apply List.map_congr_left; intro l hl
        have hl20 : l < 20 := by simpa [vcrBottomDepth] using hl
        rw [hread_eq _ (by rw [check_proof_val, scratch_state_val]; omega) (by rw [check_proof_val]; omega),
            show checkProofAddr + hdr + 672 * k + 32 + 32 * l = checkProofAddr + (hdr + 672 * k + 32 + 32 * l) by omega]
        exact check_init_proof_digest input hpf (hdr + 672 * k + 32 + 32 * l) (by omega) (by omega)
    have hleaf : leafPure compress 8 (readBottomRecord s (checkProofAddr + hdr + 672 * k)).1
          (fun b => readDigest s (checkValuesAddr + 256 * k + 32 * b)) 0 =
        leafDigest compress brec.1 val := by
      unfold leafDigest; rw [hbrec]
      have hlp : ∀ n acc i, i + n ≤ 8 →
          leafPure compress n acc (fun b => readDigest s (checkValuesAddr + 256 * k + 32 * b)) i =
          leafPure compress n acc (entryBlockDigest val) i := by
        intro n; induction n with
        | zero => intro _ _ _; rfl
        | succ m ih =>
          intro acc i hi
          simp only [leafPure]
          have hblk : readDigest s (checkValuesAddr + 256 * k + 32 * i) = entryBlockDigest val i := by
            rw [hread_eq _ (by rw [check_val_val, scratch_state_val]; omega) (by rw [check_val_val]; omega)]
            exact check_init_value_block input k hk i (by omega)
          rw [hblk]; exact ih _ (i + 1) (by omega)
      exact hlp 8 _ 0 (by omega)
    change (∃ hlt, climbPath compress _ _ _ = caps ⟨_ / 2 ^ 20, hlt⟩) ↔ _
    rw [hleaf, hbrec, hpos_val]
    constructor
    · rintro ⟨_, heq⟩; exact heq
    · intro heq; exact ⟨by omega, heq⟩
  constructor <;> intro hall k hk
  · exact (hitem k hk).mp (hall k hk)
  · exact (hitem k hk).mpr (hall k hk)

/-! ## 4. Step-Budget Arithmetic Bounds -/

private theorem checkMode0Steps_le : checkMode0Steps ≤ 5000000 := by decide
private theorem checkM1RoundsPassSteps_le : checkM1RoundsPassSteps ≤ 5000000 := by decide
private theorem checkM1RoundsFailSteps_le : checkM1AllRoundsSteps + (19 + VcrSubGfMul.gfMulStepCount) ≤ 5000000 := by decide
private theorem checkM1SeedsSteps_le : checkM1SeedsSteps ≤ 500 := by decide
private theorem checkM1QueriesMaxSteps_le : checkM1QueriesMaxSteps ≤ 50000000 := by decide
private theorem checkM1RdxSteps_le (t : Nat) (ht : t ≤ 16) : checkM1RdxSteps t ≤ 500000 := by
  have h0 : checkM1RdxSteps 16 ≤ 500000 := by decide
  have hmono : checkM1RdxSteps t ≤ checkM1RdxSteps 16 := by
    unfold checkM1RdxSteps
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
  exact Nat.le_trans hmono h0

private theorem hi_ge_off (a b c w : Nat) (h : b ≤ c) (hw : a + c ≤ w) : a + b ≤ w := by omega

private theorem ct_r1 (c : Compression) (rt : Digest) (m : Nat) (pf : VCRUpperProof) :
    combine c (combine c (computeTranscript c rt m pf).gamma pf.c00) pf.c02 = (computeTranscript c rt m pf).r1 := rfl
private theorem ct_r2 (c : Compression) (rt : Digest) (m : Nat) (pf : VCRUpperProof) :
    combine c (combine c (combine c (computeTranscript c rt m pf).r1 pf.rt1) pf.c10) pf.c12 = (computeTranscript c rt m pf).r2 := rfl
private theorem ct_r3 (c : Compression) (rt : Digest) (m : Nat) (pf : VCRUpperProof) :
    combine c (combine c (combine c (computeTranscript c rt m pf).r2 pf.rt2) pf.c20) pf.c22 = (computeTranscript c rt m pf).r3 := rfl
private theorem ct_r4 (c : Compression) (rt : Digest) (m : Nat) (pf : VCRUpperProof) :
    combine c (combine c (combine c (computeTranscript c rt m pf).r3 pf.rt3) pf.c30) pf.c32 = (computeTranscript c rt m pf).r4 := rfl
private theorem ct_trFinal (c : Compression) (rt : Digest) (m : Nat) (pf : VCRUpperProof) :
    combine c (computeTranscript c rt m pf).r4 pf.zeta' = (computeTranscript c rt m pf).trFinal := rfl
private theorem ct_seeds (c : Compression) (rt : Digest) (m : Nat) (pf : VCRUpperProof) (i : Fin vcrNumSeeds) :
    combine c (computeTranscript c rt m pf).trFinal (querySeedTag i.val) =
      (computeTranscript c rt m pf).seeds i := rfl

private theorem readBaseFoldQueryProof_eq_proofQueryProof (s : MachineState) (proof : List Byte)
    (base off0 : Nat)
    (h : ∀ off, off % 8 = 0 → off + 32 ≤ bfQueryBytes →
      readDigest s (base + off) = proofDigest proof (off0 + off)) :
    readBaseFoldQueryProof s base = proofQueryProof proof off0 := by
  unfold readBaseFoldQueryProof proofQueryProof
  simp only [BaseFoldQueryProof.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero] using h 0 (by omega) (by decide)
  · exact h 32 (by omega) (by decide)
  · apply List.map_congr_left; intro d hd
    have hd5 : d < 5 := List.mem_range.mp hd
    simpa only [Nat.add_assoc] using h (64 + 32 * d) (by omega) (by unfold bfQueryBytes; omega)
  · exact h 224 (by omega) (by decide)
  · apply List.map_congr_left; intro d hd
    have hd4 : d < 4 := List.mem_range.mp hd
    simpa only [Nat.add_assoc] using h (256 + 32 * d) (by omega) (by unfold bfQueryBytes; omega)
  · exact h 384 (by omega) (by decide)
  · apply List.map_congr_left; intro d hd
    have hd3 : d < 3 := List.mem_range.mp hd
    simpa only [Nat.add_assoc] using h (416 + 32 * d) (by omega) (by unfold bfQueryBytes; omega)
  · exact h 512 (by omega) (by decide)
  · apply List.map_congr_left; intro d hd
    have hd2 : d < 2 := List.mem_range.mp hd
    simpa only [Nat.add_assoc] using h (544 + 32 * d) (by omega) (by unfold bfQueryBytes; omega)

private theorem sim_comp_det (oracle : Oracle) (n1 n2 : Nat)
    (s s1 : MachineState) (c1 o1 : Nat)
    (h1 : (simulateQ (detImpl oracle) (execute (submission.image .check) n1 s false) : Execution) =
      ⟨.unfinished, s1, c1, o1⟩) :
    (simulateQ (detImpl oracle) (execute (submission.image .check) (n1 + n2) s false) : Execution) =
      ((simulateQ (detImpl oracle) (execute (submission.image .check) n2 s1 false) : Execution)).charge c1 o1 := by
  have h := sim_execute_compose (detImpl oracle) (submission.image .check) n1 n2 s s1 c1 o1 h1
  exact h

private theorem sim_comp_pure_det (oracle : Oracle) (n1 n2 : Nat)
    (s s1 : MachineState) (c1 : Nat)
    (h1 : execute (submission.image .check) n1 s false = pure ⟨.unfinished, s1, c1, 0⟩) :
    (simulateQ (detImpl oracle) (execute (submission.image .check) (n1 + n2) s false) : Execution) =
      ((simulateQ (detImpl oracle) (execute (submission.image .check) n2 s1 false) : Execution)).charge c1 0 :=
  sim_comp_det oracle n1 n2 s s1 c1 0 (by rw [h1]; rfl)

private theorem sim_comp_chain (oracle : Oracle) (n1 n2 : Nat)
    (s s1 s2 : MachineState) (e : Exit) (c1 o1 c2 o2 : Nat)
    (h1 : (simulateQ (detImpl oracle) (execute (submission.image .check) n1 s false) : Execution) =
      ⟨.unfinished, s1, c1, o1⟩)
    (h2 : (simulateQ (detImpl oracle) (execute (submission.image .check) n2 s1 false) : Execution) =
      ⟨e, s2, c2, o2⟩) :
    (simulateQ (detImpl oracle) (execute (submission.image .check) (n1 + n2) s false) : Execution) =
      ⟨e, s2, c1 + c2, o1 + o2⟩ := by
  rw [sim_comp_det oracle n1 n2 s s1 c1 o1 h1, h2]; rfl

private theorem sim_comp_chain_pure (oracle : Oracle) (n1 n2 : Nat)
    (s s1 s2 : MachineState) (e : Exit) (c1 c2 o2 : Nat)
    (h1 : execute (submission.image .check) n1 s false = pure ⟨.unfinished, s1, c1, 0⟩)
    (h2 : (simulateQ (detImpl oracle) (execute (submission.image .check) n2 s1 false) : Execution) =
      ⟨e, s2, c2, o2⟩) :
    (simulateQ (detImpl oracle) (execute (submission.image .check) (n1 + n2) s false) : Execution) =
      ⟨e, s2, c1 + c2, o2⟩ := by
  simpa only [Nat.zero_add] using sim_comp_chain oracle n1 n2 s s1 s2 e c1 0 c2 o2 (by rw [h1]; rfl) h2

/-! ## 5. Top-Level Deterministic Execution Theorem for `submission.image .check` -/

private theorem execute_check_det_mode0 (oracle : Oracle) (input : CheckInput)
    (hpf : input.proof.length ≤ submission.sizes.proof)
    (hq0 : input.positions.card ≠ 0) (hqM0 : input.positions.card < canopyModeThreshold) :
    let res := (simulateQ (detImpl oracle)
      (execute (submission.image .check) (submission.steps .check)
        (submission.initialState .check input) false) : Execution)
    res.exit ≠ .unfinished ∧
    (res.exit = .success ↔ checkSpec oracle.compression input) ∧
    res.oracleCalls ≤ checkMaxCalls input.positions.card (touchedCaps input.positions).length := by
  intro res
  set s0 := submission.initialState .check input
  set nQ := input.positions.card
  have hcard : nQ ≤ LENGTH := by simpa [nQ, Index] using Finset.card_le_univ input.positions
  have hcardN : nQ ≤ 16777216 := hcard
  have hpfN : input.proof.length ≤ 11274502848 := by rw [← proof_size_val]; exact hpf
  have hstepsN : submission.steps .check = 214781919232 := check_steps_val
  have ⟨h0_pc, h0_x2, h0_x11, h0_x13, h0_x14, h0_x15, h0_x16, h0_x17⟩ := check_init_regs input
  have h0_tw : HasTwiddles (submission.image .check) s0 := check_init_twiddles input hpf
  rcases execute_check_entry s0 checkCommitAddr checkIndicesAddr checkValuesAddr checkProofAddr
    nQ input.proof.length h0_pc h0_x11 h0_x13 h0_x14 h0_x15 h0_x16 h0_x17
    (by omega) with ⟨_, hEntryM0, _⟩
  have hqPos : 0 < nQ := by omega
  have hq128 : nQ < 128 := hqM0
  rcases hEntryM0 hqPos hq128 with
    ⟨s1, hs1_pc, hs1_mem, hs1_x2, hs1_x26, hs1_x24, hs1_x8, hs1_x25, hs1_x27, hs1_x17, hs1_x3, hs1_x21, hs1_ex⟩
  have hs1_tw : HasTwiddles (submission.image .check) s1 :=
    hasTwiddles_of_mem_eq s0 s1 h0_tw hs1_x2 (fun w _ => by simp [MachineState.getMem, hs1_mem])
  have hmode0 := execute_check_mode0 (detImpl oracle) oracle.compression (fun _ => rfl)
    s1 (submission.steps .check - (16 + checkMode0Steps + 15))
    checkCommitAddr checkIndicesAddr checkValuesAddr checkProofAddr nQ input.proof.length
    (by rw [check_comm_val]) (by rw [check_comm_val, mem_bytes_val]; omega)
    (by rw [check_comm_val, scratch_state_val]; omega)
    (by rw [check_proof_val]) (by rw [check_proof_val, mem_bytes_val]; omega)
    (by rw [check_proof_val, scratch_state_val]; omega)
    hq128 (by omega) hs1_tw hs1_pc hs1_x26 hs1_x24 hs1_x8 hs1_x25 hs1_x27 hs1_x17 hs1_x3 hs1_x21
  have hm0StepsLe := checkMode0Steps_le
  focus
      by_cases hlen : input.proof.length = mode0HeaderBytes + 672 * nQ
      · have hlen512 : input.proof.length = 512 + 672 * nQ := hlen
        have hy_eq : (fun c : Fin 16 => (⟨readDigest s1 (checkProofAddr + 32 * c.val)⟩ : GF256)) =
            (fun c : Fin 16 => digestToGF (proofUpperMode0 input.proof c)) := by
          funext c
          have hrd : readDigest s1 (checkProofAddr + 32 * c.val) = proofDigest input.proof (32 * c.val) := by
            rw [readDigest_congr s1 s0 _ (fun _ _ => by simp [MachineState.getMem, hs1_mem])]
            exact check_init_proof_digest input hpf (32 * c.val) (by omega) (by have := c.isLt; omega)
          rw [hrd]; rfl
        have hrt_eq : readDigest s1 checkCommitAddr = input.commitment := by
          rw [readDigest_congr s1 s0 _ (fun _ _ => by simp [MachineState.getMem, hs1_mem])]
          exact check_init_commitment input
        by_cases hroot : cosetTreeRoot oracle.compression 0 (by omega)
            (bfEncode 0 (fun c => digestToGF (proofUpperMode0 input.proof c))) = input.commitment
        · have hroot1 : cosetTreeRoot oracle.compression 0 (by omega)
              (bfEncode 0 (fun c : Fin 16 => ⟨readDigest s1 (checkProofAddr + 32 * c.val)⟩)) =
              readDigest s1 checkCommitAddr := by rw [hy_eq, hrt_eq]; exact hroot
          rcases hmode0.2.2 hlen512 hroot1 with
            ⟨s2, hs2_pc, hs2_x24, hs2_x8, hs2_x25, hs2_x27, hs2_x21, hs2_caps, hs2_mem, hs2_ex⟩
          have hs2_mem0 : ∀ w : Word, scratchState + 0x1000 ≤ w.toNat → s2.getMem w = s0.getMem w :=
            fun w hw => by rw [hs2_mem w hw]; simp [MachineState.getMem, hs1_mem]
          have hs2_caps' : ∀ c : Fin 16, readDigest s2 (scratchY0 + 32 * c.val) = proofUpperMode0 input.proof c := by
            intro c
            have hc := hs2_caps c
            dsimp only at hc
            have hrd : readDigest s1 (checkProofAddr + 32 * c.val) = proofUpperMode0 input.proof c := by
              rw [readDigest_congr s1 s0 _ (fun _ _ => by simp [MachineState.getMem, hs1_mem])]
              exact check_init_proof_digest input hpf (32 * c.val) (by omega) (by have := c.isLt; omega)
            rw [hc, hrd]
          have hs2_posAll : ∀ k < nQ, (readWord64 s2 (checkIndicesAddr + 8 * k)).toNat < 2 ^ 24 := by
            intro k hk
            unfold readWord64
            rw [hs2_mem0 _ (by rw [toNat_ofNat64 _ (by rw [check_idx_val]; omega), check_idx_val, scratch_state_val]; omega),
                check_init_index input k hk, toNat_ofNat64]
            · exact ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).isLt
            · exact Nat.lt_trans ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).isLt
                (by rw [len_val]; omega)
          have hbotIff := bottomRecordOk_iff_checkBottomOk oracle.compression input hpf s2
            (proofUpperMode0 input.proof) mode0HeaderBytes (by decide) (by omega) hs2_mem0
          by_cases hbot : checkBottomOk oracle.compression input (proofUpperMode0 input.proof) mode0HeaderBytes
          · let fuel := submission.steps .check - (16 + checkMode0Steps + (760 * nQ + 3))
            have hst : submission.steps .check = 16 + (checkMode0Steps + (760 * nQ + 3 + fuel)) := by omega
            have hbl := (execute_check_bottom_loop (detImpl oracle) oracle.compression (fun _ => rfl)
              (proofUpperMode0 input.proof) nQ checkIndicesAddr checkValuesAddr (checkProofAddr + 512) fuel s2
              hqPos (by omega)
              (by rw [check_idx_val]) (by rw [check_idx_val, mem_bytes_val]; omega)
              (by rw [check_idx_val, scratch_comp_val]; omega)
              (by rw [check_val_val]) (by rw [check_val_val, mem_bytes_val]; omega)
              (by rw [check_val_val, scratch_comp_val]; omega)
              (by rw [check_proof_val]) (by rw [check_proof_val, mem_bytes_val]; omega)
              (by rw [check_proof_val, scratch_comp_val]; omega)
              hs2_posAll hs2_caps' hs2_pc hs2_x24 hs2_x8 hs2_x25 hs2_x27 hs2_x21).1 (hbotIff.mpr hbot)
            rcases hbl with ⟨s3, cy3, _, hs3_ex⟩
            have hres : res = ⟨.success, s3, 16 + (checkMode0Cycles + cy3), 63 + 28 * nQ⟩ := by
              change (simulateQ (detImpl oracle) (execute (submission.image .check) (submission.steps .check) s0 false) : Execution) = _
              rw [hst, sim_comp_pure_det oracle 16 _ s0 s1 16 hs1_ex,
                  sim_comp_det oracle checkMode0Steps _ s1 s2 checkMode0Cycles 63 hs2_ex, hs3_ex]
              simp only [Execution.charge, Nat.zero_add]; rfl
            rw [hres]
            refine ⟨by simp, ?_, by simp [checkMaxCalls, hq0, hqM0]⟩
            simp only [checkSpec, nQ, hq0, hqM0, ↓reduceIte]
            exact ⟨fun _ => ⟨hlen, hroot, hbot⟩, fun _ => trivial⟩
          · have hnot : ∃ k < nQ, ¬ bottomRecordOk oracle.compression s2 (proofUpperMode0 input.proof)
                checkIndicesAddr checkValuesAddr (checkProofAddr + 512) k := by
              by_contra hall
              push_neg at hall
              exact hbot (hbotIff.mp hall)
            let fuel := submission.steps .check - (16 + checkMode0Steps + (760 * nQ + 15))
            have hst : submission.steps .check = 16 + (checkMode0Steps + (760 * nQ + 15 + fuel)) := by omega
            have hbl := (execute_check_bottom_loop (detImpl oracle) oracle.compression (fun _ => rfl)
              (proofUpperMode0 input.proof) nQ checkIndicesAddr checkValuesAddr (checkProofAddr + 512) fuel s2
              hqPos (by omega)
              (by rw [check_idx_val]) (by rw [check_idx_val, mem_bytes_val]; omega)
              (by rw [check_idx_val, scratch_comp_val]; omega)
              (by rw [check_val_val]) (by rw [check_val_val, mem_bytes_val]; omega)
              (by rw [check_val_val, scratch_comp_val]; omega)
              (by rw [check_proof_val]) (by rw [check_proof_val, mem_bytes_val]; omega)
              (by rw [check_proof_val, scratch_comp_val]; omega)
              hs2_posAll hs2_caps' hs2_pc hs2_x24 hs2_x8 hs2_x25 hs2_x27 hs2_x21).2 hnot
            rcases hbl with ⟨s3, cy3, oc3, _, hoc3, hs3_ex⟩
            have hres : res = ⟨.failure, s3, 16 + (checkMode0Cycles + cy3), 63 + oc3⟩ := by
              change (simulateQ (detImpl oracle) (execute (submission.image .check) (submission.steps .check) s0 false) : Execution) = _
              rw [hst, sim_comp_pure_det oracle 16 _ s0 s1 16 hs1_ex,
                  sim_comp_det oracle checkMode0Steps _ s1 s2 checkMode0Cycles 63 hs2_ex, hs3_ex]
              simp only [Execution.charge, Nat.zero_add]; rfl
            rw [hres]
            refine ⟨by simp, ?_, by simp only [checkMaxCalls, hq0, hqM0, ↓reduceIte]; omega⟩
            simp [checkSpec, nQ, hq0, hqM0, hbot]
        · -- Mode 0 root mismatch
          have hrootNe : cosetTreeRoot oracle.compression 0 (by omega)
              (bfEncode 0 (fun c : Fin 16 => ⟨readDigest s1 (checkProofAddr + 32 * c.val)⟩)) ≠
              readDigest s1 checkCommitAddr := by rw [hy_eq, hrt_eq]; exact hroot
          rcases hmode0.2.1 hlen512 hrootNe with ⟨s2, cy2, _, hs2_ex⟩
          have hst : submission.steps .check =
              16 + (checkMode0Steps + 15 + (submission.steps .check - (16 + checkMode0Steps + 15))) := by omega
          have hres : res = ⟨.failure, s2, 16 + cy2, 63⟩ := by
            change (simulateQ (detImpl oracle) (execute (submission.image .check) (submission.steps .check) s0 false) : Execution) = _
            rw [hst, sim_comp_pure_det oracle 16 _ s0 s1 16 hs1_ex, hs2_ex]
            simp only [Execution.charge, Nat.zero_add]; rfl
          rw [hres]
          refine ⟨by simp, ?_, by simp only [checkMaxCalls, hq0, hqM0, ↓reduceIte]; omega⟩
          simp only [checkSpec, nQ, hq0, hqM0, ↓reduceIte]
          exact ⟨fun h => absurd h (by decide), fun ⟨_, hr, _⟩ => absurd hr hroot⟩
      · -- Mode 0 wrong proof length
        have hlenNe : input.proof.length ≠ 512 + 672 * nQ := hlen
        have hmode0' := execute_check_mode0 (detImpl oracle) oracle.compression (fun _ => rfl)
          s1 (submission.steps .check - 25)
          checkCommitAddr checkIndicesAddr checkValuesAddr checkProofAddr nQ input.proof.length
          (by rw [check_comm_val]) (by rw [check_comm_val, mem_bytes_val]; omega)
          (by rw [check_comm_val, scratch_state_val]; omega)
          (by rw [check_proof_val]) (by rw [check_proof_val, mem_bytes_val]; omega)
          (by rw [check_proof_val, scratch_state_val]; omega)
          hq128 (by omega) hs1_tw hs1_pc hs1_x26 hs1_x24 hs1_x8 hs1_x25 hs1_x27 hs1_x17 hs1_x3 hs1_x21
        rcases hmode0'.1 hlenNe with ⟨s2, cy2, _, hs2_ex⟩
        have hst : submission.steps .check = 16 + (9 + (submission.steps .check - 25)) := by omega
        have hres : res = ⟨.failure, s2, 16 + cy2, 0⟩ := by
          change (simulateQ (detImpl oracle) (execute (submission.image .check) (submission.steps .check) s0 false) : Execution) = _
          rw [hst, sim_comp_pure_det oracle 16 _ s0 s1 16 hs1_ex, hs2_ex]
          simp only [Execution.charge, Nat.zero_add]; rfl
        rw [hres]
        refine ⟨by simp, ?_, by simp only [checkMaxCalls, hq0, hqM0, ↓reduceIte]; omega⟩
        simp [checkSpec, nQ, hq0, hqM0, hlen]

private noncomputable def m1Claim0 (c : Compression) (input : CheckInput) : GF256 :=
  let pf := proofUpperMode1 (touchedCaps input.positions).length input.proof
  let tr := computeTranscript c input.commitment (touchedMask input.positions) pf
  rdxTarget ((touchedCaps input.positions).zip (pf.capRoots.map digestToGF)) (digestToGF tr.gamma)

private noncomputable def m1W0 (c : Compression) (input : CheckInput) : Fin 16 → GF256 :=
  let pf := proofUpperMode1 (touchedCaps input.positions).length input.proof
  let tr := computeTranscript c input.commitment (touchedMask input.positions) pf
  rdxWeight ((touchedCaps input.positions).zip (pf.capRoots.map digestToGF)) (digestToGF tr.gamma)

private theorem execute_check_det_mode1_to_s4 (oracle : Oracle) (input : CheckInput)
    (hpf : input.proof.length ≤ submission.sizes.proof)
    (hq0 : input.positions.card ≠ 0) (hqM0 : ¬ input.positions.card < canopyModeThreshold)
    (hlen : input.proof.length = mode1HeaderBytes (touchedCaps input.positions).length + 672 * input.positions.card) :
    let s0 := submission.initialState .check input
    let nQ := input.positions.card
    let t := (touchedCaps input.positions).length
    let pf := proofUpperMode1 t input.proof
    let tr := computeTranscript oracle.compression input.commitment (touchedMask input.positions) pf
    ∃ (s4 : MachineState) (capTable : Fin 16 → Digest) (cy04 : Nat),
      (∀ c, touchedPred input.positions c → capTable c = mode1CapMap input.positions input.proof c) ∧
      (simulateQ (detImpl oracle)
        (execute (submission.image .check)
          (16 + (checkM1MaskLenSteps nQ + (checkM1CapsSteps t + checkM1RdxSteps t)))
          s0 false) : Execution) =
        ⟨.unfinished, s4, cy04, 1 + t⟩ ∧
      s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 263) ∧
      (∀ w : Word, scratchState + 0x1000 ≤ w.toNat → s4.getMem w = s0.getMem w) ∧
      s4.getReg .x2 = s0.getReg .x2 ∧
      s4.getReg .x3 = BitVec.ofNat 64 scratchState ∧
      s4.getReg .x8 = BitVec.ofNat 64 checkValuesAddr ∧
      s4.getReg .x21 = BitVec.ofNat 64 scratchCompress ∧
      s4.getReg .x24 = BitVec.ofNat 64 checkIndicesAddr ∧
      s4.getReg .x25 = BitVec.ofNat 64 (checkProofAddr + 32 * t) ∧
      s4.getReg .x27 = BitVec.ofNat 64 nQ ∧
      s4.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 0 ∧
      s4.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 8 ∧
      readDigest s4 (scratchState + offRT) = input.commitment ∧
      readDigest s4 (scratchState + offTR) = tr.gamma ∧
      (∀ c : Fin 16, readDigest s4 (scratchY0 + 32 * c.val) = capTable c) ∧
      readDigest s4 (scratchState + offClaim) = (m1Claim0 oracle.compression input).bits ∧
      (∀ v : Fin 16, readDigest s4 (scratchW0 + 32 * v.val) = (m1W0 oracle.compression input v).bits) := by
  intro s0 nQ t pf tr
  have hcard : nQ ≤ LENGTH := by simpa [nQ, Index] using Finset.card_le_univ input.positions
  have hcardN : nQ ≤ 16777216 := hcard
  have htLe : t ≤ 16 := by
    have : t = (capsOf (touchedPred input.positions)).length := by rw [capsOf_touchedPred]
    rw [this]; exact capsOf_length_le _
  have hpfN : input.proof.length ≤ 11274502848 := by rw [← proof_size_val]; exact hpf
  have hstepsN : submission.steps .check = 214781919232 := check_steps_val
  have ⟨h0_pc, h0_x2, h0_x11, h0_x13, h0_x14, h0_x15, h0_x16, h0_x17⟩ := check_init_regs input
  have h0_tw : HasTwiddles (submission.image .check) s0 := check_init_twiddles input hpf
  rcases execute_check_entry s0 checkCommitAddr checkIndicesAddr checkValuesAddr checkProofAddr
    nQ input.proof.length h0_pc h0_x11 h0_x13 h0_x14 h0_x15 h0_x16 h0_x17
    (by omega) with ⟨_, _, hEntryM1⟩
  have hq128 : 128 ≤ nQ := by unfold canopyModeThreshold at hqM0; omega
  have hqPos : 0 < nQ := by omega
  rcases hEntryM1 hq128 with
    ⟨s1, hs1_pc, hs1_mem, hs1_x2, hs1_x26, hs1_x24, hs1_x8, hs1_x25, hs1_x27, hs1_x17, hs1_x3, hs1_x21, hs1_ex⟩
  have hs1_tw : HasTwiddles (submission.image .check) s1 :=
    hasTwiddles_of_mem_eq s0 s1 h0_tw hs1_x2 (fun w _ => by simp [MachineState.getMem, hs1_mem])
  have hs1_rt : readDigest s1 checkCommitAddr = input.commitment := by
    rw [readDigest_congr s1 s0 _ (fun _ _ => by simp [MachineState.getMem, hs1_mem])]
    exact check_init_commitment input
  have hs1_idx : ∀ k (hk : k < nQ),
      s1.getMem (BitVec.ofNat 64 (checkIndicesAddr + 8 * k)) =
        BitVec.ofNat 64 ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val := by
    intro k hk; simp only [MachineState.getMem, hs1_mem]; exact check_init_index input k hk
  have hexpEq : 32 * t + 213184 + 672 * nQ = mode1HeaderBytes t + 672 * nQ := by
    unfold mode1HeaderBytes; omega
  focus
        have hlenExp : input.proof.length = 32 * t + 213184 + 672 * nQ := by rw [hlen, hexpEq]
        rcases (execute_check_m1_mask_len (detImpl oracle) oracle.compression (fun _ => rfl)
          input.positions hqPos input.commitment input.proof.length 0 (by omega) s1
          hs1_pc hs1_x3 hs1_x21 hs1_x24 hs1_x26 hs1_x27 hs1_x17 hs1_rt hs1_idx).2 hlenExp with
          ⟨s2, hs2_pc, hs2_x20, _, hs2_mask, _, hs2_rt, hs2_tr, hs2_reg, hs2_mem, hs2_ex⟩
        have hs2_mem0 : ∀ w : Word,
            (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
            (w.toNat < scratchState ∨ scratchState + 0x400 ≤ w.toNat) →
            s2.getMem w = s0.getMem w := fun w hC hS => by
          rw [hs2_mem w hC hS]; simp [MachineState.getMem, hs1_mem]
        have hs2_hi : ∀ w : Word, scratchState + 0x1000 ≤ w.toNat → s2.getMem w = s0.getMem w :=
          fun w hw => hs2_mem0 w (Or.inr (by rw [scratch_comp_val, scratch_state_val] at *; omega))
                                 (Or.inr (hi_ge_off scratchState 0x400 0x1000 w.toNat (by decide) hw))
        have hs2_x2 : s2.getReg .x2 = s0.getReg .x2 := by
          rw [hs2_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide), hs1_x2]
        have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
          rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide), hs1_x3]
        have hs2_x8 : s2.getReg .x8 = BitVec.ofNat 64 checkValuesAddr := by
          rw [hs2_reg .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide), hs1_x8]
        have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
          rw [hs2_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide), hs1_x21]
        have hs2_x24 : s2.getReg .x24 = BitVec.ofNat 64 checkIndicesAddr := by
          rw [hs2_reg .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide), hs1_x24]
        have hs2_x25 : s2.getReg .x25 = BitVec.ofNat 64 checkProofAddr := by
          rw [hs2_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide), hs1_x25]
        have hs2_x27 : s2.getReg .x27 = BitVec.ofNat 64 nQ := by
          rw [hs2_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide), hs1_x27]
        -- Absorb touched caps (`152 → 208`)
        let capVal : Nat → Digest := fun k => proofDigest input.proof (32 * k)
        have hs2_caps : ∀ k < t, readDigest s2 (checkProofAddr + 32 * k) = capVal k := fun k hk => by
          rw [readDigest_congr s2 s0 _ (fun j hj => hs2_hi _ (by
                rw [toNat_ofNat64 _ (by rw [check_proof_val]; omega), check_proof_val, scratch_state_val]; omega))]
          exact check_init_proof_digest input hpf (32 * k) (by omega)
            (by rw [hlenExp]; omega)
        rcases execute_check_m1_caps (detImpl oracle) oracle.compression (fun _ => rfl)
          input.positions (combine oracle.compression (fsInitTag (touchedMask input.positions)) input.commitment)
          checkProofAddr (by rw [check_proof_val]) (by rw [check_proof_val, scratch_state_val]; omega)
          (by rw [check_proof_val, mem_bytes_val]; omega) capVal s2
          hs2_pc hs2_x3 hs2_x20 hs2_x21 hs2_x25 hs2_mask hs2_tr hs2_caps with
          ⟨s3, hs3_pc, hs3_x25, hs3_tr, hs3_gam, hs3_y0, hs3_reg, hs3_mem, hs3_ex⟩
        have hs3_hi : ∀ w : Word, scratchState + 0x1000 ≤ w.toNat → s3.getMem w = s0.getMem w :=
          fun w hw => by
            rw [hs3_mem w
              (Or.inr (by rw [scratch_comp_val, scratch_state_val] at *; omega))
              (Or.inr (by rw [Nat.add_assoc]; exact hi_ge_off scratchState (offTR + 32) 0x1000 w.toNat (by decide) hw))
              (Or.inr (by rw [Nat.add_assoc]; exact hi_ge_off scratchState (offGamma + 32) 0x1000 w.toNat (by decide) hw))
              (Or.inr (by rw [scratch_y0_val, scratch_state_val] at *; omega))]
            exact hs2_hi w hw
        have hs3_x2 : s3.getReg .x2 = s0.getReg .x2 := by
          rw [hs3_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), hs2_x2]
        have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
          rw [hs3_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), hs2_x3]
        have hs3_x8 : s3.getReg .x8 = BitVec.ofNat 64 checkValuesAddr := by
          rw [hs3_reg .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), hs2_x8]
        have hs3_x21 : s3.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
          rw [hs3_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), hs2_x21]
        have hs3_x24 : s3.getReg .x24 = BitVec.ofNat 64 checkIndicesAddr := by
          rw [hs3_reg .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), hs2_x24]
        have hs3_x27 : s3.getReg .x27 = BitVec.ofNat 64 nQ := by
          rw [hs3_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), hs2_x27]
        have hs3_mask : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) =
            BitVec.ofNat 64 (touchedMask input.positions) := by
          rw [hs3_mem _
            (Or.inr (by rw [toNat_ofNat64 _ (by unfold scratchState offSavedMask; omega)]; unfold scratchCompress scratchState offSavedMask; omega))
            (Or.inr (by rw [toNat_ofNat64 _ (by unfold scratchState offSavedMask; omega)]; unfold offSavedMask offTR; omega))
            (Or.inr (by rw [toNat_ofNat64 _ (by unfold scratchState offSavedMask; omega)]; unfold offSavedMask offGamma; omega))
            (Or.inr (by rw [toNat_ofNat64 _ (by unfold scratchState offSavedMask; omega)]; unfold scratchY0 scratchState offSavedMask; omega)),
            hs2_mask]
        have hs3_rt : readDigest s3 (scratchState + offRT) = input.commitment := by
          rw [readDigest_congr s3 s2 _ (fun j hj => hs3_mem _
            (Or.inr (by rw [toNat_ofNat64 _ (by unfold scratchState offRT; omega)]; unfold scratchCompress scratchState offRT; omega))
            (Or.inl (by rw [toNat_ofNat64 _ (by unfold scratchState offRT; omega)]; unfold offRT offTR; omega))
            (Or.inl (by rw [toNat_ofNat64 _ (by unfold scratchState offRT; omega)]; unfold offRT offGamma; omega))
            (Or.inr (by rw [toNat_ofNat64 _ (by unfold scratchState offRT; omega)]; unfold scratchY0 scratchState offRT; omega))),
            hs2_rt]
        have hs3_w0 : ∀ c (hc : c < 16), readDigest s3 (scratchW0 + 32 * c) = (0 : GF256).bits := fun c hc => by
          rw [readDigest_congr s3 s0 _ (fun j hj => by
            have htn := toNat_ofNat64 (scratchW0 + 32 * c + 8 * j) (by rw [scratch_w0_val]; omega)
            rw [hs3_mem _
              (Or.inr (by rw [htn, scratch_w0_val, scratch_comp_val]; omega))
              (Or.inl (by rw [htn, scratch_w0_val, scratch_state_val]; unfold offTR; omega))
              (Or.inl (by rw [htn, scratch_w0_val, scratch_state_val]; unfold offGamma; omega))
              (Or.inr (by rw [htn, scratch_w0_val, scratch_y0_val]; omega))]
            exact hs2_mem0 _
              (Or.inr (by rw [htn, scratch_w0_val, scratch_comp_val]; omega))
              (Or.inl (by rw [htn, scratch_w0_val, scratch_state_val]; omega)))]
          exact check_init_scratchW0_zero input c hc
        -- Identify `gammaD` with `tr.gamma` of `pf := proofUpperMode1 t input.proof`
        let pf := proofUpperMode1 t input.proof
        let tr := computeTranscript oracle.compression input.commitment (touchedMask input.positions) pf
        have hgam_eq : (List.range t).foldl (fun acc k => combine oracle.compression acc (capVal k))
            (combine oracle.compression (fsInitTag (touchedMask input.positions)) input.commitment) = tr.gamma := by
          dsimp only [tr, computeTranscript, fsAbsorbCaps, pf, proofUpperMode1]
          rw [List.foldl_map]
        rw [hgam_eq] at hs3_tr hs3_gam
        -- `capTable` agrees with `mode1CapMap` on every touched cap (all queried positions)
        let capTable : Fin 16 → Digest := fun c => readDigest s3 (scratchY0 + 32 * c.val)
        have hcapTable_eq : ∀ c : Fin 16, touchedPred input.positions c = true →
            capTable c = mode1CapMap input.positions input.proof c := fun c hc => by
          simp only [capTable, mode1CapMap, hc, ↓reduceIte]
          exact hs3_y0 c.val c.isLt hc
        -- RDX claim & weight setup (`208 → 263`)
        let yRdx : Fin 16 → GF256 := fun c => digestToGF (mode1CapMap input.positions input.proof c)
        have hs3_yRdx : ∀ c (hc : c < 16), touchedPred input.positions ⟨c, hc⟩ = true →
            readDigest s3 (scratchY0 + 32 * c) = (yRdx ⟨c, hc⟩).bits := fun c hc hp => by
          simpa [yRdx, digestToGF, mode1CapMap, hp] using hs3_y0 c hc hp
        rcases execute_check_m1_rdx input.positions yRdx (digestToGF tr.gamma) s3
          hs3_pc hs3_x3 hs3_mask (by simpa [digestToGF] using hs3_gam) hs3_yRdx hs3_w0 with
          ⟨s4, hs4_pc, hs4_clm, hs4_w0, hs4_rnd, hs4_hf, hs4_reg, hs4_mem, hs4_ex⟩
        have hs4_hi : ∀ w : Word, scratchState + 0x1000 ≤ w.toNat → s4.getMem w = s0.getMem w :=
          fun w hw => by
            have hneR : w ≠ BitVec.ofNat 64 (scratchState + offSavedRound) := fun h => by
              rw [h, toNat_ofNat64 _ (by unfold scratchState offSavedRound; omega)] at hw
              unfold offSavedRound at hw; omega
            have hneH : w ≠ BitVec.ofNat 64 (scratchState + offSavedHalfMsg) := fun h => by
              rw [h, toNat_ofNat64 _ (by unfold scratchState offSavedHalfMsg; omega)] at hw
              unfold offSavedHalfMsg at hw; omega
            rw [hs4_mem w
              (Or.inr (by rw [Nat.add_assoc]; exact hi_ge_off scratchState (offClaim + 32) 0x1000 w.toNat (by decide) hw))
              (Or.inr (by rw [Nat.add_assoc]; exact hi_ge_off scratchState (offTmpC + 64) 0x1000 w.toNat (by decide) hw))
              hneR hneH
              (Or.inr (by rw [scratch_w0_val, scratch_state_val] at *; omega))]
            exact hs3_hi w hw
        have hs4_x2 : s4.getReg .x2 = s0.getReg .x2 := by
          rw [hs4_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x2]
        have hs4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState := by
          rw [hs4_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x3]
        have hs4_x8 : s4.getReg .x8 = BitVec.ofNat 64 checkValuesAddr := by
          rw [hs4_reg .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x8]
        have hs4_x21 : s4.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
          rw [hs4_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x21]
        have hs4_x24 : s4.getReg .x24 = BitVec.ofNat 64 checkIndicesAddr := by
          rw [hs4_reg .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x24]
        have hs4_x25 : s4.getReg .x25 = BitVec.ofNat 64 (checkProofAddr + 32 * t) := by
          rw [hs4_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x25]
        have hs4_x27 : s4.getReg .x27 = BitVec.ofNat 64 nQ := by
          rw [hs4_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x27]
        have hs4_rt : readDigest s4 (scratchState + offRT) = input.commitment := by
          rw [readDigest_congr s4 s3 _ (fun j hj => by
            have htn := toNat_ofNat64 (scratchState + offRT + 8 * j) (by unfold scratchState offRT; omega)
            exact hs4_mem _
              (Or.inl (by rw [htn]; unfold offRT offClaim; omega))
              (Or.inl (by rw [htn]; unfold offRT offTmpC; omega))
              (fun h => by have := congrArg BitVec.toNat h; rw [htn, toNat_ofNat64 _ (by unfold scratchState offSavedRound; omega)] at this; unfold offRT offSavedRound at this; omega)
              (fun h => by have := congrArg BitVec.toNat h; rw [htn, toNat_ofNat64 _ (by unfold scratchState offSavedHalfMsg; omega)] at this; unfold offRT offSavedHalfMsg at this; omega)
              (Or.inr (by rw [htn, scratch_w0_val, scratch_state_val]; unfold offRT; omega))), hs3_rt]
        have hs4_tr : readDigest s4 (scratchState + offTR) = tr.gamma := by
          rw [readDigest_congr s4 s3 _ (fun j hj => by
            have htn := toNat_ofNat64 (scratchState + offTR + 8 * j) (by unfold scratchState offTR; omega)
            exact hs4_mem _
              (Or.inl (by rw [htn]; unfold offTR offClaim; omega))
              (Or.inl (by rw [htn]; unfold offTR offTmpC; omega))
              (fun h => by have := congrArg BitVec.toNat h; rw [htn, toNat_ofNat64 _ (by unfold scratchState offSavedRound; omega)] at this; unfold offTR offSavedRound at this; omega)
              (fun h => by have := congrArg BitVec.toNat h; rw [htn, toNat_ofNat64 _ (by unfold scratchState offSavedHalfMsg; omega)] at this; unfold offTR offSavedHalfMsg at this; omega)
              (Or.inr (by rw [htn, scratch_w0_val, scratch_state_val]; unfold offTR; omega))), hs3_tr]
        have hs4_y0 : ∀ c : Fin 16, readDigest s4 (scratchY0 + 32 * c.val) = capTable c := fun c =>
          readDigest_congr s4 s3 _ (fun j hj => by
            have htn := toNat_ofNat64 (scratchY0 + 32 * c.val + 8 * j) (by rw [scratch_y0_val]; omega)
            exact hs4_mem _
              (Or.inl (by rw [htn, scratch_y0_val, scratch_state_val]; unfold offClaim; omega))
              (Or.inl (by rw [htn, scratch_y0_val, scratch_state_val]; unfold offTmpC; omega))
              (fun h => by have := congrArg BitVec.toNat h; rw [htn, toNat_ofNat64 _ (by unfold scratchState offSavedRound; omega), scratch_y0_val, scratch_state_val] at this; unfold offSavedRound at this; omega)
              (fun h => by have := congrArg BitVec.toNat h; rw [htn, toNat_ofNat64 _ (by unfold scratchState offSavedHalfMsg; omega), scratch_y0_val, scratch_state_val] at this; unfold offSavedHalfMsg at this; omega)
              (Or.inl (by rw [htn, scratch_y0_val, scratch_w0_val]; omega)))
        -- Identify RDX `claims` with `verifyUpperMode1`'s `claims`
        have hclaims_eq : (touchedCaps input.positions).map (fun c => (c, yRdx c)) =
            (touchedCaps input.positions).zip (pf.capRoots.map digestToGF) := by
          dsimp only [yRdx, mode1CapMap, pf, proofUpperMode1]
          exact touched_claims_eq_zip input.positions capVal
        rw [hclaims_eq] at hs4_clm hs4_w0
        have h4' : (simulateQ (detImpl oracle) (execute (submission.image .check) (checkM1RdxSteps t) s3 false) : Execution) =
            ⟨.unfinished, s4, checkM1RdxSteps t, 0⟩ := by rw [hs4_ex]; rfl
        have h34 := sim_comp_chain oracle (checkM1CapsSteps t) (checkM1RdxSteps t) s2 s3 s4 .unfinished
          (checkM1CapsCycles t) t (checkM1RdxSteps t) 0 hs3_ex h4'
        have h24 := sim_comp_chain oracle (checkM1MaskLenSteps nQ) _ s1 s2 s4 .unfinished
          (checkM1MaskLenCycles nQ) 1 _ _ hs2_ex h34
        have h04_raw := sim_comp_chain_pure oracle 16 _ s0 s1 s4 .unfinished 16 _ _ hs1_ex h24
        have h04_ex : (simulateQ (detImpl oracle)
            (execute (submission.image .check)
              (16 + (checkM1MaskLenSteps nQ + (checkM1CapsSteps t + checkM1RdxSteps t)))
              s0 false) : Execution) =
            ⟨.unfinished, s4,
              16 + (checkM1MaskLenCycles nQ + (checkM1CapsCycles t + checkM1RdxSteps t)),
              1 + t⟩ := by
          rw [Nat.add_zero] at h04_raw
          exact h04_raw
        exact ⟨s4, capTable, 16 + (checkM1MaskLenCycles nQ + (checkM1CapsCycles t + checkM1RdxSteps t)),
          hcapTable_eq, h04_ex, hs4_pc, hs4_hi, hs4_x2, hs4_x3, hs4_x8, hs4_x21, hs4_x24, hs4_x25,
          hs4_x27, hs4_rnd, hs4_hf, hs4_rt, hs4_tr, hs4_y0, hs4_clm, hs4_w0⟩

set_option maxHeartbeats 800000 in
private theorem execute_check_det_mode1 (oracle : Oracle) (input : CheckInput)
    (hpf : input.proof.length ≤ submission.sizes.proof)
    (hq0 : input.positions.card ≠ 0) (hqM0 : ¬ input.positions.card < canopyModeThreshold) :
    let res := (simulateQ (detImpl oracle)
      (execute (submission.image .check) (submission.steps .check)
        (submission.initialState .check input) false) : Execution)
    res.exit ≠ .unfinished ∧
    (res.exit = .success ↔ checkSpec oracle.compression input) ∧
    res.oracleCalls ≤ checkMaxCalls input.positions.card (touchedCaps input.positions).length := by
  intro res
  set s0 := submission.initialState .check input
  set nQ := input.positions.card
  set t := (touchedCaps input.positions).length
  have hcard : nQ ≤ LENGTH := by simpa [nQ, Index] using Finset.card_le_univ input.positions
  have hcardN : nQ ≤ 16777216 := hcard
  have htLe : t ≤ 16 := by
    have : t = (capsOf (touchedPred input.positions)).length := by rw [capsOf_touchedPred]
    rw [this]; exact capsOf_length_le _
  have hpfN : input.proof.length ≤ 11274502848 := by rw [← proof_size_val]; exact hpf
  have hstepsN : submission.steps .check = 214781919232 := check_steps_val
  have ⟨h0_pc, h0_x2, h0_x11, h0_x13, h0_x14, h0_x15, h0_x16, h0_x17⟩ := check_init_regs input
  have h0_tw : HasTwiddles (submission.image .check) s0 := check_init_twiddles input hpf
  have hq128 : 128 ≤ nQ := by unfold canopyModeThreshold at hqM0; omega
  have hqPos : 0 < nQ := by omega
  have hexpEq : 32 * t + 213184 + 672 * nQ = mode1HeaderBytes t + 672 * nQ := by
    unfold mode1HeaderBytes; omega
  focus
      by_cases hlen : input.proof.length = mode1HeaderBytes t + 672 * nQ
      · have hlenExp : input.proof.length = 32 * t + 213184 + 672 * nQ := by rw [hlen, hexpEq]
        let pf := proofUpperMode1 t input.proof
        let tr := computeTranscript oracle.compression input.commitment (touchedMask input.positions) pf
        let st04 := 16 + (checkM1MaskLenSteps nQ + (checkM1CapsSteps t + checkM1RdxSteps t))
        rcases execute_check_det_mode1_to_s4 oracle input hpf hq0 hqM0 hlen with
          ⟨s4, capTable, cy04, hcapTable_eq, h04_ex, hs4_pc, hs4_hi, hs4_x2, hs4_x3, hs4_x8,
           hs4_x21, hs4_x24, hs4_x25, hs4_x27, hs4_rnd, hs4_hf, hs4_rt, hs4_tr, hs4_y0, hs4_clm, hs4_w0⟩
        let r1D := combine oracle.compression (combine oracle.compression tr.gamma pf.c00) pf.c02
        let st1D := combine oracle.compression r1D pf.rt1
        let r2D := combine oracle.compression (combine oracle.compression st1D pf.c10) pf.c12
        let st2D := combine oracle.compression r2D pf.rt2
        let r3D := combine oracle.compression (combine oracle.compression st2D pf.c20) pf.c22
        let st3D := combine oracle.compression r3D pf.rt3
        let r4D := combine oracle.compression (combine oracle.compression st3D pf.c30) pf.c32
        let claim1 := scEval (m1Claim0 oracle.compression input) (digestToGF pf.c00) (digestToGF pf.c02) (digestToGF r1D)
        let claim2 := scEval claim1 (digestToGF pf.c10) (digestToGF pf.c12) (digestToGF r2D)
        let claim3 := scEval claim2 (digestToGF pf.c20) (digestToGF pf.c22) (digestToGF r3D)
        let claim4 := scEval claim3 (digestToGF pf.c30) (digestToGF pf.c32) (digestToGF r4D)
        let w4 := CanopyProximity.bfFold4Msg (m1W0 oracle.compression input) (digestToGF r1D) (digestToGF r2D) (digestToGF r3D) (digestToGF r4D)
        -- Proof digest reads at `checkProofAddr + 32 * t + off` (`off < 384`)
        have hs4_pf : ∀ off, off % 8 = 0 → off + 32 ≤ 384 →
            readDigest s4 (checkProofAddr + 32 * t + off) = proofDigest input.proof (32 * t + off) := fun off hA hB => by
          rw [readDigest_congr s4 s0 _ (fun j hj => hs4_hi _ (by
                rw [toNat_ofNat64 _ (by rw [check_proof_val]; omega), check_proof_val, scratch_state_val]; omega)),
              Nat.add_assoc]
          exact check_init_proof_digest input hpf (32 * t + off) (by omega) (by rw [hlenExp]; omega)
        -- Step budget bounds for all Mode 1 phases
        have hrdxLe := checkM1RdxSteps_le t htLe
        have hrndPassLe := checkM1RoundsPassSteps_le
        have hrndFailLe := checkM1RoundsFailSteps_le
        have hsdLe := checkM1SeedsSteps_le
        have hqMaxLe := checkM1QueriesMaxSteps_le
        have hst04_le : st04 ≤ 9 * nQ + 510000 := by
          dsimp only [st04]; unfold checkM1MaskLenSteps checkM1CapsSteps; omega
        have h_r1 : combine oracle.compression (combine oracle.compression tr.gamma pf.c00) pf.c02 = tr.r1 :=
          ct_r1 oracle.compression input.commitment (touchedMask input.positions) pf
        have h_r2 : combine oracle.compression (combine oracle.compression (combine oracle.compression tr.r1 pf.rt1) pf.c10) pf.c12 = tr.r2 :=
          ct_r2 oracle.compression input.commitment (touchedMask input.positions) pf
        have h_r3 : combine oracle.compression (combine oracle.compression (combine oracle.compression tr.r2 pf.rt2) pf.c20) pf.c22 = tr.r3 :=
          ct_r3 oracle.compression input.commitment (touchedMask input.positions) pf
        have h_r4 : combine oracle.compression (combine oracle.compression (combine oracle.compression tr.r3 pf.rt3) pf.c30) pf.c32 = tr.r4 :=
          ct_r4 oracle.compression input.commitment (touchedMask input.positions) pf
        have h_tr : combine oracle.compression tr.r4 pf.zeta' = tr.trFinal :=
          ct_trFinal oracle.compression input.commitment (touchedMask input.positions) pf
        -- Sumcheck rounds (`263 → 489` or `.failure`)
        by_cases hsc : digestToGF pf.zeta' * w4 = claim4
        · rcases (execute_check_m1_rounds (detImpl oracle) oracle.compression (fun _ => rfl)
            (checkProofAddr + 32 * t) 0
            (by rw [check_proof_val]; omega) (by rw [check_proof_val, scratch_state_val]; omega)
            (by rw [check_proof_val, mem_bytes_val]; omega)
            tr.gamma (m1Claim0 oracle.compression input) (m1W0 oracle.compression input) pf.c00 pf.c02 pf.rt1 pf.c10 pf.c12 pf.rt2 pf.c20 pf.c22 pf.rt3 pf.c30 pf.c32 pf.zeta'
            s4 hs4_pc hs4_x3 hs4_x21 hs4_x25 hs4_rnd hs4_hf hs4_tr hs4_clm hs4_w0
            (by have h := hs4_pf 0 (by omega) (by omega); rw [Nat.add_zero, Nat.add_zero] at h; exact h)
            (hs4_pf 32 (by omega) (by omega))
            (hs4_pf 64 (by omega) (by omega))
            (hs4_pf 96 (by omega) (by omega))
            (hs4_pf 128 (by omega) (by omega))
            (hs4_pf 160 (by omega) (by omega))
            (hs4_pf 192 (by omega) (by omega))
            (hs4_pf 224 (by omega) (by omega))
            (hs4_pf 256 (by omega) (by omega))
            (hs4_pf 288 (by omega) (by omega))
            (hs4_pf 320 (by omega) (by omega))
            (hs4_pf 352 (by omega) (by omega))).1 hsc with
            ⟨s5, hs5_pc, hs5_x20, hs5_x25, hs5_r1, hs5_r2, hs5_r3, hs5_r4, hs5_rt1, hs5_rt2, hs5_rt3,
              hs5_zeta, hs5_tr, hs5_reg, hs5_mem, hs5_ex⟩
          have hs5_hi : ∀ w : Word, scratchState + 0x1000 ≤ w.toNat → s5.getMem w = s0.getMem w :=
            fun w hw => by
              rw [hs5_mem w
                (Or.inr (by rw [scratch_comp_val, scratch_state_val] at *; omega))
                (Or.inr (by rw [scratch_w0_val, scratch_state_val] at *; omega))
                (Or.inr (hi_ge_off scratchState 1152 0x1000 w.toNat (by decide) hw))]
              exact hs4_hi w hw
          have hs5_x2 : s5.getReg .x2 = s0.getReg .x2 := by
            rw [hs5_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_x2]
          have hs5_x3 : s5.getReg .x3 = BitVec.ofNat 64 scratchState := by
            rw [hs5_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_x3]
          have hs5_x8 : s5.getReg .x8 = BitVec.ofNat 64 checkValuesAddr := by
            rw [hs5_reg .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_x8]
          have hs5_x21 : s5.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
            rw [hs5_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_x21]
          have hs5_x24 : s5.getReg .x24 = BitVec.ofNat 64 checkIndicesAddr := by
            rw [hs5_reg .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_x24]
          have hs5_x27 : s5.getReg .x27 = BitVec.ofNat 64 nQ := by
            rw [hs5_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_x27]
          have hs5_rt : readDigest s5 (scratchState + offRT) = input.commitment := by
            rw [readDigest_congr s5 s4 _ (fun j hj => by
              have htn := toNat_ofNat64 (scratchState + offRT + 8 * j) (by unfold scratchState offRT; omega)
              exact hs5_mem _
                (Or.inr (by rw [htn, scratch_comp_val, scratch_state_val]; unfold offRT; omega))
                (Or.inr (by rw [htn, scratch_w0_val, scratch_state_val]; unfold offRT; omega))
                (Or.inl (by rw [htn]; unfold offRT; omega))), hs4_rt]
          have hs5_y0 : ∀ c : Fin 16, readDigest s5 (scratchY0 + 32 * c.val) = capTable c := fun c => by
            rw [readDigest_congr s5 s4 _ (fun j hj => by
              have htn := toNat_ofNat64 (scratchY0 + 32 * c.val + 8 * j) (by rw [scratch_y0_val]; omega)
              exact hs5_mem _
                (Or.inr (by rw [htn, scratch_y0_val, scratch_comp_val]; omega))
                (Or.inl (by rw [htn, scratch_y0_val, scratch_w0_val]; omega))
                (Or.inl (by rw [htn, scratch_y0_val, scratch_state_val]; omega))), hs4_y0 c]
          have hs5_r1' : readDigest s5 (scratchState + offR1) = tr.r1 := hs5_r1.trans h_r1
          have hs5_r2' : readDigest s5 (scratchState + offR2) = tr.r2 := by
            rw [hs5_r2, h_r1]; exact h_r2
          have hs5_r3' : readDigest s5 (scratchState + offR3) = tr.r3 := by
            rw [hs5_r3, h_r1, h_r2]; exact h_r3
          have hs5_r4' : readDigest s5 (scratchState + offR4) = tr.r4 := by
            rw [hs5_r4, h_r1, h_r2, h_r3]; exact h_r4
          have hs5_tr' : readDigest s5 (scratchState + offTR) = tr.trFinal := by
            rw [hs5_tr, h_r1, h_r2, h_r3, h_r4]; exact h_tr
          -- Seed derivation (`489 → 527`)
          rcases execute_check_m1_seeds (detImpl oracle) oracle.compression (fun _ => rfl)
            tr.trFinal s5 hs5_pc hs5_x3 hs5_x21 hs5_x20 hs5_tr' with
            ⟨s6, hs6_pc, hs6_mM, hs6_seeds, hs6_reg, hs6_mem, hs6_ex⟩
          have hs6_hi : ∀ w : Word, scratchState + 0x1000 ≤ w.toNat → s6.getMem w = s0.getMem w :=
            fun w hw => by
              have hneM : w ≠ BitVec.ofNat 64 (scratchState + offSavedSeedM) := fun h => by
                rw [h, toNat_ofNat64 _ (by unfold scratchState offSavedSeedM; omega)] at hw
                unfold offSavedSeedM at hw; omega
              rw [hs6_mem w
                (Or.inr (by rw [scratch_comp_val, scratch_state_val] at *; omega))
                (Or.inr (by rw [Nat.add_assoc]; exact hi_ge_off scratchState (offSeeds + 32 * 7) 0x1000 w.toNat (by decide) hw))
                hneM]
              exact hs5_hi w hw
          have hs6_lo : ∀ off, off + 32 ≤ offSeeds →
              readDigest s6 (scratchState + off) = readDigest s5 (scratchState + off) := fun off hoff =>
            readDigest_congr s6 s5 _ (fun j hj => by
              have htn := toNat_ofNat64 (scratchState + off + 8 * j) (by unfold scratchState offSeeds at *; omega)
              exact hs6_mem _
                (Or.inr (by rw [htn, scratch_comp_val, scratch_state_val]; omega))
                (Or.inl (by rw [htn]; omega))
                (fun h => by have := congrArg BitVec.toNat h; rw [htn, toNat_ofNat64 _ (by unfold scratchState offSavedSeedM; omega)] at this; unfold offSeeds offSavedSeedM at *; omega))
          have hs6_y0 : ∀ c : Fin 16, readDigest s6 (scratchY0 + 32 * c.val) = capTable c := fun c => by
            rw [readDigest_congr s6 s5 _ (fun j hj => by
              have htn := toNat_ofNat64 (scratchY0 + 32 * c.val + 8 * j) (by rw [scratch_y0_val]; omega)
              exact hs6_mem _
                (Or.inr (by rw [htn, scratch_y0_val, scratch_comp_val]; omega))
                (Or.inl (by rw [htn, scratch_y0_val, scratch_state_val]; unfold offSeeds; omega))
                (fun h => by have := congrArg BitVec.toNat h; rw [htn, toNat_ofNat64 _ (by unfold scratchState offSavedSeedM; omega), scratch_y0_val, scratch_state_val] at this; unfold offSavedSeedM at this; omega)), hs5_y0 c]
          have hs6_x2 : s6.getReg .x2 = s0.getReg .x2 := by
            rw [hs6_reg .x2 (by unfold CheckM1SeedsPresReg; decide), hs5_x2]
          have hs6_x3 : s6.getReg .x3 = BitVec.ofNat 64 scratchState := by
            rw [hs6_reg .x3 (by unfold CheckM1SeedsPresReg; decide), hs5_x3]
          have hs6_x8 : s6.getReg .x8 = BitVec.ofNat 64 checkValuesAddr := by
            rw [hs6_reg .x8 (by unfold CheckM1SeedsPresReg; decide), hs5_x8]
          have hs6_x21 : s6.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
            rw [hs6_reg .x21 (by unfold CheckM1SeedsPresReg; decide), hs5_x21]
          have hs6_x24 : s6.getReg .x24 = BitVec.ofNat 64 checkIndicesAddr := by
            rw [hs6_reg .x24 (by unfold CheckM1SeedsPresReg; decide), hs5_x24]
          have hs6_x25 : s6.getReg .x25 = BitVec.ofNat 64 (checkProofAddr + 32 * t + 384) := by
            rw [hs6_reg .x25 (by unfold CheckM1SeedsPresReg; decide), hs5_x25]
          have hs6_x27 : s6.getReg .x27 = BitVec.ofNat 64 nQ := by
            rw [hs6_reg .x27 (by unfold CheckM1SeedsPresReg; decide), hs5_x27]
          have hs6_tw : HasTwiddles (submission.image .check) s6 :=
            hasTwiddles_of_mem_eq s0 s6 h0_tw hs6_x2 (fun w hw => hs6_hi w (by
              have hdb := dataBase_submission .check
              rw [hdb, mem_bytes_val] at hw; rw [scratch_state_val]; omega))
          -- Identify `readBaseFoldQueryProof s6` with `pf.queries`
          have hs6_qp : ∀ idx : Fin vcrNumQueries,
              readBaseFoldQueryProof s6 (checkProofAddr + 32 * t + 384 + bfQueryBytes * idx.val) =
              pf.queries idx := fun idx =>
            readBaseFoldQueryProof_eq_proofQueryProof s6 input.proof
              (checkProofAddr + 32 * t + 384 + bfQueryBytes * idx.val)
              (32 * t + 384 + bfQueryBytes * idx.val) (fun off hA hB => by
                have hltQ : idx.val < 350 := idx.isLt
                have hqB : bfQueryBytes = 608 := rfl
                rw [readDigest_congr s6 s0 _ (fun j hj => hs6_hi _ (by
                      rw [toNat_ofNat64 _ (by rw [check_proof_val, hqB]; omega), check_proof_val, scratch_state_val]; omega)),
                    show checkProofAddr + 32 * t + 384 + bfQueryBytes * idx.val + off =
                         checkProofAddr + (32 * t + 384 + bfQueryBytes * idx.val + off) by omega]
                exact check_init_proof_digest input hpf (32 * t + 384 + bfQueryBytes * idx.val + off)
                  (by rw [hqB]; omega) (by rw [hlenExp, hqB]; omega))
          -- BaseFold 350 queries (`527 → 871` or `.failure`)
          by_cases hqs : ∀ idx : Fin vcrNumQueries,
              verifyQuery oracle.compression input.commitment pf.rt1 pf.rt2 pf.rt3 pf.zeta'
                tr.r1 tr.r2 tr.r3 tr.r4 (extractQueryIndex tr.seeds idx) (pf.queries idx)
          · have hqs6 : ∀ idx : Fin vcrNumQueries,
                verifyQuery oracle.compression input.commitment pf.rt1 pf.rt2 pf.rt3 pf.zeta'
                  tr.r1 tr.r2 tr.r3 tr.r4 (extractQueryIndex tr.seeds idx)
                  (readBaseFoldQueryProof s6 (checkProofAddr + 32 * t + 384 + bfQueryBytes * idx.val)) :=
              fun idx => by rw [hs6_qp idx]; exact hqs idx
            rcases (execute_check_m1_queries (detImpl oracle) oracle.compression (fun _ => rfl)
              (checkProofAddr + 32 * t + 384) 0
              (by rw [check_proof_val]; omega) (by rw [check_proof_val, scratch_state_val]; omega)
              (by rw [check_proof_val, mem_bytes_val]; unfold bfQueryBytes vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega)
              input.commitment pf.rt1 pf.rt2 pf.rt3 pf.zeta' tr.r1 tr.r2 tr.r3 tr.r4 tr.seeds
              s6 hs6_pc hs6_x3 hs6_x21 hs6_x25 hs6_mM
              (fun i hi => (hs6_seeds i hi).trans (ct_seeds _ _ _ _ ⟨i, hi⟩))
              (by rw [hs6_lo offRT (by unfold offRT offSeeds; omega), hs5_rt])
              (by rw [hs6_lo offRT1 (by unfold offRT1 offSeeds; omega), hs5_rt1])
              (by rw [hs6_lo offRT2 (by unfold offRT2 offSeeds; omega), hs5_rt2])
              (by rw [hs6_lo offRT3 (by unfold offRT3 offSeeds; omega), hs5_rt3])
              (by rw [hs6_lo offZeta (by unfold offZeta offSeeds; omega), hs5_zeta])
              (by rw [hs6_lo offR1 (by unfold offR1 offSeeds; omega), hs5_r1'])
              (by rw [hs6_lo offR2 (by unfold offR2 offSeeds; omega), hs5_r2'])
              (by rw [hs6_lo offR3 (by unfold offR3 offSeeds; omega), hs5_r3'])
              (by rw [hs6_lo offR4 (by unfold offR4 offSeeds; omega), hs5_r4'])
              hs6_tw).1 hqs6 with
              ⟨s7, stQ, cyQ, hstQ, _, hs7_pc, hs7_x25, hs7_reg, hs7_mem, hs7_ex⟩
            have hs7_hi : ∀ w : Word, scratchState + 0x1000 ≤ w.toNat → s7.getMem w = s0.getMem w :=
              fun w hw => by
                rw [hs7_mem w
                  (Or.inr (by rw [scratch_comp_val, scratch_state_val] at *; omega))
                  (Or.inr (hi_ge_off scratchState 1152 0x1000 w.toNat (by decide) hw))]
                exact hs6_hi w hw
            have hs7_y0 : ∀ c : Fin 16, readDigest s7 (scratchY0 + 32 * c.val) = capTable c := fun c => by
              rw [readDigest_congr s7 s6 _ (fun j hj => by
                have htn := toNat_ofNat64 (scratchY0 + 32 * c.val + 8 * j) (by rw [scratch_y0_val]; omega)
                exact hs7_mem _
                  (Or.inr (by rw [htn, scratch_y0_val, scratch_comp_val]; omega))
                  (Or.inl (by rw [htn, scratch_y0_val, scratch_state_val]; omega))), hs6_y0 c]
            have hs7_x8 : s7.getReg .x8 = BitVec.ofNat 64 checkValuesAddr := by
              rw [hs7_reg .x8 (by unfold CheckM1QueriesPresReg; decide), hs6_x8]
            have hs7_x21 : s7.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
              rw [hs7_reg .x21 (by unfold CheckM1QueriesPresReg; decide), hs6_x21]
            have hs7_x24 : s7.getReg .x24 = BitVec.ofNat 64 checkIndicesAddr := by
              rw [hs7_reg .x24 (by unfold CheckM1QueriesPresReg; decide), hs6_x24]
            have hs7_x27 : s7.getReg .x27 = BitVec.ofNat 64 nQ := by
              rw [hs7_reg .x27 (by unfold CheckM1QueriesPresReg; decide), hs6_x27]
            have hs7_x25' : s7.getReg .x25 = BitVec.ofNat 64 (checkProofAddr + mode1HeaderBytes t) := by
              rw [hs7_x25]; apply congrArg (BitVec.ofNat 64)
              have hqTot : 384 + bfQueryBytes * vcrNumQueries = 213184 := by decide
              unfold mode1HeaderBytes; omega
            have hs7_posAll : ∀ k < nQ, (readWord64 s7 (checkIndicesAddr + 8 * k)).toNat < 2 ^ 24 := by
              intro k hk
              unfold readWord64
              rw [hs7_hi _ (by rw [toNat_ofNat64 _ (by rw [check_idx_val]; omega), check_idx_val, scratch_state_val]; omega),
                  check_init_index input k hk, toNat_ofNat64]
              · exact ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).isLt
              · exact Nat.lt_trans ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).isLt
                  (by rw [len_val]; omega)
            have hbotIff1 := bottomRecordOk_iff_checkBottomOk oracle.compression input hpf s7
              capTable (mode1HeaderBytes t)
              (by unfold mode1HeaderBytes; omega)
              (by omega) hs7_hi
            have hbotIff2 : checkBottomOk oracle.compression input capTable (mode1HeaderBytes t) ↔
                checkBottomOk oracle.compression input (mode1CapMap input.positions input.proof) (mode1HeaderBytes t) := by
              constructor <;> intro hall k hk
              · have hk' := hall k hk
                dsimp only at hk' ⊢
                rwa [hcapTable_eq _ (touchedPred_of_sorted_pos input.positions k hk)] at hk'
              · have hk' := hall k hk
                dsimp only at hk' ⊢
                rwa [hcapTable_eq _ (touchedPred_of_sorted_pos input.positions k hk)]
            have hbotIff := hbotIff1.trans hbotIff2
            have hhdr8 : (checkProofAddr + mode1HeaderBytes t) % 8 = 0 := by
              rw [check_proof_val]; unfold mode1HeaderBytes; omega
            have hhdrHi : checkProofAddr + mode1HeaderBytes t + 672 * nQ ≤ MEMORY_BYTES := by
              rw [check_proof_val, mem_bytes_val]
              unfold mode1HeaderBytes; omega
            have hhdrLo : scratchCompress + 64 ≤ checkProofAddr + mode1HeaderBytes t := by
              rw [check_proof_val, scratch_comp_val]; omega
            have hupOk : verifyUpperMode1 oracle.compression input.commitment input.positions pf := by
              unfold verifyUpperMode1
              have hsc' : digestToGF pf.zeta' *
                  CanopyProximity.bfFold4Msg (m1W0 oracle.compression input) (digestToGF tr.r1) (digestToGF tr.r2) (digestToGF tr.r3) (digestToGF tr.r4) =
                  scEval (scEval (scEval (scEval (m1Claim0 oracle.compression input) (digestToGF pf.c00) (digestToGF pf.c02) (digestToGF tr.r1))
                    (digestToGF pf.c10) (digestToGF pf.c12) (digestToGF tr.r2))
                    (digestToGF pf.c20) (digestToGF pf.c22) (digestToGF tr.r3))
                    (digestToGF pf.c30) (digestToGF pf.c32) (digestToGF tr.r4) := by
                have h := hsc
                dsimp only [w4, claim4, claim3, claim2, claim1, r4D, st3D, r3D, st2D, r2D, st1D, r1D] at h
                rwa [h_r1, h_r2, h_r3, h_r4] at h
              exact ⟨by simp only [pf, proofUpperMode1, List.length_map, List.length_range]; rfl, hsc', hqs⟩
            by_cases hbot : checkBottomOk oracle.compression input (mode1CapMap input.positions input.proof) (mode1HeaderBytes t)
            · let fuel := submission.steps .check - (st04 + checkM1RoundsPassSteps + checkM1SeedsSteps + stQ + (760 * nQ + 3))
              have hst : submission.steps .check =
                  st04 + (checkM1RoundsPassSteps + (checkM1SeedsSteps + (stQ + (760 * nQ + 3 + fuel)))) := by omega
              rcases (execute_check_bottom_loop (detImpl oracle) oracle.compression (fun _ => rfl)
                capTable nQ checkIndicesAddr checkValuesAddr (checkProofAddr + mode1HeaderBytes t) fuel s7
                hqPos (by omega)
                (by rw [check_idx_val]) (by rw [check_idx_val, mem_bytes_val]; omega)
                (by rw [check_idx_val, scratch_comp_val]; omega)
                (by rw [check_val_val]) (by rw [check_val_val, mem_bytes_val]; omega)
                (by rw [check_val_val, scratch_comp_val]; omega)
                hhdr8 hhdrHi hhdrLo hs7_posAll hs7_y0 hs7_pc hs7_x24 hs7_x8 hs7_x25' hs7_x27 hs7_x21).1
                (hbotIff.mpr hbot) with ⟨s8, cy8, _, hs8_ex⟩
              have hres : res = ⟨.success, s8,
                  cy04 + (checkM1RoundsPassCycles + (checkM1SeedsCycles + (cyQ + cy8))),
                  (1 + t) + (12 + (7 + (6300 + 28 * nQ)))⟩ := by
                have h68 := sim_comp_chain oracle stQ (760 * nQ + 3 + fuel) s6 s7 s8 .success cyQ 6300 cy8 (28 * nQ) hs7_ex hs8_ex
                have h58 := sim_comp_chain oracle checkM1SeedsSteps _ s5 s6 s8 .success checkM1SeedsCycles 7 _ _ hs6_ex h68
                have h48 := sim_comp_chain oracle checkM1RoundsPassSteps _ s4 s5 s8 .success checkM1RoundsPassCycles 12 _ _ hs5_ex h58
                have h08 := sim_comp_chain oracle st04 _ s0 s4 s8 .success cy04 (1 + t) _ _ h04_ex h48
                change (simulateQ (detImpl oracle) (execute (submission.image .check) (submission.steps .check) s0 false) : Execution) = _
                rw [hst]; exact h08
              rw [hres]
              refine ⟨by simp, ?_, by simp only [checkMaxCalls, hq0, hqM0, ↓reduceIte]; omega⟩
              simp only [checkSpec, nQ, hq0, hqM0, ↓reduceIte]
              exact ⟨fun _ => ⟨hlen, hupOk, hbot⟩, fun _ => trivial⟩
            · -- Bottom check fails in Mode 1
              have hnot : ∃ k < nQ, ¬ bottomRecordOk oracle.compression s7 capTable
                  checkIndicesAddr checkValuesAddr (checkProofAddr + mode1HeaderBytes t) k := by
                by_contra hall; push_neg at hall; exact hbot (hbotIff.mp hall)
              let fuel := submission.steps .check - (st04 + checkM1RoundsPassSteps + checkM1SeedsSteps + stQ + (760 * nQ + 15))
              have hst : submission.steps .check =
                  st04 + (checkM1RoundsPassSteps + (checkM1SeedsSteps + (stQ + (760 * nQ + 15 + fuel)))) := by omega
              rcases (execute_check_bottom_loop (detImpl oracle) oracle.compression (fun _ => rfl)
                capTable nQ checkIndicesAddr checkValuesAddr (checkProofAddr + mode1HeaderBytes t) fuel s7
                hqPos (by omega)
                (by rw [check_idx_val]) (by rw [check_idx_val, mem_bytes_val]; omega)
                (by rw [check_idx_val, scratch_comp_val]; omega)
                (by rw [check_val_val]) (by rw [check_val_val, mem_bytes_val]; omega)
                (by rw [check_val_val, scratch_comp_val]; omega)
                hhdr8 hhdrHi hhdrLo hs7_posAll hs7_y0 hs7_pc hs7_x24 hs7_x8 hs7_x25' hs7_x27 hs7_x21).2
                hnot with ⟨s8, cy8, oc8, _, hoc8, hs8_ex⟩
              have hres : res = ⟨.failure, s8,
                  cy04 + (checkM1RoundsPassCycles + (checkM1SeedsCycles + (cyQ + cy8))),
                  (1 + t) + (12 + (7 + (6300 + oc8)))⟩ := by
                have h68 := sim_comp_chain oracle stQ (760 * nQ + 15 + fuel) s6 s7 s8 .failure cyQ 6300 cy8 oc8 hs7_ex hs8_ex
                have h58 := sim_comp_chain oracle checkM1SeedsSteps _ s5 s6 s8 .failure checkM1SeedsCycles 7 _ _ hs6_ex h68
                have h48 := sim_comp_chain oracle checkM1RoundsPassSteps _ s4 s5 s8 .failure checkM1RoundsPassCycles 12 _ _ hs5_ex h58
                have h08 := sim_comp_chain oracle st04 _ s0 s4 s8 .failure cy04 (1 + t) _ _ h04_ex h48
                change (simulateQ (detImpl oracle) (execute (submission.image .check) (submission.steps .check) s0 false) : Execution) = _
                rw [hst]; exact h08
              rw [hres]
              refine ⟨by simp, ?_, by simp only [checkMaxCalls, hq0, hqM0, ↓reduceIte]; omega⟩
              simp only [checkSpec, nQ, t, hq0, hqM0, ↓reduceIte]
              exact ⟨fun h => False.elim (by cases h), fun h => False.elim (hbot h.2.2)⟩
          · -- BaseFold queries fail in Mode 1
            have hqs6 : ¬ ∀ idx : Fin vcrNumQueries,
                verifyQuery oracle.compression input.commitment pf.rt1 pf.rt2 pf.rt3 pf.zeta'
                  tr.r1 tr.r2 tr.r3 tr.r4 (extractQueryIndex tr.seeds idx)
                  (readBaseFoldQueryProof s6 (checkProofAddr + 32 * t + 384 + bfQueryBytes * idx.val)) :=
              fun h => hqs (fun idx => by rw [← hs6_qp idx]; exact h idx)
            let fuel := submission.steps .check - (st04 + checkM1RoundsPassSteps + checkM1SeedsSteps + checkM1QueriesMaxSteps)
            have hst : submission.steps .check =
                st04 + (checkM1RoundsPassSteps + (checkM1SeedsSteps + (checkM1QueriesMaxSteps + fuel))) := by omega
            rcases (execute_check_m1_queries (detImpl oracle) oracle.compression (fun _ => rfl)
              (checkProofAddr + 32 * t + 384) fuel
              (by rw [check_proof_val]; omega) (by rw [check_proof_val, scratch_state_val]; omega)
              (by rw [check_proof_val, mem_bytes_val]; unfold bfQueryBytes vcrNumQueries vcrNumSeeds vcrSlicesPerSeed; omega)
              input.commitment pf.rt1 pf.rt2 pf.rt3 pf.zeta' tr.r1 tr.r2 tr.r3 tr.r4 tr.seeds
              s6 hs6_pc hs6_x3 hs6_x21 hs6_x25 hs6_mM
              (fun i hi => (hs6_seeds i hi).trans (ct_seeds _ _ _ _ ⟨i, hi⟩))
              (by rw [hs6_lo offRT (by unfold offRT offSeeds; omega), hs5_rt])
              (by rw [hs6_lo offRT1 (by unfold offRT1 offSeeds; omega), hs5_rt1])
              (by rw [hs6_lo offRT2 (by unfold offRT2 offSeeds; omega), hs5_rt2])
              (by rw [hs6_lo offRT3 (by unfold offRT3 offSeeds; omega), hs5_rt3])
              (by rw [hs6_lo offZeta (by unfold offZeta offSeeds; omega), hs5_zeta])
              (by rw [hs6_lo offR1 (by unfold offR1 offSeeds; omega), hs5_r1'])
              (by rw [hs6_lo offR2 (by unfold offR2 offSeeds; omega), hs5_r2'])
              (by rw [hs6_lo offR3 (by unfold offR3 offSeeds; omega), hs5_r3'])
              (by rw [hs6_lo offR4 (by unfold offR4 offSeeds; omega), hs5_r4'])
              hs6_tw).2 hqs6 with ⟨s7, cyQ, ocQ, _, hocQ, hs7_ex⟩
            have hres : res = ⟨.failure, s7,
                cy04 + (checkM1RoundsPassCycles + (checkM1SeedsCycles + cyQ)),
                (1 + t) + (12 + (7 + ocQ))⟩ := by
              have h57 := sim_comp_chain oracle checkM1SeedsSteps (checkM1QueriesMaxSteps + fuel) s5 s6 s7 .failure checkM1SeedsCycles 7 cyQ ocQ hs6_ex hs7_ex
              have h47 := sim_comp_chain oracle checkM1RoundsPassSteps _ s4 s5 s7 .failure checkM1RoundsPassCycles 12 _ _ hs5_ex h57
              have h07 := sim_comp_chain oracle st04 _ s0 s4 s7 .failure cy04 (1 + t) _ _ h04_ex h47
              change (simulateQ (detImpl oracle) (execute (submission.image .check) (submission.steps .check) s0 false) : Execution) = _
              rw [hst]; exact h07
            rw [hres]
            refine ⟨by simp, ?_, by simp only [checkMaxCalls, hq0, hqM0, ↓reduceIte]; omega⟩
            have hnotUp : ¬ verifyUpperMode1 oracle.compression input.commitment input.positions pf := fun h =>
              hqs h.2.2
            simp only [checkSpec, nQ, t, hq0, hqM0, ↓reduceIte]
            exact ⟨fun h => False.elim (by cases h), fun h => False.elim (hnotUp h.2.1)⟩
        · -- Sumcheck final check `zeta' * w4 = claim4` fails in Mode 1
          let fuel := submission.steps .check - (st04 + (checkM1AllRoundsSteps + (19 + VcrSubGfMul.gfMulStepCount)))
          have hst : submission.steps .check =
              st04 + (checkM1AllRoundsSteps + (19 + VcrSubGfMul.gfMulStepCount + fuel)) := by omega
          rcases (execute_check_m1_rounds (detImpl oracle) oracle.compression (fun _ => rfl)
            (checkProofAddr + 32 * t) fuel
            (by rw [check_proof_val]; omega) (by rw [check_proof_val, scratch_state_val]; omega)
            (by rw [check_proof_val, mem_bytes_val]; omega)
            tr.gamma (m1Claim0 oracle.compression input) (m1W0 oracle.compression input) pf.c00 pf.c02 pf.rt1 pf.c10 pf.c12 pf.rt2 pf.c20 pf.c22 pf.rt3 pf.c30 pf.c32 pf.zeta'
            s4 hs4_pc hs4_x3 hs4_x21 hs4_x25 hs4_rnd hs4_hf hs4_tr hs4_clm hs4_w0
            (by have h := hs4_pf 0 (by omega) (by omega); rw [Nat.add_zero, Nat.add_zero] at h; exact h)
            (hs4_pf 32 (by omega) (by omega))
            (hs4_pf 64 (by omega) (by omega))
            (hs4_pf 96 (by omega) (by omega))
            (hs4_pf 128 (by omega) (by omega))
            (hs4_pf 160 (by omega) (by omega))
            (hs4_pf 192 (by omega) (by omega))
            (hs4_pf 224 (by omega) (by omega))
            (hs4_pf 256 (by omega) (by omega))
            (hs4_pf 288 (by omega) (by omega))
            (hs4_pf 320 (by omega) (by omega))
            (hs4_pf 352 (by omega) (by omega))).2 hsc with
            ⟨s5, cy5, _, hs5_ex⟩
          have hres : res = ⟨.failure, s5, cy04 + cy5, (1 + t) + 12⟩ := by
            have h05 := sim_comp_chain oracle st04 (checkM1AllRoundsSteps + (19 + VcrSubGfMul.gfMulStepCount + fuel)) s0 s4 s5 .failure cy04 (1 + t) cy5 12 h04_ex hs5_ex
            change (simulateQ (detImpl oracle) (execute (submission.image .check) (submission.steps .check) s0 false) : Execution) = _
            rw [hst]; exact h05
          rw [hres]
          refine ⟨by simp, ?_, by simp only [checkMaxCalls, hq0, hqM0, ↓reduceIte]; omega⟩
          have hnotUp : ¬ verifyUpperMode1 oracle.compression input.commitment input.positions pf := fun h => by
            apply hsc
            have h2 := h.2.1
            dsimp only [w4, claim4, claim3, claim2, claim1, r4D, st3D, r3D, st2D, r2D, st1D, r1D]
            rwa [h_r1, h_r2, h_r3, h_r4]
          simp only [checkSpec, nQ, hq0, hqM0, ↓reduceIte]
          exact ⟨fun h => False.elim (by cases h), fun h => False.elim (hnotUp h.2.1)⟩
      · -- Mode 1 wrong proof length
        rcases execute_check_entry s0 checkCommitAddr checkIndicesAddr checkValuesAddr checkProofAddr
          nQ input.proof.length h0_pc h0_x11 h0_x13 h0_x14 h0_x15 h0_x16 h0_x17
          (by omega) with ⟨_, _, hEntryM1⟩
        rcases hEntryM1 hq128 with
          ⟨s1, hs1_pc, hs1_mem, _, hs1_x26, hs1_x24, _, _, hs1_x27, hs1_x17, hs1_x3, hs1_x21, hs1_ex⟩
        have hs1_rt : readDigest s1 checkCommitAddr = input.commitment := by
          rw [readDigest_congr s1 s0 _ (fun _ _ => by simp [MachineState.getMem, hs1_mem])]
          exact check_init_commitment input
        have hs1_idx : ∀ k (hk : k < nQ),
            s1.getMem (BitVec.ofNat 64 (checkIndicesAddr + 8 * k)) =
              BitVec.ofNat 64 ((input.positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val := by
          intro k hk; simp only [MachineState.getMem, hs1_mem]; exact check_init_index input k hk
        have hlenNe : input.proof.length ≠ 32 * t + 213184 + 672 * nQ := by rw [hexpEq]; exact hlen
        let fuel := submission.steps .check - (16 + (9 * nQ + 118))
        have hst : submission.steps .check = 16 + (9 * nQ + 118 + fuel) := by omega
        rcases (execute_check_m1_mask_len (detImpl oracle) oracle.compression (fun _ => rfl)
          input.positions hqPos input.commitment input.proof.length fuel (by omega) s1
          hs1_pc hs1_x3 hs1_x21 hs1_x24 hs1_x26 hs1_x27 hs1_x17 hs1_rt hs1_idx).1 hlenNe with
          ⟨s2, hs2_ex⟩
        have hres : res = ⟨.failure, s2, 16 + (9 * nQ + 121), 0⟩ := by
          have h02 := sim_comp_chain_pure oracle 16 (9 * nQ + 118 + fuel) s0 s1 s2 .failure 16 (9 * nQ + 121) 0 hs1_ex hs2_ex
          change (simulateQ (detImpl oracle) (execute (submission.image .check) (submission.steps .check) s0 false) : Execution) = _
          rw [hst]; exact h02
        rw [hres]
        refine ⟨by simp, ?_, by simp only [checkMaxCalls, hq0, hqM0, ↓reduceIte]; omega⟩
        simp only [checkSpec, nQ, hq0, hqM0, ↓reduceIte]
        exact ⟨fun h => False.elim (by cases h), fun h => False.elim (hlen h.1)⟩

theorem execute_check_det (oracle : Oracle) (input : CheckInput)
    (hpf : input.proof.length ≤ submission.sizes.proof) :
    let res := (simulateQ (detImpl oracle)
      (execute (submission.image .check) (submission.steps .check)
        (submission.initialState .check input) false) : Execution)
    res.exit ≠ .unfinished ∧
    (res.exit = .success ↔ checkSpec oracle.compression input) ∧
    res.oracleCalls ≤ checkMaxCalls input.positions.card (touchedCaps input.positions).length := by
  by_cases hq0 : input.positions.card = 0
  · intro res
    set s0 := submission.initialState .check input
    set nQ := input.positions.card
    have hcard : nQ ≤ LENGTH := by simpa [nQ, Index] using Finset.card_le_univ input.positions
    have hpfN : input.proof.length ≤ 11274502848 := by rw [← proof_size_val]; exact hpf
    have hstepsN : submission.steps .check = 214781919232 := check_steps_val
    have ⟨h0_pc, _, h0_x11, h0_x13, h0_x14, h0_x15, h0_x16, h0_x17⟩ := check_init_regs input
    rcases execute_check_entry s0 checkCommitAddr checkIndicesAddr checkValuesAddr checkProofAddr
      nQ input.proof.length h0_pc h0_x11 h0_x13 h0_x14 h0_x15 h0_x16 h0_x17
      (by omega) with ⟨hEntry0, _, _⟩
    rcases hEntry0 hq0 with ⟨s1, hs1_pc, _, hs1_x17, hs1_ex⟩
    by_cases hpb0 : input.proof.length = 0
    · let fuel := submission.steps .check - 18
      have hst : submission.steps .check = 14 + (4 + fuel) := by omega
      rcases (execute_check_empty s1 fuel input.proof.length hs1_pc hs1_x17 (by omega)).1 hpb0 with
        ⟨s2, _, hs2_ex⟩
      have hres : res = ⟨.success, s2, 18, 0⟩ := by
        change (simulateQ (detImpl oracle) (execute (submission.image .check) (submission.steps .check) s0 false) : Execution) = _
        rw [hst, sim_comp_pure_det oracle 14 (4 + fuel) s0 s1 14 hs1_ex, hs2_ex]
        rfl
      rw [hres]
      refine ⟨by simp, ?_, by simp [checkMaxCalls, hq0]⟩
      simp [checkSpec, nQ, hq0, hpb0]
    · let fuel := submission.steps .check - 19
      have hst : submission.steps .check = 14 + (5 + fuel) := by omega
      rcases (execute_check_empty s1 fuel input.proof.length hs1_pc hs1_x17 (by omega)).2 hpb0 with
        ⟨s2, _, hs2_ex⟩
      have hres : res = ⟨.failure, s2, 19, 0⟩ := by
        change (simulateQ (detImpl oracle) (execute (submission.image .check) (submission.steps .check) s0 false) : Execution) = _
        rw [hst, sim_comp_pure_det oracle 14 (5 + fuel) s0 s1 14 hs1_ex, hs2_ex]
        rfl
      rw [hres]
      refine ⟨by simp, ?_, by simp [checkMaxCalls, hq0]⟩
      simp [checkSpec, nQ, hq0, hpb0]
  · by_cases hqM0 : input.positions.card < canopyModeThreshold
    · exact execute_check_det_mode0 oracle input hpf hq0 hqM0
    · exact execute_check_det_mode1 oracle input hpf hq0 hqM0

/-! ## 6. Top-Level Corollaries: `check_termination` and `scheme_check_eval` -/

/-- `submission.run .check` terminates on every oracle and every (adversarial) `CheckInput`. -/
theorem check_termination (oracle : Oracle) (input : CheckInput) :
    Pr{let result ← oracle.run (submission.run .check input)}[result.1.exit ≠ Riscv.Exit.unfinished] = 1 := by
  unfold Submission.run
  by_cases hpf : input.proof.length ≤ submission.sizes.proof
  · simp only [hpf, decide_true, ↓reduceIte, bne_self_eq_false]
    rw [execute_false_run_eq_det oracle (submission.image .check) (submission.steps .check)
          (submission.initialState .check input)]
    simp only [prEvent_pure]
    have ⟨hne, _, _⟩ := execute_check_det oracle input hpf
    simp [hne]
  · simp only [hpf, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [oracle_run_pure]
    simp

/-- Exact evaluation characterization and query-budget bound for `submission.scheme.check`. -/
theorem scheme_check_eval (oracle : Oracle) (input : CheckInput) :
    let ev := oracle.eval (submission.scheme.check input.commitment input.positions input.values input.proof)
    (ev.1 = true ↔ checkSpec oracle.compression input) ∧
    ev.2 ≤ CHECK_BUDGET input.positions.card := by
  have hcard : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
  have htLe : (touchedCaps input.positions).length ≤ 16 := by
    have : (touchedCaps input.positions).length = (capsOf (touchedPred input.positions)).length := by
      rw [capsOf_touchedPred]
    rw [this]; exact capsOf_length_le _
  have hfit : checkMaxCalls input.positions.card (touchedCaps input.positions).length ≤
      CHECK_BUDGET input.positions.card := by
    simpa [checkMaxCalls] using check_queries_fit input.positions.card (touchedCaps input.positions).length htLe
  unfold Submission.scheme Submission.run
  dsimp only
  by_cases hpf : input.proof.length ≤ submission.sizes.proof
  · simp only [hpf, decide_true, ↓reduceIte, bne_self_eq_false]
    have hmap : oracle.eval ((fun result : Execution => result.exit == .success) <$>
        simulateQ checkHandler (execute (submission.image .check) (submission.steps .check)
          (submission.initialState .check input) false)) =
      let ev := oracle.eval (simulateQ checkHandler (execute (submission.image .check) (submission.steps .check)
        (submission.initialState .check input) false))
      (ev.1.exit == .success, ev.2) := by
      simp only [Oracle.eval, map_eq_bind_pure_comp, simulateQ_bind, WriterT.run_bind, simulateQ_pure]
      rfl
    rw [hmap, execute_false_eval_eq_det]
    dsimp only
    have ⟨_, hiff, hcalls⟩ := execute_check_det oracle input hpf
    exact ⟨by simp [beq_iff_eq, hiff], hcalls.trans hfit⟩
  · simp only [hpf, decide_false, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, map_pure]
    change ((false, 0).1 = true ↔ checkSpec oracle.compression input) ∧ (false, 0).2 ≤ CHECK_BUDGET input.positions.card
    refine ⟨?_, Nat.zero_le _⟩
    constructor
    · intro h; cases h
    · intro hspec
      exfalso; apply hpf
      unfold checkSpec at hspec
      dsimp only at hspec
      split_ifs at hspec with h0 h1
      · rw [hspec]; exact Nat.zero_le _
      · rw [hspec.1, proof_size_val]
        unfold mode0HeaderBytes; rw [len_val] at hcard; omega
      · rw [hspec.1, proof_size_val]
        unfold mode1HeaderBytes
        rw [len_val] at hcard; omega

end CommitGolfCandidate.CheckExec

