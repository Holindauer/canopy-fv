import CommitGolfCandidate.VcrMacrosExtra
import CommitGolfCandidate.CanopyVCRSpec
import CommitGolfCandidate.VcrSubCoset
import CommitGolfCandidate.VcrSubFull
import CommitGolfCandidate.Execution

/-!
# Shared Proof-Layout Deserializers & Instruction Slices for `opening`

Provides:
1. Layout constants for `opening` (`openTrapdoorAddr`, `openSaltAddr`, `openIndicesAddr`,
   `openValuesAddr`, `openProofAddr`, `openProofSize`).
2. `opening_hasMainSlice`: one-shot kernel verification that all 861 main instructions of
   `submission.image .opening` (`0..860`) decode to base RV64IM instructions, plus fast
   `opening_slice` and `opening_fetch` helpers.
3. Shared memory deserializers (`readUpperMode0`, `readBaseFoldQueryProof`, `readUpperMode1`,
   `readBottomRecord`) used by BOTH `OpeningExec` and `CheckExec`, so completeness and
   soundness agree on the exact proof byte layout with zero marshaling gap.
-/

namespace CommitGolfCandidate.OpeningSlices

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.CanopyVCRSpec

set_option maxRecDepth 65536

/-! ## 1. Layout Constants (`depth = 24`) -/

def openTrapdoorAddr : Nat := 4295032864
def openSaltAddr : Nat := 5368774688
def openIndicesAddr : Nat := 5905645600
def openValuesAddr : Nat := 6039863328
def openProofAddr : Nat := 10334830624

theorem open_layout_eq :
    submission.layout.trapdoor = openTrapdoorAddr ∧
    openTrapdoorAddr + 64 * LENGTH = openSaltAddr ∧
    submission.layout.indices = openIndicesAddr ∧
    submission.layout.values = openValuesAddr ∧
    submission.layout.proof = openProofAddr ∧
    submission.sizes.proof = 213696 + 672 * LENGTH := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, ?_⟩ <;> decide

/-! ## 2. Verified Main Slice of `submission.image .opening` (`0..860`) -/

def openingMainWords : List (BitVec 32) :=
  (submission.image .opening).code.take 861

theorem openingMainWords_len : openingMainWords.length = 861 := by decide

theorem openingMain_allBase : allBase openingMainWords = true := by decide

def openingMainInstrs : List Instr := decodeInstrs openingMainWords

theorem openingMainInstrs_len : openingMainInstrs.length = 861 := by
  rw [openingMainInstrs, decodeInstrs_length, openingMainWords_len]

theorem opening_hasMainSlice :
    HasSlice (submission.image .opening) 0 openingMainInstrs := by
  apply hasSlice_of_allBase _ 0 openingMainWords
  · rw [opening_code_len]; omega
  · rw [opening_code_len, openingMainWords_len]; omega
  · simp [openingMainWords]
  · exact openingMain_allBase

theorem opening_slice (idx : Nat) (sub : List Instr)
    (hle : idx + sub.length ≤ 861)
    (heq : (openingMainInstrs.drop idx).take sub.length = sub) :
    HasSlice (submission.image .opening) idx sub := by
  have h := hasSlice_extract opening_hasMainSlice idx (by rw [openingMainInstrs_len]; exact hle) heq
  simpa using h

theorem opening_fetch (idx : Nat) (i : Instr) (s : MachineState)
    (hlt : idx < 861) (heq : openingMainInstrs[idx]'(by rw [openingMainInstrs_len]; exact hlt) = i)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) :
    fetch (submission.image .opening) s = some (.base i) := by
  have hf := fetch_of_hasSlice opening_hasMainSlice s idx (by rw [openingMainInstrs_len]; exact hlt)
    (by simpa using hpc)
  rw [List.getElem?_eq_getElem (by rw [openingMainInstrs_len]; exact hlt), Option.getD_some, heq] at hf
  exact hf

/-! ## 3. Shared Proof Memory Deserializers (Used by Both `OpeningExec` and `CheckExec`) -/

/-- Exact Mode 0 upper proof byte length (`512 = 16 * 32`). -/
def mode0HeaderBytes : Nat := 512

/-- Exact Mode 1 upper proof byte length for `t` touched caps (`32 * t + 213184`). -/
def mode1HeaderBytes (t : Nat) : Nat := 32 * t + 213184

/-- Exact byte length of one bottom record (`672 = 32 + 20 * 32`). -/
def bottomRecordBytes : Nat := 672

/-- Exact byte length of a single serialized BaseFold query (`608 = 19 * 32`). -/
def bfQueryBytes : Nat := 608

/-- Expected total proof byte length for `|Q| = qLen` and `t = (touchedCaps positions).length`. -/
def expectedProofBytes (qLen t : Nat) : Nat :=
  if qLen = 0 then 0
  else if qLen < canopyModeThreshold then mode0HeaderBytes + bottomRecordBytes * qLen
  else mode1HeaderBytes t + bottomRecordBytes * qLen

theorem expectedProofBytes_le_max (qLen t : Nat) (hq : qLen ≤ LENGTH) (ht : t ≤ 16) :
    expectedProofBytes qLen t ≤ submission.sizes.proof := by
  have hmax : submission.sizes.proof = 213696 + 672 * LENGTH := by decide
  rw [hmax]; unfold expectedProofBytes mode0HeaderBytes mode1HeaderBytes bottomRecordBytes canopyModeThreshold
  split_ifs <;> omega

theorem expectedProofBytes_batch (t : Nat) (ht : t ≤ 16) :
    expectedProofBytes BATCH t ≤ 299712 := by
  have hB : BATCH = 128 := rfl
  rw [hB]; unfold expectedProofBytes mode1HeaderBytes bottomRecordBytes canopyModeThreshold
  simp only [show ¬(128 = 0) by omega, show ¬(128 < 128) by omega, ↓reduceIte]
  omega

/-- Read all 16 Mode 0 cap roots from `base .. base + 512`. -/
def readUpperMode0 (s : MachineState) (base : Nat) : Fin 16 → Digest :=
  fun v => readDigest s (base + 32 * v.val)

/-- Read one 608-byte (`19`-digest) BaseFold query opening starting at `base`. -/
def readBaseFoldQueryProof (s : MachineState) (base : Nat) : BaseFoldQueryProof where
  L0 := readDigest s base
  R0 := readDigest s (base + 32)
  sib0 := (List.range 5).map fun k => readDigest s (base + 64 + 32 * k)
  coset1 := readDigest s (base + 224)
  sib1 := (List.range 4).map fun k => readDigest s (base + 256 + 32 * k)
  coset2 := readDigest s (base + 384)
  sib2 := (List.range 3).map fun k => readDigest s (base + 416 + 32 * k)
  coset3 := readDigest s (base + 512)
  sib3 := (List.range 2).map fun k => readDigest s (base + 544 + 32 * k)

/-- Read a full Mode 1 `VCRUpperProof` (with `t` touched cap roots) starting at `base`. -/
def readUpperMode1 (t : Nat) (s : MachineState) (base : Nat) : VCRUpperProof where
  capRoots := (List.range t).map fun k => readDigest s (base + 32 * k)
  c00 := readDigest s (base + 32 * t)
  c02 := readDigest s (base + 32 * t + 32)
  rt1 := readDigest s (base + 32 * t + 64)
  c10 := readDigest s (base + 32 * t + 96)
  c12 := readDigest s (base + 32 * t + 128)
  rt2 := readDigest s (base + 32 * t + 160)
  c20 := readDigest s (base + 32 * t + 192)
  c22 := readDigest s (base + 32 * t + 224)
  rt3 := readDigest s (base + 32 * t + 256)
  c30 := readDigest s (base + 32 * t + 288)
  c32 := readDigest s (base + 32 * t + 320)
  zeta' := readDigest s (base + 32 * t + 352)
  queries := fun idx =>
    readBaseFoldQueryProof s (base + 32 * t + 384 + bfQueryBytes * idx.val)

/-- Read one 672-byte bottom record `(salt, 20 siblings)` starting at `base`. -/
def readBottomRecord (s : MachineState) (base : Nat) : Digest × List Digest :=
  (readDigest s base, (List.range vcrBottomDepth).map fun k => readDigest s (base + 32 + 32 * k))

theorem readBaseFoldQueryProof_congr (s1 s2 : MachineState) (base : Nat)
    (h : ∀ off < 19, readDigest s1 (base + 32 * off) = readDigest s2 (base + 32 * off)) :
    readBaseFoldQueryProof s1 base = readBaseFoldQueryProof s2 base := by
  have h0 : readDigest s1 base = readDigest s2 base := by
    simpa only [Nat.mul_zero, Nat.add_zero] using h 0 (by omega)
  have h1 : readDigest s1 (base + 32) = readDigest s2 (base + 32) := by
    simpa only [Nat.mul_one] using h 1 (by omega)
  have h7 : readDigest s1 (base + 224) = readDigest s2 (base + 224) := h 7 (by omega)
  have h12 : readDigest s1 (base + 384) = readDigest s2 (base + 384) := h 12 (by omega)
  have h16 : readDigest s1 (base + 512) = readDigest s2 (base + 512) := h 16 (by omega)
  have hs0 : ((List.range 5).map fun k => readDigest s1 (base + 64 + 32 * k)) =
      ((List.range 5).map fun k => readDigest s2 (base + 64 + 32 * k)) := by
    apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    rw [show base + 64 + 32 * k = base + 32 * (2 + k) by omega]; exact h (2 + k) (by omega)
  have hs1 : ((List.range 4).map fun k => readDigest s1 (base + 256 + 32 * k)) =
      ((List.range 4).map fun k => readDigest s2 (base + 256 + 32 * k)) := by
    apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    rw [show base + 256 + 32 * k = base + 32 * (8 + k) by omega]; exact h (8 + k) (by omega)
  have hs2 : ((List.range 3).map fun k => readDigest s1 (base + 416 + 32 * k)) =
      ((List.range 3).map fun k => readDigest s2 (base + 416 + 32 * k)) := by
    apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    rw [show base + 416 + 32 * k = base + 32 * (13 + k) by omega]; exact h (13 + k) (by omega)
  have hs3 : ((List.range 2).map fun k => readDigest s1 (base + 544 + 32 * k)) =
      ((List.range 2).map fun k => readDigest s2 (base + 544 + 32 * k)) := by
    apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    rw [show base + 544 + 32 * k = base + 32 * (17 + k) by omega]; exact h (17 + k) (by omega)
  unfold readBaseFoldQueryProof
  rw [h0, h1, h7, h12, h16, hs0, hs1, hs2, hs3]

theorem readUpperMode1_congr (t : Nat) (s1 s2 : MachineState) (base : Nat)
    (h : ∀ off < t + 12 + 19 * vcrNumQueries,
      readDigest s1 (base + 32 * off) = readDigest s2 (base + 32 * off)) :
    readUpperMode1 t s1 base = readUpperMode1 t s2 base := by
  have hv : vcrNumQueries = 350 := rfl
  have hd : ∀ k < 12, readDigest s1 (base + 32 * t + 32 * k) = readDigest s2 (base + 32 * t + 32 * k) := by
    intro k hk
    rw [show base + 32 * t + 32 * k = base + 32 * (t + k) by omega]
    exact h (t + k) (by omega)
  have hcaps : ((List.range t).map fun k => readDigest s1 (base + 32 * k)) =
      ((List.range t).map fun k => readDigest s2 (base + 32 * k)) := by
    apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk; exact h k (by omega)
  have h0 : readDigest s1 (base + 32 * t) = readDigest s2 (base + 32 * t) := by
    simpa only [Nat.mul_zero, Nat.add_zero] using hd 0 (by omega)
  have h1 : readDigest s1 (base + 32 * t + 32) = readDigest s2 (base + 32 * t + 32) := by
    simpa only [Nat.mul_one] using hd 1 (by omega)
  have h2 := hd 2 (by omega)
  have h3 := hd 3 (by omega)
  have h4 := hd 4 (by omega)
  have h5 := hd 5 (by omega)
  have h6 := hd 6 (by omega)
  have h7 := hd 7 (by omega)
  have h8 := hd 8 (by omega)
  have h9 := hd 9 (by omega)
  have h10 := hd 10 (by omega)
  have h11 := hd 11 (by omega)
  have hqs : (fun idx : Fin vcrNumQueries =>
      readBaseFoldQueryProof s1 (base + 32 * t + 384 + bfQueryBytes * idx.val)) =
      (fun idx : Fin vcrNumQueries =>
      readBaseFoldQueryProof s2 (base + 32 * t + 384 + bfQueryBytes * idx.val)) := by
    funext idx
    apply readBaseFoldQueryProof_congr
    intro off hoff
    have hi := idx.isLt
    have haddr : base + 32 * t + 384 + bfQueryBytes * idx.val + 32 * off =
        base + 32 * (t + 12 + 19 * idx.val + off) := by
      unfold bfQueryBytes; omega
    rw [haddr]
    exact h (t + 12 + 19 * idx.val + off) (by omega)
  unfold readUpperMode1
  rw [hcaps, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hqs]

theorem readUpperMode1_congr_mem (t : Nat) (s1 s2 : MachineState) (base : Nat)
    (hB : base + mode1HeaderBytes t ≤ MEMORY_BYTES)
    (h : ∀ w : Word, base ≤ w.toNat → w.toNat < base + mode1HeaderBytes t → s1.getMem w = s2.getMem w) :
    readUpperMode1 t s1 base = readUpperMode1 t s2 base := by
  apply readUpperMode1_congr
  intro off hoff
  apply readDigest_congr
  intro j hj
  apply h
  · have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
    have hv : vcrNumQueries = 350 := rfl
    unfold mode1HeaderBytes at hB
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
    have hv : vcrNumQueries = 350 := rfl
    unfold mode1HeaderBytes at hB ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem readUpperMode0_congr_mem (s1 s2 : MachineState) (base : Nat)
    (hB : base + mode0HeaderBytes ≤ MEMORY_BYTES)
    (h : ∀ w : Word, base ≤ w.toNat → w.toNat < base + mode0HeaderBytes → s1.getMem w = s2.getMem w) :
    readUpperMode0 s1 base = readUpperMode0 s2 base := by
  funext v
  apply readDigest_congr
  intro j hj
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hv := v.isLt
  unfold mode0HeaderBytes at hB h
  apply h
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem readBottomRecord_congr_mem (s1 s2 : MachineState) (base : Nat)
    (hB : base + bottomRecordBytes ≤ MEMORY_BYTES)
    (h : ∀ w : Word, base ≤ w.toNat → w.toNat < base + bottomRecordBytes → s1.getMem w = s2.getMem w) :
    readBottomRecord s1 base = readBottomRecord s2 base := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  unfold bottomRecordBytes at hB h
  apply Prod.ext
  · unfold readBottomRecord; dsimp only
    apply readDigest_congr; intro j hj; apply h
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · unfold readBottomRecord vcrBottomDepth; dsimp only
    apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    apply readDigest_congr; intro j hj; apply h
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-! ## 4. Bitwise Coset-Sibling Identities & Touched-Mask Helpers -/

theorem xor_16_eq (q0 : Nat) (hq : q0 < 32) :
    q0 ^^^ 16 = if 16 ≤ q0 then q0 % 16 else q0 % 16 + 16 := by
  interval_cases q0 <;> decide

theorem xor_8_eq (q1 : Nat) (hq : q1 < 16) :
    q1 ^^^ 8 = if 8 ≤ q1 then q1 % 8 else q1 % 8 + 8 := by
  interval_cases q1 <;> decide

theorem xor_4_eq (q2 : Nat) (hq : q2 < 8) :
    q2 ^^^ 4 = if 4 ≤ q2 then q2 % 4 else q2 % 4 + 4 := by
  interval_cases q2 <;> decide

theorem testBit_touchedMask (positions : Positions) (v : Fin 16) :
    ((touchedMask positions >>> v.val) &&& 1) =
      if v ∈ touchedCaps positions then 1 else 0 := by
  have hbit : (touchedMask positions >>> v.val) &&& 1 =
      if (touchedMask positions).testBit v.val then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    by_cases h : (touchedMask positions / 2 ^ v.val) % 2 = 1
    · simp [h]
    · have h0 : (touchedMask positions / 2 ^ v.val) % 2 = 0 := by omega
      simp [h, h0]
  rw [hbit]
  -- Show `(touchedMask positions).testBit v.val = decide (v ∈ touchedCaps positions)`
  have hsum : ∀ (l : List (Fin 16)), l.Nodup →
      (l.foldl (fun acc (u : Fin 16) => acc + 2 ^ u.val) 0).testBit v.val = decide (v ∈ l) := by
    intro l
    have haux : ∀ (l : List (Fin 16)) (acc : Nat), l.Nodup →
        (∀ u ∈ l, acc.testBit u.val = false) →
        (l.foldl (fun a (u : Fin 16) => a + 2 ^ u.val) acc).testBit v.val =
          (acc.testBit v.val || decide (v ∈ l)) := by
      intro l
      induction l with
      | nil => intro acc _ _; simp
      | cons hd tl ih =>
        intro acc hnd hdisj
        rw [List.nodup_cons] at hnd
        have hhd0 : acc.testBit hd.val = false := hdisj hd (List.mem_cons_self ..)
        have hadd : ∀ k : Nat, (acc + 2 ^ hd.val).testBit k = (acc.testBit k || decide (hd.val = k)) := by
          intro k
          have hpow : 0 < 2 ^ hd.val := Nat.two_pow_pos hd.val
          have h0 : (acc / 2 ^ hd.val) % 2 = 0 := by
            rw [Nat.testBit_eq_decide_div_mod_eq] at hhd0
            have := of_decide_eq_false hhd0; omega
          by_cases hk : hd.val = k
          · subst hk
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ hpow,
                Nat.add_mod, h0]; simp
          · simp only [hk, decide_false, Bool.or_false]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            by_cases hlt : k < hd.val
            · have hdvd : 2 ^ (k + 1) ∣ 2 ^ hd.val := Nat.pow_dvd_pow 2 (by omega)
              rcases hdvd with ⟨q, hq⟩
              have hq2 : 2 ^ hd.val = 2 ^ k * (2 * q) := by
                rw [hq, pow_succ]; ring
              rw [hq2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_mod_self_left]
            · have hgt : hd.val + 1 ≤ k := by omega
              have hsplit : acc = 2 ^ (hd.val + 1) * (acc / 2 ^ (hd.val + 1)) + acc % 2 ^ hd.val := by
                have h1 := Nat.div_add_mod acc (2 ^ hd.val)
                have h2 := Nat.div_add_mod (acc / 2 ^ hd.val) 2
                rw [h0, Nat.add_zero] at h2
                rw [← h2, ← Nat.mul_assoc, Nat.mul_comm (2 ^ hd.val) 2, ← pow_succ'] at h1
                rw [Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ hd.val) 2, ← pow_succ'] at h1
                omega
              have hlt1 : acc % 2 ^ hd.val + 2 ^ hd.val < 2 ^ (hd.val + 1) := by
                have := Nat.mod_lt acc hpow; rw [pow_succ]; omega
              have hdvd : 2 ^ (hd.val + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hgt
              rcases hdvd with ⟨q, hq⟩
              have hd1 : acc / 2 ^ k = (acc / 2 ^ (hd.val + 1)) / q := by
                rw [hq, ← Nat.div_div_eq_div_mul]
              have hd2 : (acc + 2 ^ hd.val) / 2 ^ k = (acc / 2 ^ (hd.val + 1)) / q := by
                rw [hq, ← Nat.div_div_eq_div_mul]
                congr 1
                conv_lhs => rw [hsplit]
                rw [Nat.add_assoc, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt1, Nat.add_zero]
              rw [hd1, hd2]
        simp only [List.foldl_cons]
        rw [ih (acc + 2 ^ hd.val) hnd.2 (fun u hu => by
          rw [hadd u.val, hdisj u (List.mem_cons_of_mem _ hu)]
          have hne : hd.val ≠ u.val := fun heq => hnd.1 (Fin.ext heq ▸ hu)
          simp [hne])]
        rw [hadd v.val]
        by_cases hv : v = hd
        · subst hv; simp
        · have hne : hd.val ≠ v.val := fun heq => hv (Fin.ext heq.symm)
          simp [hne, hv]
    intro hnd
    have h0 := haux l 0 hnd (fun _ _ => by simp)
    simpa using h0
  rw [touchedMask, hsum _ (touchedCaps_nodup positions)]
  by_cases hm : v ∈ touchedCaps positions <;> simp [hm]

/-! ## 5. Deterministic Compression Simulation Helpers (`simulateQ impl`) -/

section SimHelpers

open OracleComp CommitGolfCandidate.VcrMacrosExtra CommitGolfCandidate.VcrSubCoset

theorem sim_execute_compose {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (image : Image) (a b : Nat) (s s1 : MachineState) (cy1 oc1 : Nat)
    (ha : simulateQ impl (execute image a s false) = pure ⟨.unfinished, s1, cy1, oc1⟩) :
    simulateQ impl (execute image (a + b) s false) =
      (fun e => e.charge cy1 oc1) <$> simulateQ impl (execute image b s1 false) := by
  rw [execute_add, simulateQ_bind, ha, pure_bind]
  simp only [resume, ↓reduceIte, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure]
  rfl

theorem sim_execute_compose_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (image : Image) (a b : Nat) (s s1 s2 : MachineState)
    (ex2 : Exit) (cy1 oc1 cy2 oc2 : Nat)
    (ha : simulateQ impl (execute image a s false) = pure ⟨.unfinished, s1, cy1, oc1⟩)
    (hb : simulateQ impl (execute image b s1 false) = pure ⟨ex2, s2, cy2, oc2⟩) :
    simulateQ impl (execute image (a + b) s false) =
      pure ⟨ex2, s2, cy1 + cy2, oc1 + oc2⟩ := by
  rw [sim_execute_compose impl image a b s s1 cy1 oc1 ha, hb]
  simp [Execution.charge]

theorem sim_execute_compose_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (image : Image) (a b : Nat) (s s1 s2 : MachineState)
    (ex2 : Exit) (cy1 cy2 oc2 : Nat)
    (ha : execute image a s false = pure ⟨.unfinished, s1, cy1, 0⟩)
    (hb : simulateQ impl (execute image b s1 false) = pure ⟨ex2, s2, cy2, oc2⟩) :
    simulateQ impl (execute image (a + b) s false) =
      pure ⟨ex2, s2, cy1 + cy2, oc2⟩ := by
  have ha' : simulateQ impl (execute image a s false) = pure ⟨.unfinished, s1, cy1, 0⟩ := by
    rw [ha, simulateQ_pure]
  simpa using sim_execute_compose_eq impl image a b s s1 s2 ex2 cy1 0 cy2 oc2 ha' hb

theorem sim_execute_compose_done {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (image : Image) (a b : Nat) (s s1 : MachineState)
    (ex : Exit) (hne : ex ≠ .unfinished) (cy1 oc1 : Nat)
    (ha : simulateQ impl (execute image a s false) = pure ⟨ex, s1, cy1, oc1⟩) :
    simulateQ impl (execute image (a + b) s false) = pure ⟨ex, s1, cy1, oc1⟩ := by
  rw [execute_add, simulateQ_bind, ha, pure_bind]
  cases ex with
  | unfinished => exact (hne rfl).elim
  | success => simp [resume, simulateQ_pure]
  | failure => simp [resume, simulateQ_pure]

theorem sim_world_compress_bind {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    {α : Type} (x : BitVec COMPRESSION_INPUT_LENGTH) (k : Digest → OracleComp World α) :
    simulateQ impl ((World.query (.inr (.inl x)) : OracleComp World Digest) >>= k) =
      simulateQ impl (k (compress x)) :=
  (simulateQ_bind impl (World.query (.inr (.inl x))) k).trans <| by
    have hq : simulateQ impl (World.query (.inr (.inl x))) =
        (pure (compress x) : m (World.Range (.inr (.inl x)))) := by
      rw [simulateQ_spec_query]; exact hcomp x
    rw [hq]; exact pure_bind _ _

theorem sim_execute_compressScratch {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (image : Image) (baseIdx : Nat) (s : MachineState)
    (hslice : HasSlice image baseIdx compressScratchInstrs)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress) :
    let d := combine compress (readDigest s scratchCompress) (readDigest s (scratchCompress + 32))
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 6)) ∧
      readDigest s' scratchCompress = d ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 32 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute image 6 s false) =
        pure ⟨.unfinished, s', 5 + COMPRESSION_CYCLES, 1⟩ := by
  intro d
  have hex := execute_compressScratch image baseIdx scratchCompress s false hslice hpc hx21
    (by decide) (by decide)
  refine ⟨compressScratchNext s baseIdx scratchCompress d, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · have h1 := readDigest_setDigestWords_eq s scratchCompress d (by decide)
    have h2 : readDigest (compressScratchNext s baseIdx scratchCompress d) scratchCompress =
        readDigest (setDigestWords s scratchCompress d) scratchCompress :=
      readDigest_congr _ _ _ (fun _ _ => by simp [compressScratchNext, MachineState.getMem,
        MachineState.setPC, MachineState.setReg])
    rw [h2, h1]
  · intro r h5 h10 h11 h12 h13
    have hr1 : (compressScratchNext s baseIdx scratchCompress d).getReg r =
        (setDigestWords s scratchCompress d).getReg r := by
      simp [compressScratchNext, MachineState.getReg, MachineState.setPC, MachineState.setReg,
        h5, h10, h11, h12, h13]
    rw [hr1, setDigestWords_getReg]
  · intro w hw
    have hm : (compressScratchNext s baseIdx scratchCompress d).getMem w =
        (setDigestWords s scratchCompress d).getMem w := by
      simp [compressScratchNext, MachineState.getMem, MachineState.setPC, MachineState.setReg]
    rw [hm]
    exact setDigestWords_getMem_outside s scratchCompress d w (fun j hj heq => by
      have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
      have hsc : scratchCompress = 256 := rfl
      have htn : w.toNat = scratchCompress + 8 * j := by
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)
  · rw [hex]
    exact (sim_world_compress_bind impl compress hcomp _ _).trans (simulateQ_pure _ _)

theorem sim_execute_fsAbsorb {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (image : Image) (baseIdx : Nat) (src : Reg) (srcOff srcBase : Nat) (s : MachineState)
    (hslice : HasSlice image baseIdx (fsAbsorbInstrs src srcOff))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hsrc : s.getReg src = BitVec.ofNat 64 srcBase)
    (hsrcNe : src ≠ .x6)
    (hsrcA : srcBase % 8 = 0) (hoffA : srcOff % 8 = 0) (hoffLt : srcOff + 24 < 2048)
    (hsrcB : srcBase + srcOff + 32 ≤ MEMORY_BYTES)
    (hdisj : srcBase + srcOff + 32 ≤ scratchCompress ∨ scratchCompress + 64 ≤ srcBase + srcOff) :
    let d := combine compress (readDigest s (scratchState + offTR)) (readDigest s (srcBase + srcOff))
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 30)) ∧
      readDigest s' (scratchState + offTR) = d ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute image 30 s false) =
        pure ⟨.unfinished, s', 29 + COMPRESSION_CYCLES, 1⟩ := by
  intro d
  rcases execute_fsAbsorb image baseIdx src srcOff srcBase s false hslice hpc hx3 hx21 hsrc hsrcNe
    hoffLt hoffA (by omega) hsrcB hdisj with ⟨sOut, hpost, hex⟩
  rcases hpost d with ⟨hs_pc, hs_tr, hs_reg, hs_mem⟩
  refine ⟨sOut d, hs_pc, hs_tr, hs_reg, hs_mem, ?_⟩
  rw [hex]
  exact (sim_world_compress_bind impl compress hcomp _ _).trans (simulateQ_pure _ _)

private def detWorldImpl (compress : Compression) : QueryImpl World Id :=
  fun q => match q with
  | .inl _ => pure default
  | .inr (.inl x) => pure (compress x)
  | .inr (.inr _) => pure default

theorem mem_support_of_simulateQ_id {α : Type} (impl : QueryImpl World Id)
    (comp : OracleComp World α) :
    (simulateQ impl comp : Id α) ∈ support comp := by
  induction comp using OracleComp.inductionOn with
  | pure a => rw [simulateQ_pure]; exact Set.mem_singleton_iff.mpr rfl
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact (mem_support_bind_iff _ _ _).mpr ⟨impl q, mem_support_query q (impl q), ih (impl q)⟩

private theorem cosetLeafOracle_sim_eq_id {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (code : Nat → Digest) (n : Nat) :
    ∀ rem idx acc,
      simulateQ impl (cosetLeafOracle code n idx rem acc) =
        pure (simulateQ (detWorldImpl compress) (cosetLeafOracle code n idx rem acc) : Id (Nat → Digest))
  | 0, _, _ => by rw [cosetLeafOracle, simulateQ_pure, simulateQ_pure]; rfl
  | rem + 1, idx, acc => by
    conv_lhs => rw [cosetLeafOracle]
    conv_rhs => rw [cosetLeafOracle]
    refine (sim_world_compress_bind impl compress hcomp (code (idx + n) ++ code idx) _).trans ?_
    have hid : (simulateQ (detWorldImpl compress)
      ((World.query (.inr (.inl (code (idx + n) ++ code idx))) : OracleComp World Digest) >>=
        fun d => cosetLeafOracle code n (idx + 1) rem
          (fun idx_1 => if idx_1 = n + idx then d else acc idx_1)) : Id (Nat → Digest)) =
      (simulateQ (detWorldImpl compress) (cosetLeafOracle code n (idx + 1) rem
        (fun idx_1 => if idx_1 = n + idx then compress (code (idx + n) ++ code idx) else acc idx_1)) : Id _) :=
      sim_world_compress_bind (detWorldImpl compress) compress (fun _ => rfl) _ _
    exact (cosetLeafOracle_sim_eq_id impl compress hcomp code n rem (idx + 1) _).trans
      (congrArg pure hid.symm)

private theorem cosetIntOracle_sim_eq_id {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x)) :
    ∀ u acc,
      simulateQ impl (cosetIntOracle u acc) =
        pure (simulateQ (detWorldImpl compress) (cosetIntOracle u acc) : Id (Nat → Digest))
  | 0, _ => by rw [cosetIntOracle, simulateQ_pure, simulateQ_pure]; rfl
  | u + 1, acc => by
    conv_lhs => rw [cosetIntOracle]
    conv_rhs => rw [cosetIntOracle]
    refine (sim_world_compress_bind impl compress hcomp (acc (2 * (u + 1) + 1) ++ acc (2 * (u + 1))) _).trans ?_
    have hid : (simulateQ (detWorldImpl compress)
      ((World.query (.inr (.inl (acc (2 * (u + 1) + 1) ++ acc (2 * (u + 1))))) : OracleComp World Digest) >>=
        fun d => cosetIntOracle u (fun idx_1 => if idx_1 = u + 1 then d else acc idx_1)) : Id (Nat → Digest)) =
      (simulateQ (detWorldImpl compress) (cosetIntOracle u
        (fun idx_1 => if idx_1 = u + 1 then compress (acc (2 * (u + 1) + 1) ++ acc (2 * (u + 1))) else acc idx_1)) : Id _) :=
      sim_world_compress_bind (detWorldImpl compress) compress (fun _ => rfl) _ _
    exact (cosetIntOracle_sim_eq_id impl compress hcomp u _).trans
      (congrArg pure hid.symm)

private theorem cosetTreeOracle_sim_eq_id {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (code : Nat → Digest) (n : Nat) :
    simulateQ impl (cosetTreeOracle code n) =
      pure (simulateQ (detWorldImpl compress) (cosetTreeOracle code n) : Id (Nat → Digest)) := by
  unfold cosetTreeOracle
  rw [simulateQ_bind, simulateQ_bind, cosetLeafOracle_sim_eq_id impl compress hcomp, pure_bind,
      cosetIntOracle_sim_eq_id impl compress hcomp]
  rfl

theorem sim_execute_cosetTreeSub {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (image : Image) (libBase codePtr heapPtr j retIdx : Nat)
    (hj : j < 4) (c : Fin (bfCodeLen j) → GF256) (s : MachineState)
    (hlib : HasVcrLibBasic image libBase)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 44)))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 codePtr)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 heapPtr)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (bfCodeLen (j + 1)))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hcA : codePtr % 8 = 0) (hhA : heapPtr % 8 = 0)
    (hdisj1 : scratchCompress + 64 ≤ codePtr)
    (hdisj2 : codePtr + 64 * bfCodeLen (j + 1) ≤ heapPtr)
    (hhB : heapPtr + 64 * bfCodeLen (j + 1) ≤ MEMORY_BYTES)
    (hcode : ∀ i (hi : i < bfCodeLen j), readDigest s (codePtr + 32 * i) = (c ⟨i, hi⟩).bits) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx) ∧
      (∀ u, 1 ≤ u → u < 2 * bfCodeLen (j + 1) →
        readDigest s' (heapPtr + 32 * u) = cosetNode compress j hj c u) ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x20 → r ≠ .x22 → r ≠ .x23 → r ≠ .x29 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < heapPtr + 32 ∨ heapPtr + 64 * bfCodeLen (j + 1) ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute image (cosetTreeStepCount (bfCodeLen (j + 1))) s false) =
        pure ⟨.unfinished, s', cosetTreeCycleCount (bfCodeLen (j + 1)),
          cosetTreeCallCount (bfCodeLen (j + 1))⟩ := by
  have hmLo : 2 ≤ bfCodeLen (j + 1) := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hmHi : bfCodeLen (j + 1) ≤ 32 := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  rcases execute_cosetTreeSub image libBase codePtr heapPtr (bfCodeLen (j + 1)) retIdx s false
    hlib hmLo hmHi hpc hx1 hret hx14 hx15 hx16 hx21 hcA hhA hdisj1 hdisj2 hhB with
    ⟨fin, hpost, hex⟩
  set heap : Nat → Digest :=
    (simulateQ (detWorldImpl compress)
      (cosetTreeOracle (fun i => readDigest s (codePtr + 32 * i)) (bfCodeLen (j + 1))) : Id _)
  have hmem : heap ∈ support (cosetTreeOracle (fun i => readDigest s (codePtr + 32 * i)) (bfCodeLen (j + 1))) :=
    mem_support_of_simulateQ_id (detWorldImpl compress) _
  have hheap_eq : ∀ u, 1 ≤ u → u < 2 * bfCodeLen (j + 1) → heap u = cosetNode compress j hj c u := by
    rcases cosetTreeOracle_eq_cosetNode (detWorldImpl compress) compress (fun _ => rfl) j hj c
      (fun i => readDigest s (codePtr + 32 * i)) hcode with ⟨heap', hheq', hhsim'⟩
    have heq : heap = heap' := hhsim'
    rw [heq]; exact hheq'
  have hheap_sim : simulateQ impl
      (cosetTreeOracle (fun i => readDigest s (codePtr + 32 * i)) (bfCodeLen (j + 1))) = pure heap :=
    cosetTreeOracle_sim_eq_id impl compress hcomp _ _
  have hp := hpost heap hmem
  refine ⟨fin heap, hp.pc, fun u hu1 hu2 => by rw [hp.heapMem u hu1 hu2, hheap_eq u hu1 hu2],
    hp.regs, ?_, ?_⟩
  · intro w hsc hhp
    apply hp.mem w
    · intro k hk heq
      have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
      have hscV : scratchCompress = 256 := rfl
      have htn : w.toNat = scratchCompress + 8 * k := by
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro u hu1 hu2 k hk heq
      have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
      have htn : w.toNat = heapPtr + 32 * u + 8 * k := by
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [hex, simulateQ_bind, hheap_sim, pure_bind, simulateQ_pure]

end SimHelpers

end CommitGolfCandidate.OpeningSlices

