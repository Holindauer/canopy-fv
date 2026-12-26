import CommitGolfCandidate.OpeningSlices
import CommitGolfCandidate.VcrSubEncode
import CommitGolfCandidate.VcrSubGfMul

/-!
# Shared RV64IM Execution, BitVec, Digest & Touched-Cap Helpers

Common register/memory/PC lemmas, `execute_copyDigest_post`, pure `capsOf`/`capsBefore`
combinatorics, `rdxWeight` correspondence, and Mode 1 setup cost formulas shared across
opening and check execution modules.
-/

namespace CommitGolfCandidate.Rv64Helpers

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubGfMul CommitGolfCandidate.VcrSubCoset CommitGolfCandidate.VcrSubEncode
open CommitGolfCandidate.VcrMacrosExtra CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.CanopyVCRSpec CommitGolfCandidate.CanopySumcheck

/-! ## Register, Memory & PC Primitives (Complementing `Rv64Slice` / `Rv64Macros`) -/

theorem setPC_mem' (s : MachineState) (p : Word) : (s.setPC p).mem = s.mem := rfl

theorem setReg_mem' (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).mem = s.mem := by
  by_cases h : r = .x0 <;> simp [MachineState.setReg, h]

theorem getMem_setMem_eq' (s : MachineState) (a v : Word) :
    (s.setMem a v).getMem a = v := by
  simp only [MachineState.getMem, MachineState.setMem, beq_self_eq_true, ↓reduceIte]

theorem getMem_setMem_ne' (s : MachineState) {a b : Word} (v : Word) (h : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq, h, ↓reduceIte]

theorem pc_add_delta (n d : Nat) :
    BitVec.ofNat 64 (0x1000 + 4 * n) + BitVec.ofNat 64 (4 * d) =
      BitVec.ofNat 64 (0x1000 + 4 * (n + d)) := by
  rw [← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem pc_sub_delta (n d : Nat) (h : d ≤ n) :
    BitVec.ofNat 64 (0x1000 + 4 * n) + (-BitVec.ofNat 64 (4 * d)) =
      BitVec.ofNat 64 (0x1000 + 4 * (n - d)) := by
  have heq : BitVec.ofNat 64 (0x1000 + 4 * n) =
      BitVec.ofNat 64 (0x1000 + 4 * (n - d)) + BitVec.ofNat 64 (4 * d) := by
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  rw [heq, add_neg_cancel_right]

theorem memValid_ld_sd (base off : Nat)
    (hba : (base + off) % 8 = 0) (hb : base + off + 8 ≤ MEMORY_BYTES)
    (hlt : base + off < 2 ^ 64) :
    accessValid (BitVec.ofNat 64 (base + off)) 8 = true := by
  unfold accessValid rangeValid
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hb, hba⟩

theorem execInstrBr_br_mem (s : MachineState) (ins : Instr)
    (h : (∃ r1 r2 imm, ins = .BNE r1 r2 imm) ∨ (∃ r1 r2 imm, ins = .BEQ r1 r2 imm)) :
    (execInstrBr s ins).mem = s.mem := by
  rcases h with ⟨r1, r2, imm, rfl⟩ | ⟨r1, r2, imm, rfl⟩
  · dsimp only [execInstrBr]; by_cases hc : (s.getReg r1 != s.getReg r2) = true <;> simp [hc, setPC_mem']
  · dsimp only [execInstrBr]; by_cases hc : (s.getReg r1 == s.getReg r2) = true <;> simp [hc, setPC_mem']

theorem execInstrBr_br_getReg (s : MachineState) (ins : Instr) (r : Reg)
    (h : (∃ r1 r2 imm, ins = .BNE r1 r2 imm) ∨ (∃ r1 r2 imm, ins = .BEQ r1 r2 imm)) :
    (execInstrBr s ins).getReg r = s.getReg r := by
  rcases h with ⟨r1, r2, imm, rfl⟩ | ⟨r1, r2, imm, rfl⟩
  · dsimp only [execInstrBr]; by_cases hc : (s.getReg r1 != s.getReg r2) = true <;> simp [hc]
  · dsimp only [execInstrBr]; by_cases hc : (s.getReg r1 == s.getReg r2) = true <;> simp [hc]

theorem execInstrBr_br_getMem (s : MachineState) (ins : Instr) (w : Word)
    (h : (∃ r1 r2 imm, ins = .BNE r1 r2 imm) ∨ (∃ r1 r2 imm, ins = .BEQ r1 r2 imm)) :
    (execInstrBr s ins).getMem w = s.getMem w := by
  simp only [MachineState.getMem, execInstrBr_br_mem s ins h]

/-! ## BitVec Arithmetic Helpers -/

theorem bv_shl_k (n k : Nat) (hk : k < 64) :
    BitVec.ofNat 64 n <<< (BitVec.ofNat 6 k).toNat = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem bv_ushr_k (n k : Nat) (hn : n < 2 ^ 64) (hk : k < 64) :
    BitVec.ofNat 64 n >>> (BitVec.ofNat 6 k).toNat = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show n / 2 ^ k < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem bv_ushr_reg (n k : Nat) (hn : n < 2 ^ 64) (hk : k < 64) :
    BitVec.ofNat 64 n >>> ((BitVec.ofNat 64 k).toNat % 64) = BitVec.ofNat 64 (n / 2 ^ k) := by
  have hk64 : (BitVec.ofNat 64 k).toNat % 64 = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk]
  rw [hk64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show n / 2 ^ k < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem bv_and_one (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 1 = BitVec.ofNat 64 (n &&& 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n &&& 1 < 2 ^ 64 from lt_of_le_of_lt (Nat.and_le_right ..) (by omega))]

theorem bv_or_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)]

theorem bv_shl_one (k : Nat) (hk : k < 64) :
    BitVec.ofNat 64 1 <<< ((BitVec.ofNat 64 k).toNat % 64) = BitVec.ofNat 64 (2 ^ k) := by
  have hk64 : (BitVec.ofNat 64 k).toNat % 64 = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk]
  rw [hk64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by omega)]

theorem wordsToDigest_low64 (v : Nat) (hv : v < 2 ^ 64) :
    wordsToDigest (BitVec.ofNat 64 v) 0#64 0#64 0#64 = BitVec.ofNat 256 v := by
  unfold wordsToDigest
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft,
    Nat.zero_or, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (show v < 2 ^ 256 by omega)]

theorem setDigestWords_getMem_out' (s : MachineState) (dst : Nat) (d : Digest)
    (w : Word) (hout : w.toNat < dst ∨ dst + 32 ≤ w.toNat) (hdstB : dst + 32 ≤ MEMORY_BYTES) :
    (setDigestWords s dst d).getMem w = s.getMem w := by
  apply setDigestWords_getMem_outside
  intro j hj heq
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have htn : w.toNat = dst + 8 * j := by
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem opening_fetch_slice (idx : Nat) (i : Instr) (s : MachineState)
    (hle : idx + 1 ≤ 861)
    (heq : (openingMainInstrs.drop idx).take 1 = [i])
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) :
    fetch (submission.image .opening) s = some (.base i) := by
  have hsl := opening_slice idx [i] hle heq
  have hf := fetch_of_hasSlice hsl s 0 (by simp) (by simpa using hpc)
  simpa using hf

/-! ## Shared `copyDigest` Postcondition Wrapper -/

theorem execute_copyDigest_post (image : Image) (baseIdx : Nat)
    (src dst : Reg) (srcOff dstOff srcBase dstBase : Nat) (s : MachineState)
    (hslice : HasSlice image baseIdx (copyDigestInstrs src dst srcOff dstOff))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hsrcReg : s.getReg src = BitVec.ofNat 64 srcBase)
    (hdstReg : s.getReg dst = BitVec.ofNat 64 dstBase)
    (hsrcNe6 : src ≠ .x6) (hdstNe6 : dst ≠ .x6)
    (hsrcOffLt : srcOff + 24 < 2048) (hdstOffLt : dstOff + 24 < 2048)
    (hsrcA : (srcBase + srcOff) % 8 = 0) (hdstA : (dstBase + dstOff) % 8 = 0)
    (hsrcOffA : srcOff % 8 = 0) (hdstOffA : dstOff % 8 = 0)
    (hsrcB : srcBase + srcOff + 32 ≤ MEMORY_BYTES)
    (hdstB : dstBase + dstOff + 32 ≤ MEMORY_BYTES)
    (hsep : srcBase + srcOff + 32 ≤ dstBase + dstOff ∨
            dstBase + dstOff + 32 ≤ srcBase + srcOff ∨
            srcBase + srcOff = dstBase + dstOff) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8)) ∧
      readDigest s' (dstBase + dstOff) = readDigest s (srcBase + srcOff) ∧
      (∀ r : Reg, r ≠ .x6 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < dstBase + dstOff ∨ dstBase + dstOff + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute image 8 s false = pure ⟨.unfinished, s', 8, 0⟩ := by
  have hex := execute_copyDigest image baseIdx src dst srcOff dstOff srcBase dstBase s false
    hslice hpc hsrcReg hdstReg hsrcNe6 hdstNe6 hsrcOffLt hdstOffLt hsrcA hdstA hsrcOffA hdstOffA
    hsrcB hdstB hsep
  refine ⟨_, rfl, ?_, ?_, ?_, hex⟩
  · have h1 := readDigest_setDigestWords_eq s (dstBase + dstOff) (readDigest s (srcBase + srcOff))
      (by unfold MEMORY_BYTES at hdstB; omega)
    have h2 : readDigest (MachineState.setPC (MachineState.setReg
        (setDigestWords s (dstBase + dstOff) (readDigest s (srcBase + srcOff)))
        .x6 (digestWord (readDigest s (srcBase + srcOff)) 3))
        (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8)))) (dstBase + dstOff) =
        readDigest (setDigestWords s (dstBase + dstOff) (readDigest s (srcBase + srcOff)))
          (dstBase + dstOff) :=
      readDigest_congr _ _ _ (fun _ _ => by simp only [MachineState.getMem, MachineState.setPC, MachineState.setReg,
        show (Reg.x6 == Reg.x0) = false by decide, ↓reduceIte])
    rw [h2, h1]
  · intro r hr
    simp only [getReg_setPC', getReg_setReg_ne' _ _ hr, setDigestWords_getReg]
  · intro w hw
    simp only [getMem_setPC', getMem_setReg']
    exact setDigestWords_getMem_out' s (dstBase + dstOff) _ w hw hdstB

/-! ## Pure Touched-Cap List & `rdxWeight` Loop Equivalences -/

/-- Partial bitmask accumulated over the first `i` entries of `posList`. -/
def maskPrefix (posList : List Index) (i : Nat) : Nat :=
  (posList.take i).foldl (fun acc p => acc ||| 2 ^ (p.val / 2 ^ 20)) 0

theorem maskPrefix_lt (posList : List Index) (i : Nat) : maskPrefix posList i < 2 ^ 16 := by
  unfold maskPrefix
  have haux : ∀ (l : List Index) (acc : Nat), acc < 2 ^ 16 →
      l.foldl (fun a p => a ||| 2 ^ (p.val / 2 ^ 20)) acc < 2 ^ 16 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons hd tl ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      have hcap : hd.val / 2 ^ 20 < 16 := by
        have h1 : hd.val < LENGTH := hd.isLt
        have hL : LENGTH = 2 ^ 24 := rfl
        omega
      have hp : 2 ^ (hd.val / 2 ^ 20) < 2 ^ 16 := Nat.pow_lt_pow_right (by omega) hcap
      exact Nat.or_lt_two_pow hacc hp
  exact haux _ 0 (by omega)

theorem maskPrefix_eq_touchedMask (positions : Positions) :
    maskPrefix (positions.sort (· ≤ ·)) positions.card = touchedMask positions := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hfold : ∀ (l : List Index) (acc : Nat),
      (l.foldl (fun a p => a ||| 2 ^ (p.val / 2 ^ 20)) acc).testBit k =
        (acc.testBit k || decide (∃ p ∈ l, p.val / 2 ^ 20 = k)) := by
    intro l
    induction l with
    | nil => intro acc; simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, decide_false, Bool.or_false]
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases h1 : hd.val / 2 ^ 20 = k
      · simp [h1, Bool.or_assoc]
      · simp [h1, Bool.or_assoc]
  have htake : (positions.sort (· ≤ ·)).take positions.card = positions.sort (· ≤ ·) := by
    rw [List.take_of_length_le]; rw [Finset.length_sort]
  rw [maskPrefix, htake, hfold, Nat.zero_testBit, Bool.false_or]
  by_cases hk : k < 16
  · have htb := testBit_touchedMask positions ⟨k, hk⟩
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at htb
    have hmem : (⟨k, hk⟩ : Fin 16) ∈ touchedCaps positions ↔
        ∃ p ∈ positions.sort (· ≤ ·), p.val / 2 ^ 20 = k := by
      rw [mem_touchedCaps_iff]
      constructor
      · rintro ⟨p, hp, hdiv⟩; exact ⟨p, (Finset.mem_sort _).mpr hp, hdiv⟩
      · rintro ⟨p, hp, hdiv⟩; exact ⟨p, (Finset.mem_sort _).mp hp, hdiv⟩
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : (⟨k, hk⟩ : Fin 16) ∈ touchedCaps positions
    · simp only [h, ↓reduceIte] at htb
      rw [htb, decide_eq_true (hmem.mp h)]; rfl
    · simp only [h, ↓reduceIte] at htb
      rw [htb, decide_eq_false (fun ex => h (hmem.mpr ex))]; rfl
  · have h1 : (touchedMask positions).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (touchedMask_lt positions) (Nat.pow_le_pow_right (by omega) (by omega)))
    have hno : ¬(∃ p ∈ positions.sort (· ≤ ·), p.val / 2 ^ 20 = k) := by
      rintro ⟨p, _, hdiv⟩
      have h1 : p.val < LENGTH := p.isLt
      have hL : LENGTH = 2 ^ 24 := rfl
      omega
    rw [h1, decide_eq_false hno]

/-- Boolean predicate for whether cap `v : Fin 16` is touched by `positions`. -/
def touchedPred (positions : Positions) (v : Fin 16) : Bool :=
  decide (∃ i ∈ positions, i.val / 2 ^ vcrBottomDepth = v.val)

/-- Abstract filtered cap list for any predicate `p : Fin 16 → Bool`. -/
def capsOf (p : Fin 16 → Bool) : List (Fin 16) :=
  (List.finRange 16).filter p

/-- Prefix of `capsOf p` with cap index strictly below `k`. -/
def capsBefore (p : Fin 16 → Bool) (k : Nat) : List (Fin 16) :=
  ((List.finRange 16).take k).filter p

theorem capsOf_touchedPred (positions : Positions) :
    capsOf (touchedPred positions) = touchedCaps positions := rfl

theorem capsOf_nodup (p : Fin 16 → Bool) : (capsOf p).Nodup :=
  (List.nodup_finRange 16).filter p

theorem capsOf_length_le (p : Fin 16 → Bool) : (capsOf p).length ≤ 16 := by
  calc (capsOf p).length ≤ (List.finRange 16).length := List.length_filter_le _ _
    _ = 16 := List.length_finRange

theorem capsBefore_zero (p : Fin 16 → Bool) : capsBefore p 0 = [] := rfl

theorem capsBefore_16 (p : Fin 16 → Bool) : capsBefore p 16 = capsOf p := by
  simp only [capsBefore, capsOf, List.take_of_length_le (show (List.finRange 16).length ≤ 16 by rw [List.length_finRange])]

theorem capsBefore_succ (p : Fin 16 → Bool) (cap : Nat) (hcap : cap < 16) :
    capsBefore p (cap + 1) =
      if p ⟨cap, hcap⟩ then capsBefore p cap ++ [⟨cap, hcap⟩] else capsBefore p cap := by
  unfold capsBefore
  have htk : (List.finRange 16).take (cap + 1) = (List.finRange 16).take cap ++ [⟨cap, hcap⟩] := by
    rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; omega)]
    simp [List.getElem_finRange]
  rw [htk, List.filter_append]
  cases hp : p ⟨cap, hcap⟩ <;> simp [hp]

theorem capsBefore_length_succ (p : Fin 16 → Bool) (cap : Nat) (hcap : cap < 16) :
    (capsBefore p (cap + 1)).length =
      (capsBefore p cap).length + if p ⟨cap, hcap⟩ then 1 else 0 := by
  rw [capsBefore_succ p cap hcap]
  cases p ⟨cap, hcap⟩ <;> simp

theorem capsBefore_prefix (p : Fin 16 → Bool) (k : Nat) : capsBefore p k <+: capsOf p := by
  unfold capsBefore capsOf
  have hsplit : List.finRange 16 = (List.finRange 16).take k ++ (List.finRange 16).drop k :=
    (List.take_append_drop _ _).symm
  conv_rhs => rw [hsplit, List.filter_append]
  exact List.prefix_append _ _

theorem capsBefore_length_le (p : Fin 16 → Bool) (k : Nat) :
    (capsBefore p k).length ≤ (capsOf p).length :=
  (capsBefore_prefix p k).length_le

theorem capsOf_get_at_before (p : Fin 16 → Bool) (cap : Nat) (hcap : cap < 16)
    (hp : p ⟨cap, hcap⟩ = true)
    (hk : (capsBefore p cap).length < (capsOf p).length) :
    (capsOf p).get ⟨(capsBefore p cap).length, hk⟩ = ⟨cap, hcap⟩ := by
  rcases capsBefore_prefix p (cap + 1) with ⟨suf, hsuf⟩
  have hlen1 : (capsBefore p cap).length < (capsBefore p (cap + 1)).length := by
    rw [capsBefore_length_succ p cap hcap, hp]; simp
  have h1 : (capsBefore p (cap + 1) ++ suf)[(capsBefore p cap).length]'(by rw [hsuf]; exact hk) =
      (capsBefore p (cap + 1))[(capsBefore p cap).length]'hlen1 :=
    List.getElem_append_left hlen1
  have h2 : (capsBefore p (cap + 1))[(capsBefore p cap).length]'hlen1 = ⟨cap, hcap⟩ := by
    have hs := capsBefore_succ p cap hcap
    rw [hp] at hs; simp only [↓reduceIte] at hs
    have h3 : (capsBefore p cap ++ [⟨cap, hcap⟩])[(capsBefore p cap).length]'(by simp) = ⟨cap, hcap⟩ := by
      rw [List.getElem_append_right (le_refl _)]; simp
    simpa [hs] using h3
  rw [List.get_eq_getElem]
  have h4 : (capsOf p)[(capsBefore p cap).length]'hk =
      (capsBefore p (cap + 1) ++ suf)[(capsBefore p cap).length]'(by rw [hsuf]; exact hk) := by
    simp [hsuf]
  rw [h4, h1, h2]

theorem testBit_touchedMask_pred (positions : Positions) (v : Fin 16) :
    (touchedMask positions / 2 ^ v.val) &&& 1 = if touchedPred positions v then 1 else 0 := by
  have h := testBit_touchedMask positions v
  rw [Nat.shiftRight_eq_div_pow] at h
  rw [h]
  have hm : v ∈ touchedCaps positions ↔ touchedPred positions v = true := by
    simp [touchedCaps, touchedPred]
  cases hp : touchedPred positions v
  · have hnot : v ∉ touchedCaps positions := fun hmem => by rw [hm.mp hmem] at hp; cases hp
    simp [hnot]
  · simp [hm.mpr hp]

private theorem rdxWeight_eq_zero_of_not_mem (claims : List (Fin 16 × GF256)) (gamma : GF256)
    (b : Fin 16) (hnot : b ∉ claims.map Prod.fst) :
    rdxWeight claims gamma b = 0 := by
  induction claims with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨idx, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    unfold rdxWeight
    rw [if_neg hnot.1, ih hnot.2, mul_zero, add_zero]

private theorem rdxWeight_eq_pow_of_nodup (claims : List (Fin 16 × GF256)) (gamma : GF256)
    (hnodup : (claims.map Prod.fst).Nodup) (k : Nat) (hk : k < claims.length) :
    rdxWeight claims gamma (claims.get ⟨k, hk⟩).1 = gamma ^ k := by
  induction claims generalizing k with
  | nil => cases hk
  | cons hd tl ih =>
    rcases hd with ⟨idx, v⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    cases k with
    | zero =>
      simp only [List.get_eq_getElem, List.getElem_cons_zero, pow_zero]
      unfold rdxWeight
      rw [if_pos rfl, rdxWeight_eq_zero_of_not_mem tl gamma idx hnodup.1, mul_zero, add_zero]
    | succ k' =>
      have hk' : k' < tl.length := by simp only [List.length_cons] at hk; omega
      have hne : (tl.get ⟨k', hk'⟩).1 ≠ idx := by
        intro heq
        apply hnodup.1
        rw [← heq]
        exact List.mem_map.mpr ⟨tl.get ⟨k', hk'⟩, List.get_mem _ _, rfl⟩
      simp only [List.get_eq_getElem, List.getElem_cons_succ] at hne ⊢
      unfold rdxWeight
      rw [if_neg hne, zero_add]
      have hrec := ih hnodup.2 k' hk'
      simp only [List.get_eq_getElem] at hrec
      rw [hrec, pow_succ']

theorem rdxWeight_eq_capsBefore (p : Fin 16 → Bool) (vals : List GF256)
    (hlen : vals.length = (capsOf p).length) (gamma : GF256) (b : Fin 16) :
    rdxWeight ((capsOf p).zip vals) gamma b =
      if p b then gamma ^ (capsBefore p b.val).length else 0 := by
  have hmap : ((capsOf p).zip vals).map Prod.fst = capsOf p := by
    rw [List.map_fst_zip (by omega)]
  cases hp : p b
  · rw [if_neg (by simp)]
    apply rdxWeight_eq_zero_of_not_mem
    rw [hmap, capsOf, List.mem_filter]
    intro h; rw [hp] at h; cases h.2
  · rw [if_pos rfl]
    have hlt : (capsBefore p b.val).length < (capsOf p).length := by
      have h1 : (capsBefore p b.val).length < (capsBefore p (b.val + 1)).length := by
        rw [capsBefore_length_succ p b.val b.isLt, show (⟨b.val, b.isLt⟩ : Fin 16) = b from rfl, hp]
        simp
      exact lt_of_lt_of_le h1 (capsBefore_length_le p (b.val + 1))
    have hzip_len : ((capsOf p).zip vals).length = (capsOf p).length := by
      rw [List.length_zip, hlen, min_self]
    have hk : (capsBefore p b.val).length < ((capsOf p).zip vals).length := by omega
    have hget : (((capsOf p).zip vals).get ⟨(capsBefore p b.val).length, hk⟩).1 = b := by
      simp only [List.get_eq_getElem, List.getElem_zip]
      have h2 := capsOf_get_at_before p b.val b.isLt hp hlt
      simpa only [List.get_eq_getElem] using h2
    have hnd : (((capsOf p).zip vals).map Prod.fst).Nodup := by
      rw [hmap]; exact capsOf_nodup p
    have hpow := rdxWeight_eq_pow_of_nodup ((capsOf p).zip vals) gamma hnd
      (capsBefore p b.val).length hk
    rwa [hget] at hpow

/-! ## Exact Step / Cycle / Call Counts for Mode 1 Setup (`47 → 255`) -/

def om1MaskSteps (qLen : Nat) : Nat := 9 * qLen + 3
def om1CapsSteps (t : Nat) : Nat := 261 + 10 * t
def om1EncodeTreeSteps : Nat := bfEncode0StepCount + cosetTreeStepCount 32 + 26
def om1EncodeTreeCycles : Nat := bfEncode0StepCount + cosetTreeCycleCount 32 + 26
def om1FsSteps (t : Nat) : Nat := 162 + 32 * t
def om1FsCycles (t : Nat) : Nat := 161 + COMPRESSION_CYCLES + (31 + COMPRESSION_CYCLES) * t
def om1W0InitSteps (t : Nat) : Nat := 141 + (14 + gfMulStepCount) * t

def om1SetupSteps (qLen t : Nat) : Nat :=
  om1MaskSteps qLen + om1CapsSteps t + om1EncodeTreeSteps + om1FsSteps t + om1W0InitSteps t

def om1SetupCycles (qLen t : Nat) : Nat :=
  om1MaskSteps qLen + om1CapsSteps t + om1EncodeTreeCycles + om1FsCycles t + om1W0InitSteps t

def om1SetupCalls (t : Nat) : Nat := 64 + t

end CommitGolfCandidate.Rv64Helpers
