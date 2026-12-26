import CommitGolfCandidate.Rv64Slice

/-! # Word-Level Digest Memory & RV64IM Macro Refinement

Establishes:
1. Exact word-level semantics of `readBuffer` (32 B / 64 B) and `writeBits` (256-bit
   compression reply = `setDigestWords`), eliminating all byte-level reasoning from
   subroutine and program proofs.
2. Exact execution lemmas for the core RV64IM macros in `Programs.lean`:
   `copyDigest`, `xorDigest`, and `compressScratch`. -/

namespace CommitGolfCandidate.Rv64Macros

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice

/-! ## 1. `readDigest`, `readBuffer` (32 B / 64 B), and `writeBits` (256-bit) -/

/-- Read four consecutive 64-bit little-endian words as a 256-bit `Digest`. -/
def readDigest (state : MachineState) (addr : Nat) : Digest :=
  wordsToDigest
    (state.getMem (BitVec.ofNat 64 addr))
    (state.getMem (BitVec.ofNat 64 (addr + 8)))
    (state.getMem (BitVec.ofNat 64 (addr + 16)))
    (state.getMem (BitVec.ofNat 64 (addr + 24)))

theorem readDigest_setDigestWords_eq (state : MachineState) (addr : Nat) (d : Digest)
    (hbound : addr + 32 ≤ 2 ^ 64) :
    readDigest (setDigestWords state addr d) addr = d := by
  unfold readDigest
  have h0 := setDigestWords_getMem_eq state addr d hbound 0 (by omega)
  have h1 := setDigestWords_getMem_eq state addr d hbound 1 (by omega)
  have h2 := setDigestWords_getMem_eq state addr d hbound 2 (by omega)
  have h3 := setDigestWords_getMem_eq state addr d hbound 3 (by omega)
  simp only [Nat.reduceMul, Nat.add_zero] at h0 h1 h2 h3
  rw [h0, h1, h2, h3, wordsToDigest_digestWord]

theorem readDigest_setDigestWords_disjoint (state : MachineState) (dst src : Nat) (d : Digest)
    (hsrcB : src + 32 ≤ 2 ^ 64) (hdstB : dst + 32 ≤ 2 ^ 64)
    (hdisj : src + 32 ≤ dst ∨ dst + 32 ≤ src) :
    readDigest (setDigestWords state dst d) src = readDigest state src := by
  unfold readDigest
  have hne : ∀ a b : Nat, a < 4 → b < 4 →
      BitVec.ofNat 64 (src + 8 * a) ≠ BitVec.ofNat 64 (dst + 8 * b) := by
    intro a b ha hb h
    have hn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : src + 8 * a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : dst + 8 * b < 2 ^ 64)] at hn
    omega
  rw [setDigestWords_getMem_outside _ _ _ _ (fun j hj => by simpa using hne 0 j (by omega) hj),
      setDigestWords_getMem_outside _ _ _ _ (fun j hj => by simpa using hne 1 j (by omega) hj),
      setDigestWords_getMem_outside _ _ _ _ (fun j hj => by simpa using hne 2 j (by omega) hj),
      setDigestWords_getMem_outside _ _ _ _ (fun j hj => by simpa using hne 3 j (by omega) hj)]

theorem readDigest_congr (s1 s2 : MachineState) (addr : Nat)
    (h : ∀ j < 4, s1.getMem (BitVec.ofNat 64 (addr + 8 * j)) =
      s2.getMem (BitVec.ofNat 64 (addr + 8 * j))) :
    readDigest s1 addr = readDigest s2 addr := by
  unfold readDigest
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [Nat.reduceMul, Nat.add_zero] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]

theorem digestWord_readDigest (state : MachineState) (addr j : Nat) (hj : j < 4) :
    digestWord (readDigest state addr) j = state.getMem (BitVec.ofNat 64 (addr + 8 * j)) := by
  unfold readDigest
  have ⟨h0, h1, h2, h3⟩ := digestWord_wordsToDigest
    (state.getMem (BitVec.ofNat 64 addr))
    (state.getMem (BitVec.ofNat 64 (addr + 8)))
    (state.getMem (BitVec.ofNat 64 (addr + 16)))
    (state.getMem (BitVec.ofNat 64 (addr + 24)))
  interval_cases j
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3

-- Byte ↔ Word alignment lemmas (self-contained)

private theorem digits_nat (value count : Nat) :
    (∑ i ∈ Finset.range count, (value / 2 ^ (8 * i) % 256) * 2 ^ (8 * i)) =
      value % 2 ^ (8 * count) := by
  induction count with
  | zero => simp [Nat.mod_one]
  | succ count ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Nat.pow_add, Nat.mod_mul]
    simp only [Nat.reducePow, Nat.mul_comm]

private theorem digits_word (word : Word) :
    (∑ i ∈ Finset.range 8, (word.toNat / 2 ^ (8 * i) % 256) * 2 ^ (8 * i)) = word.toNat := by
  rw [digits_nat, Nat.mod_eq_of_lt word.isLt]

private theorem offset_mod (address : Word) : byteOffset address = address.toNat % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and]
  change address.toNat &&& (2 ^ 3 - 1) = address.toNat % 2 ^ 3
  exact Nat.and_two_pow_sub_one_eq_mod _ _

private theorem address_decomposition (address : Word) :
    alignToDword address + BitVec.ofNat 64 (byteOffset address) = address := by
  unfold alignToDword byteOffset
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have disjoint : (address &&& ~~~7#64) &&& (address &&& 7#64) = 0 := by
    ext i; simp only [BitVec.getElem_and, BitVec.getElem_not]; cases (7#64)[i] <;> simp
  have combined : (address &&& ~~~7#64) ||| (address &&& 7#64) = address := by
    ext i; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]; cases (7#64)[i] <;> simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ disjoint, combined]

private theorem alignToDword_add_byte (base i : Nat) (hi : i < 8) :
    alignToDword (BitVec.ofNat 64 (8 * base + i)) = BitVec.ofNat 64 (8 * base) ∧
    byteOffset (BitVec.ofNat 64 (8 * base + i)) = i := by
  have hoff : byteOffset (BitVec.ofNat 64 (8 * base + i)) = i := by
    rw [offset_mod, BitVec.toNat_ofNat]; omega
  refine ⟨?_, hoff⟩
  have hparts := address_decomposition (BitVec.ofNat 64 (8 * base + i))
  rw [hoff] at hparts
  have hjoin : BitVec.ofNat 64 (8 * base) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 * base + i) := by
    rw [← BitVec.ofNat_add]
  have hcancel := congrArg (fun v : Word => v - BitVec.ofNat 64 i) (hparts.trans hjoin.symm)
  simpa only [BitVec.add_sub_cancel] using hcancel

private theorem append_nat {highWidth lowWidth : Nat}
    (high : BitVec highWidth) (low : BitVec lowWidth) :
    (high ++ low).toNat = high.toNat * 2 ^ lowWidth + low.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]

private def readNat (state : MachineState) (addr count : Nat) : Nat :=
  ∑ i ∈ Finset.range count, (state.getByte (BitVec.ofNat 64 (addr + i))).toNat * 2 ^ (8 * i)

private theorem readNat_add (state : MachineState) (addr left right : Nat) :
    readNat state addr (left + right) =
      readNat state addr left + 2 ^ (8 * left) * readNat state (addr + left) right := by
  unfold readNat
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.mul_add, Nat.pow_add, Nat.add_assoc]; ring

private theorem readNat_bound (state : MachineState) (addr count : Nat) :
    readNat state addr count < 2 ^ (8 * count) := by
  induction count with
  | zero => simp [readNat]
  | succ count ih =>
    have hb := (state.getByte (BitVec.ofNat 64 (addr + count))).isLt
    have ht := Nat.mul_le_mul_right (2 ^ (8 * count))
      (show (state.getByte (BitVec.ofNat 64 (addr + count))).toNat ≤ 255 by omega)
    rw [readNat, Finset.sum_range_succ]
    change readNat state addr count + _ < _
    rw [Nat.mul_succ, Nat.pow_add]
    norm_num only [Nat.reducePow]
    omega

private theorem readNat_word (state : MachineState) (addr : Nat) (halign : addr % 8 = 0) :
    readNat state addr 8 = (state.getMem (BitVec.ofNat 64 addr)).toNat := by
  obtain ⟨base, rfl⟩ : ∃ base, addr = 8 * base := ⟨addr / 8, by omega⟩
  unfold readNat
  calc
    _ = ∑ i ∈ Finset.range 8,
          ((state.getMem (BitVec.ofNat 64 (8 * base))).toNat / 2 ^ (8 * i) % 256) * 2 ^ (8 * i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi8 := Finset.mem_range.mp hi
      have ⟨hal, hbo⟩ := alignToDword_add_byte base i hi8
      simp only [MachineState.getByte, hal, hbo, extractByte, BitVec.truncate,
        BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.reducePow]
      rw [Nat.mul_comm i 8]
    _ = _ := digits_word _

theorem readBuffer_32_eq_readDigest (state : MachineState) (addr : Nat) (halign : addr % 8 = 0) :
    readBuffer state addr 32 = readDigest state addr := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 256 (readNat state addr 32)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (readNat_bound state addr 32)]
  rw [readNat_add state addr 24 8, readNat_add state addr 16 8, readNat_add state addr 8 8]
  rw [readNat_word state addr halign,
      readNat_word state (addr + 8) (by omega),
      readNat_word state (addr + 16) (by omega),
      readNat_word state (addr + 24) (by omega)]
  unfold readDigest wordsToDigest
  simp only [append_nat]
  norm_num; ring

set_option exponentiation.threshold 512 in
theorem readBuffer_64_eq_readDigest (state : MachineState) (addr : Nat) (halign : addr % 8 = 0) :
    readBuffer state addr 64 = readDigest state (addr + 32) ++ readDigest state addr := by
  rw [← readBuffer_32_eq_readDigest state (addr + 32) (by omega),
      ← readBuffer_32_eq_readDigest state addr halign]
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 512 (readNat state addr 64)).toNat =
    ((BitVec.ofNat 256 (readNat state (addr + 32) 32)) ++
     (BitVec.ofNat 256 (readNat state addr 32))).toNat
  rw [append_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (readNat_bound state addr 64),
      Nat.mod_eq_of_lt (readNat_bound state (addr + 32) 32),
      Nat.mod_eq_of_lt (readNat_bound state addr 32),
      readNat_add state addr 32 32]
  ring

private theorem getLsbD_255_64 (m : Nat) :
    (255#64 : BitVec 64).getLsbD m = decide (m < 8) := by
  by_cases h8 : m < 8
  · interval_cases m <;> rfl
  · change (BitVec.ofNat 64 255).getLsbD m = decide (m < 8)
    rw [BitVec.getLsbD_ofNat, decide_eq_false h8]
    by_cases h64 : m < 64
    · simp only [h64, decide_true, Bool.true_and]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    · simp [h64]

private theorem replaceByte_getLsbD (old : Word) (k : Nat) (b : Byte) (i : Nat)
    (hk : k < 8) (hi : i < 64) :
    (replaceByte old k b).getLsbD i =
      if 8 * k ≤ i ∧ i < 8 * k + 8 then b.getLsbD (i - 8 * k) else old.getLsbD i := by
  unfold replaceByte
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, getLsbD_255_64]
  by_cases hin : 8 * k ≤ i ∧ i < 8 * k + 8
  · rw [show k * 8 = 8 * k by omega]
    have hlt1 : ¬(i < 8 * k) := by omega
    have hlt2 : i - 8 * k < 8 := by omega
    have hlt3 : i - 8 * k < 64 := by omega
    simp [hin, hlt1, hlt2, hlt3, getLsbD_255_64]
  · simp only [hin, ↓reduceIte]
    by_cases hlt : i < k * 8
    · simp [hlt]
    · have hge : ¬(i - k * 8 < 8) := by omega
      have hgeB : b.getLsbD (i - k * 8) = false := BitVec.getLsbD_of_ge b (i - k * 8) (by omega)
      simp [hlt, hge, hgeB]

private theorem replaceByte_all8 (old w : Word) :
    replaceByte (replaceByte (replaceByte (replaceByte
      (replaceByte (replaceByte (replaceByte (replaceByte old
        0 (BitVec.ofNat 8 (w.toNat / 2 ^ 0)))
        1 (BitVec.ofNat 8 (w.toNat / 2 ^ 8)))
        2 (BitVec.ofNat 8 (w.toNat / 2 ^ 16)))
        3 (BitVec.ofNat 8 (w.toNat / 2 ^ 24)))
        4 (BitVec.ofNat 8 (w.toNat / 2 ^ 32)))
        5 (BitVec.ofNat 8 (w.toNat / 2 ^ 40)))
        6 (BitVec.ofNat 8 (w.toNat / 2 ^ 48)))
        7 (BitVec.ofNat 8 (w.toNat / 2 ^ 56)) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbyte : ∀ (k : Nat), k < 8 → 8 * k ≤ i → i < 8 * k + 8 →
      (BitVec.ofNat 8 (w.toNat / 2 ^ (8 * k))).getLsbD (i - 8 * k) = w.getLsbD i := by
    intro k hk hlo hhi
    rw [BitVec.getLsbD_ofNat, decide_eq_true (by omega), Bool.true_and,
        Nat.testBit_div_two_pow, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    congr 1; omega
  repeat rw [replaceByte_getLsbD _ _ _ i (by omega) hi]
  by_cases h7 : 56 ≤ i
  · rw [if_pos (by omega)]; exact hbyte 7 (by omega) (by omega) (by omega)
  · rw [if_neg (by omega)]
    by_cases h6 : 48 ≤ i
    · rw [if_pos (by omega)]; exact hbyte 6 (by omega) (by omega) (by omega)
    · rw [if_neg (by omega)]
      by_cases h5 : 40 ≤ i
      · rw [if_pos (by omega)]; exact hbyte 5 (by omega) (by omega) (by omega)
      · rw [if_neg (by omega)]
        by_cases h4 : 32 ≤ i
        · rw [if_pos (by omega)]; exact hbyte 4 (by omega) (by omega) (by omega)
        · rw [if_neg (by omega)]
          by_cases h3 : 24 ≤ i
          · rw [if_pos (by omega)]; exact hbyte 3 (by omega) (by omega) (by omega)
          · rw [if_neg (by omega)]
            by_cases h2 : 16 ≤ i
            · rw [if_pos (by omega)]; exact hbyte 2 (by omega) (by omega) (by omega)
            · rw [if_neg (by omega)]
              by_cases h1 : 8 ≤ i
              · rw [if_pos (by omega)]; exact hbyte 1 (by omega) (by omega) (by omega)
              · rw [if_neg (by omega), if_pos (by omega)]
                exact hbyte 0 (by omega) (by omega) (by omega)

private theorem setByte_8_eq_setMem (state : MachineState) (base : Nat) (w : Word) :
    let s0 := state.setByte (BitVec.ofNat 64 (8 * base)) (BitVec.ofNat 8 (w.toNat / 2 ^ 0))
    let s1 := s0.setByte (BitVec.ofNat 64 (8 * base + 1)) (BitVec.ofNat 8 (w.toNat / 2 ^ 8))
    let s2 := s1.setByte (BitVec.ofNat 64 (8 * base + 2)) (BitVec.ofNat 8 (w.toNat / 2 ^ 16))
    let s3 := s2.setByte (BitVec.ofNat 64 (8 * base + 3)) (BitVec.ofNat 8 (w.toNat / 2 ^ 24))
    let s4 := s3.setByte (BitVec.ofNat 64 (8 * base + 4)) (BitVec.ofNat 8 (w.toNat / 2 ^ 32))
    let s5 := s4.setByte (BitVec.ofNat 64 (8 * base + 5)) (BitVec.ofNat 8 (w.toNat / 2 ^ 40))
    let s6 := s5.setByte (BitVec.ofNat 64 (8 * base + 6)) (BitVec.ofNat 8 (w.toNat / 2 ^ 48))
    let s7 := s6.setByte (BitVec.ofNat 64 (8 * base + 7)) (BitVec.ofNat 8 (w.toNat / 2 ^ 56))
    s7 = state.setMem (BitVec.ofNat 64 (8 * base)) w := by
  have h0 := alignToDword_add_byte base 0 (by omega)
  have h1 := alignToDword_add_byte base 1 (by omega)
  have h2 := alignToDword_add_byte base 2 (by omega)
  have h3 := alignToDword_add_byte base 3 (by omega)
  have h4 := alignToDword_add_byte base 4 (by omega)
  have h5 := alignToDword_add_byte base 5 (by omega)
  have h6 := alignToDword_add_byte base 6 (by omega)
  have h7 := alignToDword_add_byte base 7 (by omega)
  simp only [Nat.add_zero] at h0
  dsimp only
  simp only [MachineState.setByte, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
    h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, MachineState.getMem_setMem_eq]
  cases state
  simp only [MachineState.setMem, MachineState.mk.injEq, true_and, and_true]
  funext q
  by_cases hq : q = BitVec.ofNat 64 (8 * base)
  · subst hq
    simp only [beq_self_eq_true, ↓reduceIte]
    exact replaceByte_all8 _ w
  · simp [hq]

private theorem digest_byte_eq_word_byte (d : Digest) (w j : Nat) (hw : w < 4) (hj : j < 8) :
    BitVec.ofNat 8 (d.toNat / 2 ^ (8 * (8 * w + j))) =
      BitVec.ofNat 8 ((digestWord d w).toNat / 2 ^ (8 * j)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  unfold digestWord
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and, Bool.true_and,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  have h1 : (d.extractLsb' (64 * w) 64).toNat.testBit (b + 8 * j) =
      (d.extractLsb' (64 * w) 64).getLsbD (b + 8 * j) := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
  rw [h1, BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and,
      BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
  congr 1; omega

/-- A 256-bit compression `writeBits` at an 8-byte-aligned address `dst` is literally
`setDigestWords state dst d` with `pc := state.pc + 4`! -/
theorem writeBits_256_eq_setDigestWords (state : MachineState) (dst : Nat) (d : Digest)
    (halign : dst % 8 = 0) :
    writeBits state (BitVec.ofNat 64 dst) d =
      (setDigestWords state dst d).setPC (state.pc + 4) := by
  obtain ⟨base, rfl⟩ : ∃ base, dst = 8 * base := ⟨dst / 8, by omega⟩
  unfold writeBits
  have hlen : (256 + 7) / 8 = 32 := rfl
  rw [hlen]
  have hadd : ∀ i : Nat, BitVec.ofNat 64 (8 * base) + BitVec.ofNat 64 i =
      BitVec.ofNat 64 (8 * base + i) := fun i => (BitVec.ofNat_add _ _).symm
  have hrange : List.range 32 =
      [0,1,2,3,4,5,6,7, 8,9,10,11,12,13,14,15, 16,17,18,19,20,21,22,23, 24,25,26,27,28,29,30,31] := rfl
  rw [hrange]
  simp only [List.foldl_cons, List.foldl_nil, hadd, Nat.add_zero]
  have hbyte : ∀ (w j : Nat) (_hw : w < 4) (_hj : j < 8),
      BitVec.ofNat 8 (d.toNat / 2 ^ (8 * (8 * w + j))) =
        BitVec.ofNat 8 ((digestWord d w).toNat / 2 ^ (8 * j)) :=
    fun w j hw hj => digest_byte_eq_word_byte d w j hw hj
  simp only [
    hbyte 0 0 (by omega) (by omega), hbyte 0 1 (by omega) (by omega),
    hbyte 0 2 (by omega) (by omega), hbyte 0 3 (by omega) (by omega),
    hbyte 0 4 (by omega) (by omega), hbyte 0 5 (by omega) (by omega),
    hbyte 0 6 (by omega) (by omega), hbyte 0 7 (by omega) (by omega),
    hbyte 1 0 (by omega) (by omega), hbyte 1 1 (by omega) (by omega),
    hbyte 1 2 (by omega) (by omega), hbyte 1 3 (by omega) (by omega),
    hbyte 1 4 (by omega) (by omega), hbyte 1 5 (by omega) (by omega),
    hbyte 1 6 (by omega) (by omega), hbyte 1 7 (by omega) (by omega),
    hbyte 2 0 (by omega) (by omega), hbyte 2 1 (by omega) (by omega),
    hbyte 2 2 (by omega) (by omega), hbyte 2 3 (by omega) (by omega),
    hbyte 2 4 (by omega) (by omega), hbyte 2 5 (by omega) (by omega),
    hbyte 2 6 (by omega) (by omega), hbyte 2 7 (by omega) (by omega),
    hbyte 3 0 (by omega) (by omega), hbyte 3 1 (by omega) (by omega),
    hbyte 3 2 (by omega) (by omega), hbyte 3 3 (by omega) (by omega),
    hbyte 3 4 (by omega) (by omega), hbyte 3 5 (by omega) (by omega),
    hbyte 3 6 (by omega) (by omega), hbyte 3 7 (by omega) (by omega)]
  have g0 := setByte_8_eq_setMem state base (digestWord d 0)
  have g1 := setByte_8_eq_setMem (state.setMem (BitVec.ofNat 64 (8 * base)) (digestWord d 0))
    (base + 1) (digestWord d 1)
  have g2 := setByte_8_eq_setMem
    ((state.setMem (BitVec.ofNat 64 (8 * base)) (digestWord d 0)).setMem
      (BitVec.ofNat 64 (8 * base + 8)) (digestWord d 1))
    (base + 2) (digestWord d 2)
  have g3 := setByte_8_eq_setMem
    (((state.setMem (BitVec.ofNat 64 (8 * base)) (digestWord d 0)).setMem
      (BitVec.ofNat 64 (8 * base + 8)) (digestWord d 1)).setMem
      (BitVec.ofNat 64 (8 * base + 16)) (digestWord d 2))
    (base + 3) (digestWord d 3)
  simp only [Nat.mul_add, Nat.add_assoc] at g1 g2 g3
  rw [g0, g1, g2, g3]
  rfl

/-! ## 2. Exact Execution Lemmas for Core Macros -/

theorem signExtend12_ofNat_lt (n : Nat) (hn : n < 2048) :
    signExtend12 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  unfold signExtend12
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  by_cases h12 : i < 12
  · simp only [h12, ↓reduceIte, BitVec.getLsbD_ofNat, decide_true, Bool.true_and, hi]
  · simp only [h12, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat,
      show (11 : Nat) < 12 by decide, decide_true, Bool.true_and]
    rw [Nat.testBit_lt_two_pow (by omega : n < 2 ^ 11),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : n < 2 ^ 12)
          (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [hi]

@[simp] theorem pc_add_four_bv (a : Nat) :
    BitVec.ofNat 64 (0x1000 + 4 * a) + 4#64 = BitVec.ofNat 64 (0x1000 + 4 * (a + 1)) :=
  pc_add_four a
@[simp] theorem getReg_x0' (s : MachineState) : s.getReg .x0 = 0#64 := rfl

@[simp] theorem setPC_pc' (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
@[simp] theorem setReg_pc' (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).pc = s.pc := by cases r <;> rfl
@[simp] theorem setMem_pc' (s : MachineState) (a v : Word) : (s.setMem a v).pc = s.pc := rfl
@[simp] theorem getReg_setPC' (s : MachineState) (p : Word) (r : Reg) : (s.setPC p).getReg r = s.getReg r := by cases r <;> rfl
@[simp] theorem getReg_setMem' (s : MachineState) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := by cases r <;> rfl
@[simp] theorem getMem_setPC' (s : MachineState) (p q : Word) : (s.setPC p).getMem q = s.getMem q := rfl
@[simp] theorem getMem_setReg' (s : MachineState) (r : Reg) (v q : Word) : (s.setReg r v).getMem q = s.getMem q := by cases r <;> rfl
@[simp] theorem getReg_setReg_ne' (s : MachineState) {r1 r2 : Reg} (v : Word) (hne : r1 ≠ r2) :
    (s.setReg r2 v).getReg r1 = s.getReg r1 := by
  cases r1 <;> cases r2 <;> simp_all [MachineState.getReg, MachineState.setReg]
@[simp] theorem getReg_setReg_eq' (s : MachineState) {r : Reg} (v : Word) (hne : r ≠ .x0) :
    (s.setReg r v).getReg r = v := by
  cases r <;> simp_all [MachineState.getReg, MachineState.setReg]

theorem add_ofNat_eq (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem ld_sd_memValid (base off : Nat) (halign : base % 8 = 0) (hoffA : off % 8 = 0)
    (hoffLt : off < 2048) (hbound : base + off + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 base + signExtend12 (BitVec.ofNat 12 off)) 8 = true := by
  have hlt64 : base + off < 2 ^ 64 := by unfold MEMORY_BYTES at hbound; omega
  rw [signExtend12_ofNat_lt off hoffLt, add_ofNat_eq]
  apply accessValid_eight
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact hbound

/-- Execute one word copy `[LD x6 src srcOff, SD dst x6 dstOff]` (2 cycles). -/
theorem execute_copyWord (image : Image) (baseIdx : Nat)
    (src dst : Reg) (srcOff dstOff srcBase dstBase : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx
      [.LD .x6 src (BitVec.ofNat 12 srcOff), .SD dst .x6 (BitVec.ofNat 12 dstOff)])
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hsrcReg : state.getReg src = BitVec.ofNat 64 srcBase)
    (hdstReg : state.getReg dst = BitVec.ofNat 64 dstBase)
    (hdstNe6 : dst ≠ .x6)
    (hsrcOffLt : srcOff < 2048) (hdstOffLt : dstOff < 2048)
    (hsrcBaseA : srcBase % 8 = 0) (hdstBaseA : dstBase % 8 = 0)
    (hsrcOffA : srcOff % 8 = 0) (hdstOffA : dstOff % 8 = 0)
    (hsrcB : srcBase + srcOff + 8 ≤ MEMORY_BYTES)
    (hdstB : dstBase + dstOff + 8 ≤ MEMORY_BYTES) :
    execute image 2 state allowCoins =
      pure ⟨.unfinished,
        MachineState.setPC
          (MachineState.setReg
            (state.setMem (BitVec.ofNat 64 (dstBase + dstOff))
              (state.getMem (BitVec.ofNat 64 (srcBase + srcOff))))
            .x6 (state.getMem (BitVec.ofNat 64 (srcBase + srcOff))))
          (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 2))),
        2, 0⟩ := by
  have hf0 : fetch image state = some (.base (.LD .x6 src (BitVec.ofNat 12 srcOff))) := by
    simpa using fetch_of_hasSlice hslice state 0 (by simp) (by simpa using hpc)
  have hm0 : memoryArgumentsValid state (.LD .x6 src (BitVec.ofNat 12 srcOff)) = true := by
    simp only [memoryArgumentsValid, memAccess, hsrcReg]
    exact ld_sd_memValid srcBase srcOff hsrcBaseA hsrcOffA hsrcOffLt hsrcB
  have hs0 := execute_step_base image state allowCoins _ hf0 rfl hm0
  let s1 := execInstrBr state (.LD .x6 src (BitVec.ofNat 12 srcOff))
  have hs1PC : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 1)) := by
    simp [s1, execInstrBr, hpc, pc_add_four]
  have hs1Dst : s1.getReg dst = BitVec.ofNat 64 dstBase := by
    simp [s1, execInstrBr, hdstNe6, hdstReg]
  have hf1 : fetch image s1 = some (.base (.SD dst .x6 (BitVec.ofNat 12 dstOff))) := by
    simpa using fetch_of_hasSlice hslice s1 1 (by simp) hs1PC
  have hm1 : memoryArgumentsValid s1 (.SD dst .x6 (BitVec.ofNat 12 dstOff)) = true := by
    simp only [memoryArgumentsValid, memAccess, hs1Dst]
    exact ld_sd_memValid dstBase dstOff hdstBaseA hdstOffA hdstOffLt hdstB
  have hs1 := execute_step_base image s1 allowCoins _ hf1 rfl hm1
  rw [show (2 : Nat) = 1 + 1 from rfl, execute_compose_pure hs0, hs1, pure_bind]
  simp only [instructionCycles, Execution.charge, Nat.add_zero]
  congr 2
  dsimp only [s1, execInstrBr]
  rw [hsrcReg, signExtend12_ofNat_lt srcOff hsrcOffLt, add_ofNat_eq, hpc, pc_add_four]
  simp only [getReg_setPC', getReg_setReg_ne' _ _ hdstNe6,
    getReg_setReg_eq' _ _ (by decide : Reg.x6 ≠ Reg.x0), hdstReg,
    signExtend12_ofNat_lt dstOff hdstOffLt, add_ofNat_eq, pc_add_four]
  cases state
  simp only [MachineState.setMem, MachineState.setReg, MachineState.setPC, MachineState.mk.injEq,
    true_and, and_true, pc_add_four]

/-- Decoded instruction list of `copyDigest src dst srcOff dstOff` (8 instructions). -/
def copyDigestInstrs (src dst : Reg) (srcOff dstOff : Nat) : List Instr :=
  [.LD .x6 src (BitVec.ofNat 12 srcOff),        .SD dst .x6 (BitVec.ofNat 12 dstOff),
   .LD .x6 src (BitVec.ofNat 12 (srcOff + 8)),  .SD dst .x6 (BitVec.ofNat 12 (dstOff + 8)),
   .LD .x6 src (BitVec.ofNat 12 (srcOff + 16)), .SD dst .x6 (BitVec.ofNat 12 (dstOff + 16)),
   .LD .x6 src (BitVec.ofNat 12 (srcOff + 24)), .SD dst .x6 (BitVec.ofNat 12 (dstOff + 24))]

/-- Execute `copyDigest` (8 cycles, 0 oracle calls). -/
theorem execute_copyDigest (image : Image) (baseIdx : Nat)
    (src dst : Reg) (srcOff dstOff srcBase dstBase : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx (copyDigestInstrs src dst srcOff dstOff))
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hsrcReg : state.getReg src = BitVec.ofNat 64 srcBase)
    (hdstReg : state.getReg dst = BitVec.ofNat 64 dstBase)
    (hsrcNe6 : src ≠ .x6) (hdstNe6 : dst ≠ .x6)
    (hsrcOffLt : srcOff + 24 < 2048) (hdstOffLt : dstOff + 24 < 2048)
    (hsrcA : (srcBase + srcOff) % 8 = 0) (hdstA : (dstBase + dstOff) % 8 = 0)
    (hsrcOffA : srcOff % 8 = 0) (hdstOffA : dstOff % 8 = 0)
    (hsrcB : srcBase + srcOff + 32 ≤ MEMORY_BYTES)
    (hdstB : dstBase + dstOff + 32 ≤ MEMORY_BYTES)
    (hsep : srcBase + srcOff + 32 ≤ dstBase + dstOff ∨
            dstBase + dstOff + 32 ≤ srcBase + srcOff ∨
            srcBase + srcOff = dstBase + dstOff) :
    execute image 8 state allowCoins =
      pure ⟨.unfinished,
        MachineState.setPC
          (MachineState.setReg
            (setDigestWords state (dstBase + dstOff) (readDigest state (srcBase + srcOff)))
            .x6 (digestWord (readDigest state (srcBase + srcOff)) 3))
          (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8))),
        8, 0⟩ := by
  have hsrcBaseA : srcBase % 8 = 0 := by omega
  have hdstBaseA : dstBase % 8 = 0 := by omega
  have hnePair : ∀ a b : Nat, a < 4 → b < 4 → b < a →
      BitVec.ofNat 64 (srcBase + srcOff + 8 * a) ≠ BitVec.ofNat 64 (dstBase + dstOff + 8 * b) := by
    intro a b ha hb hlt heq
    have hn := congrArg BitVec.toNat heq
    have h1 : srcBase + srcOff + 8 * a < 2 ^ 64 := by unfold MEMORY_BYTES at hsrcB; omega
    have h2 : dstBase + dstOff + 8 * b < 2 ^ 64 := by unfold MEMORY_BYTES at hdstB; omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hn; omega
  have h10 := hnePair 1 0 (by omega) (by omega) (by omega)
  have h20 := hnePair 2 0 (by omega) (by omega) (by omega)
  have h21 := hnePair 2 1 (by omega) (by omega) (by omega)
  have h30 := hnePair 3 0 (by omega) (by omega) (by omega)
  have h31 := hnePair 3 1 (by omega) (by omega) (by omega)
  have h32 := hnePair 3 2 (by omega) (by omega) (by omega)
  simp only [Nat.reduceMul, Nat.add_zero] at h10 h20 h21 h30 h31 h32
  have hs0 := execute_copyWord image baseIdx src dst srcOff dstOff srcBase dstBase state allowCoins
    (by simpa [copyDigestInstrs] using hasSlice_subslice hslice 0 2 (by simp [copyDigestInstrs]))
    hpc hsrcReg hdstReg hdstNe6 (by omega) (by omega) hsrcBaseA hdstBaseA hsrcOffA hdstOffA
    (by omega) (by omega)
  let s1 := MachineState.setPC
    (MachineState.setReg
      (state.setMem (BitVec.ofNat 64 (dstBase + dstOff))
        (state.getMem (BitVec.ofNat 64 (srcBase + srcOff))))
      .x6 (state.getMem (BitVec.ofNat 64 (srcBase + srcOff))))
    (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 2)))
  have hs1 := execute_copyWord image (baseIdx + 2) src dst (srcOff + 8) (dstOff + 8) srcBase dstBase s1 allowCoins
    (by simpa [copyDigestInstrs] using hasSlice_subslice hslice 2 2 (by simp [copyDigestInstrs]))
    rfl (by simp [s1, hsrcNe6, hsrcReg]) (by simp [s1, hdstNe6, hdstReg])
    hdstNe6 (by omega) (by omega) hsrcBaseA hdstBaseA (by omega) (by omega) (by omega) (by omega)
  let s2 := MachineState.setPC
    (MachineState.setReg
      (s1.setMem (BitVec.ofNat 64 (dstBase + (dstOff + 8)))
        (s1.getMem (BitVec.ofNat 64 (srcBase + (srcOff + 8)))))
      .x6 (s1.getMem (BitVec.ofNat 64 (srcBase + (srcOff + 8)))))
    (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 2 + 2)))
  have hs2 := execute_copyWord image (baseIdx + 4) src dst (srcOff + 16) (dstOff + 16) srcBase dstBase s2 allowCoins
    (by simpa [copyDigestInstrs] using hasSlice_subslice hslice 4 2 (by simp [copyDigestInstrs]))
    (by simp [s2, Nat.add_assoc])
    (by simp [s2, s1, hsrcNe6, hsrcReg]) (by simp [s2, s1, hdstNe6, hdstReg])
    hdstNe6 (by omega) (by omega) hsrcBaseA hdstBaseA (by omega) (by omega) (by omega) (by omega)
  let s3 := MachineState.setPC
    (MachineState.setReg
      (s2.setMem (BitVec.ofNat 64 (dstBase + (dstOff + 16)))
        (s2.getMem (BitVec.ofNat 64 (srcBase + (srcOff + 16)))))
      .x6 (s2.getMem (BitVec.ofNat 64 (srcBase + (srcOff + 16)))))
    (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 4 + 2)))
  have hs3 := execute_copyWord image (baseIdx + 6) src dst (srcOff + 24) (dstOff + 24) srcBase dstBase s3 allowCoins
    (by simpa [copyDigestInstrs] using hasSlice_subslice hslice 6 2 (by simp [copyDigestInstrs]))
    (by simp [s3, Nat.add_assoc])
    (by simp [s3, s2, s1, hsrcNe6, hsrcReg]) (by simp [s3, s2, s1, hdstNe6, hdstReg])
    hdstNe6 (by omega) (by omega) hsrcBaseA hdstBaseA (by omega) (by omega) (by omega) (by omega)
  rw [show (8 : Nat) = 2 + (2 + (2 + 2)) from rfl,
      execute_compose_pure hs0, execute_compose_pure hs1, execute_compose_pure hs2, hs3]
  simp only [pure_bind, Execution.charge, Nat.add_zero]
  congr 2
  have hdw0 := digestWord_readDigest state (srcBase + srcOff) 0 (by omega)
  have hdw1 := digestWord_readDigest state (srcBase + srcOff) 1 (by omega)
  have hdw2 := digestWord_readDigest state (srcBase + srcOff) 2 (by omega)
  have hdw3 := digestWord_readDigest state (srcBase + srcOff) 3 (by omega)
  simp only [Nat.reduceMul, Nat.add_zero] at hdw0 hdw1 hdw2 hdw3
  have hm1 : s1.getMem (BitVec.ofNat 64 (srcBase + (srcOff + 8))) = digestWord (readDigest state (srcBase + srcOff)) 1 := by
    simp [s1, ← Nat.add_assoc, MachineState.getMem_setMem_ne h10, hdw1]
  have hm2 : s2.getMem (BitVec.ofNat 64 (srcBase + (srcOff + 16))) = digestWord (readDigest state (srcBase + srcOff)) 2 := by
    simp [s2, s1, ← Nat.add_assoc, MachineState.getMem_setMem_ne h20, MachineState.getMem_setMem_ne h21, hdw2]
  have hm3 : s3.getMem (BitVec.ofNat 64 (srcBase + (srcOff + 24))) = digestWord (readDigest state (srcBase + srcOff)) 3 := by
    simp [s3, s2, s1, ← Nat.add_assoc, MachineState.getMem_setMem_ne h30, MachineState.getMem_setMem_ne h31,
      MachineState.getMem_setMem_ne h32, hdw3]
  rw [hm3]
  dsimp only [s3]; rw [hm2]
  dsimp only [s2]; rw [hm1]
  dsimp only [s1, setDigestWords]; rw [← hdw0]
  simp only [← Nat.add_assoc]
  cases state
  simp only [MachineState.setMem, MachineState.setReg, MachineState.setPC, MachineState.mk.injEq,
    and_true]
  funext r; cases r <;> rfl

/-- Execute one XOR word `[LD x6 a aOff, LD x7 b bOff, XOR x6 x6 x7, SD out x6 outOff]` (4 cycles). -/
theorem execute_xorWord (image : Image) (baseIdx : Nat)
    (a b out : Reg) (aOff bOff outOff aBase bBase outBase : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx
      [.LD .x6 a (BitVec.ofNat 12 aOff), .LD .x7 b (BitVec.ofNat 12 bOff),
       .XOR .x6 .x6 .x7, .SD out .x6 (BitVec.ofNat 12 outOff)])
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (haReg : state.getReg a = BitVec.ofNat 64 aBase)
    (hbReg : state.getReg b = BitVec.ofNat 64 bBase)
    (hoReg : state.getReg out = BitVec.ofNat 64 outBase)
    (hbNe6 : b ≠ .x6) (hoNe6 : out ≠ .x6) (hoNe7 : out ≠ .x7)
    (haOffLt : aOff < 2048) (hbOffLt : bOff < 2048) (hoOffLt : outOff < 2048)
    (haBaseA : aBase % 8 = 0) (hbBaseA : bBase % 8 = 0) (hoBaseA : outBase % 8 = 0)
    (haOffA : aOff % 8 = 0) (hbOffA : bOff % 8 = 0) (hoOffA : outOff % 8 = 0)
    (haB : aBase + aOff + 8 ≤ MEMORY_BYTES)
    (hbB : bBase + bOff + 8 ≤ MEMORY_BYTES)
    (hoB : outBase + outOff + 8 ≤ MEMORY_BYTES) :
    execute image 4 state allowCoins =
      pure ⟨.unfinished,
        MachineState.setPC
          (MachineState.setReg
            (MachineState.setReg
              (state.setMem (BitVec.ofNat 64 (outBase + outOff))
                (state.getMem (BitVec.ofNat 64 (aBase + aOff)) ^^^
                 state.getMem (BitVec.ofNat 64 (bBase + bOff))))
              .x6 (state.getMem (BitVec.ofNat 64 (aBase + aOff)) ^^^
                   state.getMem (BitVec.ofNat 64 (bBase + bOff))))
            .x7 (state.getMem (BitVec.ofNat 64 (bBase + bOff))))
          (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 4))),
        4, 0⟩ := by
  have hf0 : fetch image state = some (.base (.LD .x6 a (BitVec.ofNat 12 aOff))) := by
    simpa using fetch_of_hasSlice hslice state 0 (by simp) (by simpa using hpc)
  have hm0 : memoryArgumentsValid state (.LD .x6 a (BitVec.ofNat 12 aOff)) = true := by
    simp only [memoryArgumentsValid, memAccess, haReg]
    exact ld_sd_memValid aBase aOff haBaseA haOffA haOffLt haB
  have hs0 := execute_step_base image state allowCoins _ hf0 rfl hm0
  let s1 := execInstrBr state (.LD .x6 a (BitVec.ofNat 12 aOff))
  have hs1PC : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 1)) := by
    simp [s1, execInstrBr, hpc, pc_add_four]
  have hs1B : s1.getReg b = BitVec.ofNat 64 bBase := by
    simp [s1, execInstrBr, hbNe6, hbReg]
  have hf1 : fetch image s1 = some (.base (.LD .x7 b (BitVec.ofNat 12 bOff))) := by
    simpa using fetch_of_hasSlice hslice s1 1 (by simp) hs1PC
  have hm1 : memoryArgumentsValid s1 (.LD .x7 b (BitVec.ofNat 12 bOff)) = true := by
    simp only [memoryArgumentsValid, memAccess, hs1B]
    exact ld_sd_memValid bBase bOff hbBaseA hbOffA hbOffLt hbB
  have hs1 := execute_step_base image s1 allowCoins _ hf1 rfl hm1
  let s2 := execInstrBr s1 (.LD .x7 b (BitVec.ofNat 12 bOff))
  have hs2PC : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 2)) := by
    simp [s2, execInstrBr, hs1PC, pc_add_four, Nat.add_assoc]
  have hf2 : fetch image s2 = some (.base (.XOR .x6 .x6 .x7)) := by
    simpa using fetch_of_hasSlice hslice s2 2 (by simp) hs2PC
  have hs2 := execute_step_base image s2 allowCoins _ hf2 rfl rfl
  let s3 := execInstrBr s2 (.XOR .x6 .x6 .x7)
  have hs3PC : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3)) := by
    simp [s3, execInstrBr, hs2PC, pc_add_four, Nat.add_assoc]
  have hs3Out : s3.getReg out = BitVec.ofNat 64 outBase := by
    simp [s3, s2, s1, execInstrBr, hoNe6, hoNe7, hoReg]
  have hf3 : fetch image s3 = some (.base (.SD out .x6 (BitVec.ofNat 12 outOff))) := by
    simpa using fetch_of_hasSlice hslice s3 3 (by simp) hs3PC
  have hm3 : memoryArgumentsValid s3 (.SD out .x6 (BitVec.ofNat 12 outOff)) = true := by
    simp only [memoryArgumentsValid, memAccess, hs3Out]
    exact ld_sd_memValid outBase outOff hoBaseA hoOffA hoOffLt hoB
  have hs3 := execute_step_base image s3 allowCoins _ hf3 rfl hm3
  rw [show (4 : Nat) = 1 + (1 + (1 + 1)) from rfl,
      execute_compose_pure hs0, execute_compose_pure hs1, execute_compose_pure hs2, hs3]
  simp only [instructionCycles, pure_bind, Execution.charge, Nat.add_zero]
  congr 2
  dsimp only [s3, s2, s1, execInstrBr]
  rw [haReg, signExtend12_ofNat_lt aOff haOffLt, add_ofNat_eq]
  simp only [getReg_setPC', getReg_setReg_ne' _ _ hbNe6,
    getReg_setReg_ne' _ _ hoNe6, getReg_setReg_ne' _ _ hoNe7,
    getReg_setReg_ne' _ _ (by decide : Reg.x6 ≠ Reg.x7),
    getReg_setReg_eq' _ _ (by decide : Reg.x6 ≠ Reg.x0),
    getReg_setReg_eq' _ _ (by decide : Reg.x7 ≠ Reg.x0),
    hbReg, hoReg, signExtend12_ofNat_lt bOff hbOffLt, signExtend12_ofNat_lt outOff hoOffLt,
    add_ofNat_eq, hpc, pc_add_four, getMem_setPC', getMem_setReg']
  cases state
  simp only [MachineState.setMem, MachineState.setReg, MachineState.setPC, MachineState.mk.injEq,
    true_and, and_true]
  refine ⟨?_, ?_⟩
  · funext r; cases r <;> rfl
  · simp only [pc_add_four]

/-- Decoded instruction list of `xorDigest a b out aOff bOff outOff` (16 instructions). -/
def xorDigestInstrs (a b out : Reg) (aOff bOff outOff : Nat) : List Instr :=
  [.LD .x6 a (BitVec.ofNat 12 aOff),        .LD .x7 b (BitVec.ofNat 12 bOff),        .XOR .x6 .x6 .x7, .SD out .x6 (BitVec.ofNat 12 outOff),
   .LD .x6 a (BitVec.ofNat 12 (aOff + 8)),  .LD .x7 b (BitVec.ofNat 12 (bOff + 8)),  .XOR .x6 .x6 .x7, .SD out .x6 (BitVec.ofNat 12 (outOff + 8)),
   .LD .x6 a (BitVec.ofNat 12 (aOff + 16)), .LD .x7 b (BitVec.ofNat 12 (bOff + 16)), .XOR .x6 .x6 .x7, .SD out .x6 (BitVec.ofNat 12 (outOff + 16)),
   .LD .x6 a (BitVec.ofNat 12 (aOff + 24)), .LD .x7 b (BitVec.ofNat 12 (bOff + 24)), .XOR .x6 .x6 .x7, .SD out .x6 (BitVec.ofNat 12 (outOff + 24))]

/-- Execute `xorDigest` (16 cycles, 0 oracle calls). -/
theorem execute_xorDigest (image : Image) (baseIdx : Nat)
    (a b out : Reg) (aOff bOff outOff aBase bBase outBase : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx (xorDigestInstrs a b out aOff bOff outOff))
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (haReg : state.getReg a = BitVec.ofNat 64 aBase)
    (hbReg : state.getReg b = BitVec.ofNat 64 bBase)
    (hoReg : state.getReg out = BitVec.ofNat 64 outBase)
    (haNe6 : a ≠ .x6) (haNe7 : a ≠ .x7)
    (hbNe6 : b ≠ .x6) (hbNe7 : b ≠ .x7)
    (hoNe6 : out ≠ .x6) (hoNe7 : out ≠ .x7)
    (haOffLt : aOff + 24 < 2048) (hbOffLt : bOff + 24 < 2048) (hoOffLt : outOff + 24 < 2048)
    (haA : (aBase + aOff) % 8 = 0) (hbA : (bBase + bOff) % 8 = 0) (hoA : (outBase + outOff) % 8 = 0)
    (haOffA : aOff % 8 = 0) (hbOffA : bOff % 8 = 0) (hoOffA : outOff % 8 = 0)
    (haB : aBase + aOff + 32 ≤ MEMORY_BYTES)
    (hbB : bBase + bOff + 32 ≤ MEMORY_BYTES)
    (hoB : outBase + outOff + 32 ≤ MEMORY_BYTES)
    (hsepA : aBase + aOff + 32 ≤ outBase + outOff ∨
             outBase + outOff + 32 ≤ aBase + aOff ∨
             aBase + aOff = outBase + outOff)
    (hsepB : bBase + bOff + 32 ≤ outBase + outOff ∨
             outBase + outOff + 32 ≤ bBase + bOff ∨
             bBase + bOff = outBase + outOff) :
    execute image 16 state allowCoins =
      pure ⟨.unfinished,
        MachineState.setPC
          (MachineState.setReg
            (MachineState.setReg
              (setDigestWords state (outBase + outOff)
                (readDigest state (aBase + aOff) ^^^ readDigest state (bBase + bOff)))
              .x6 (digestWord (readDigest state (aBase + aOff) ^^^ readDigest state (bBase + bOff)) 3))
            .x7 (digestWord (readDigest state (bBase + bOff)) 3))
          (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 16))),
        16, 0⟩ := by
  have haBaseA : aBase % 8 = 0 := by omega
  have hbBaseA : bBase % 8 = 0 := by omega
  have hoBaseA : outBase % 8 = 0 := by omega
  have hnePairA : ∀ j k : Nat, j < 4 → k < 4 → k < j →
      BitVec.ofNat 64 (aBase + aOff + 8 * j) ≠ BitVec.ofNat 64 (outBase + outOff + 8 * k) := by
    intro j k hj hk hlt heq
    have hn := congrArg BitVec.toNat heq
    have h1 : aBase + aOff + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at haB; omega
    have h2 : outBase + outOff + 8 * k < 2 ^ 64 := by unfold MEMORY_BYTES at hoB; omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hn; omega
  have hnePairB : ∀ j k : Nat, j < 4 → k < 4 → k < j →
      BitVec.ofNat 64 (bBase + bOff + 8 * j) ≠ BitVec.ofNat 64 (outBase + outOff + 8 * k) := by
    intro j k hj hk hlt heq
    have hn := congrArg BitVec.toNat heq
    have h1 : bBase + bOff + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at hbB; omega
    have h2 : outBase + outOff + 8 * k < 2 ^ 64 := by unfold MEMORY_BYTES at hoB; omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hn; omega
  have ha10 := hnePairA 1 0 (by omega) (by omega) (by omega)
  have ha20 := hnePairA 2 0 (by omega) (by omega) (by omega)
  have ha21 := hnePairA 2 1 (by omega) (by omega) (by omega)
  have ha30 := hnePairA 3 0 (by omega) (by omega) (by omega)
  have ha31 := hnePairA 3 1 (by omega) (by omega) (by omega)
  have ha32 := hnePairA 3 2 (by omega) (by omega) (by omega)
  have hb10 := hnePairB 1 0 (by omega) (by omega) (by omega)
  have hb20 := hnePairB 2 0 (by omega) (by omega) (by omega)
  have hb21 := hnePairB 2 1 (by omega) (by omega) (by omega)
  have hb30 := hnePairB 3 0 (by omega) (by omega) (by omega)
  have hb31 := hnePairB 3 1 (by omega) (by omega) (by omega)
  have hb32 := hnePairB 3 2 (by omega) (by omega) (by omega)
  simp only [Nat.reduceMul, Nat.add_zero] at ha10 ha20 ha21 ha30 ha31 ha32 hb10 hb20 hb21 hb30 hb31 hb32
  have hs0 := execute_xorWord image baseIdx a b out aOff bOff outOff aBase bBase outBase state allowCoins
    (by simpa [xorDigestInstrs] using hasSlice_subslice hslice 0 4 (by simp [xorDigestInstrs]))
    hpc haReg hbReg hoReg hbNe6 hoNe6 hoNe7 (by omega) (by omega) (by omega)
    haBaseA hbBaseA hoBaseA haOffA hbOffA hoOffA (by omega) (by omega) (by omega)
  let s1 := MachineState.setPC
    (MachineState.setReg
      (MachineState.setReg
        (state.setMem (BitVec.ofNat 64 (outBase + outOff))
          (state.getMem (BitVec.ofNat 64 (aBase + aOff)) ^^^ state.getMem (BitVec.ofNat 64 (bBase + bOff))))
        .x6 (state.getMem (BitVec.ofNat 64 (aBase + aOff)) ^^^ state.getMem (BitVec.ofNat 64 (bBase + bOff))))
      .x7 (state.getMem (BitVec.ofNat 64 (bBase + bOff))))
    (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 4)))
  have hs1 := execute_xorWord image (baseIdx + 4) a b out (aOff + 8) (bOff + 8) (outOff + 8) aBase bBase outBase s1 allowCoins
    (by simpa [xorDigestInstrs] using hasSlice_subslice hslice 4 4 (by simp [xorDigestInstrs]))
    rfl
    (by simp [s1, haNe6, haNe7, haReg]) (by simp [s1, hbNe6, hbNe7, hbReg]) (by simp [s1, hoNe6, hoNe7, hoReg])
    hbNe6 hoNe6 hoNe7 (by omega) (by omega) (by omega)
    haBaseA hbBaseA hoBaseA (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let s2 := MachineState.setPC
    (MachineState.setReg
      (MachineState.setReg
        (s1.setMem (BitVec.ofNat 64 (outBase + (outOff + 8)))
          (s1.getMem (BitVec.ofNat 64 (aBase + (aOff + 8))) ^^^ s1.getMem (BitVec.ofNat 64 (bBase + (bOff + 8)))))
        .x6 (s1.getMem (BitVec.ofNat 64 (aBase + (aOff + 8))) ^^^ s1.getMem (BitVec.ofNat 64 (bBase + (bOff + 8)))))
      .x7 (s1.getMem (BitVec.ofNat 64 (bBase + (bOff + 8)))))
    (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 4 + 4)))
  have hs2 := execute_xorWord image (baseIdx + 8) a b out (aOff + 16) (bOff + 16) (outOff + 16) aBase bBase outBase s2 allowCoins
    (by simpa [xorDigestInstrs] using hasSlice_subslice hslice 8 4 (by simp [xorDigestInstrs]))
    (by simp [s2, Nat.add_assoc])
    (by simp [s2, s1, haNe6, haNe7, haReg]) (by simp [s2, s1, hbNe6, hbNe7, hbReg]) (by simp [s2, s1, hoNe6, hoNe7, hoReg])
    hbNe6 hoNe6 hoNe7 (by omega) (by omega) (by omega)
    haBaseA hbBaseA hoBaseA (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let s3 := MachineState.setPC
    (MachineState.setReg
      (MachineState.setReg
        (s2.setMem (BitVec.ofNat 64 (outBase + (outOff + 16)))
          (s2.getMem (BitVec.ofNat 64 (aBase + (aOff + 16))) ^^^ s2.getMem (BitVec.ofNat 64 (bBase + (bOff + 16)))))
        .x6 (s2.getMem (BitVec.ofNat 64 (aBase + (aOff + 16))) ^^^ s2.getMem (BitVec.ofNat 64 (bBase + (bOff + 16)))))
      .x7 (s2.getMem (BitVec.ofNat 64 (bBase + (bOff + 16)))))
    (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8 + 4)))
  have hs3 := execute_xorWord image (baseIdx + 12) a b out (aOff + 24) (bOff + 24) (outOff + 24) aBase bBase outBase s3 allowCoins
    (by simpa [xorDigestInstrs] using hasSlice_subslice hslice 12 4 (by simp [xorDigestInstrs]))
    (by simp [s3, Nat.add_assoc])
    (by simp [s3, s2, s1, haNe6, haNe7, haReg]) (by simp [s3, s2, s1, hbNe6, hbNe7, hbReg]) (by simp [s3, s2, s1, hoNe6, hoNe7, hoReg])
    hbNe6 hoNe6 hoNe7 (by omega) (by omega) (by omega)
    haBaseA hbBaseA hoBaseA (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl,
      execute_compose_pure hs0, execute_compose_pure hs1, execute_compose_pure hs2, hs3]
  simp only [pure_bind, Execution.charge, Nat.add_zero]
  congr 2
  have hda0 := digestWord_readDigest state (aBase + aOff) 0 (by omega)
  have hda1 := digestWord_readDigest state (aBase + aOff) 1 (by omega)
  have hda2 := digestWord_readDigest state (aBase + aOff) 2 (by omega)
  have hda3 := digestWord_readDigest state (aBase + aOff) 3 (by omega)
  have hdb0 := digestWord_readDigest state (bBase + bOff) 0 (by omega)
  have hdb1 := digestWord_readDigest state (bBase + bOff) 1 (by omega)
  have hdb2 := digestWord_readDigest state (bBase + bOff) 2 (by omega)
  have hdb3 := digestWord_readDigest state (bBase + bOff) 3 (by omega)
  simp only [Nat.reduceMul, Nat.add_zero] at hda0 hda1 hda2 hda3 hdb0 hdb1 hdb2 hdb3
  have ha1 : s1.getMem (BitVec.ofNat 64 (aBase + (aOff + 8))) = digestWord (readDigest state (aBase + aOff)) 1 := by
    simp [s1, ← Nat.add_assoc, MachineState.getMem_setMem_ne ha10, hda1]
  have hb1 : s1.getMem (BitVec.ofNat 64 (bBase + (bOff + 8))) = digestWord (readDigest state (bBase + bOff)) 1 := by
    simp [s1, ← Nat.add_assoc, MachineState.getMem_setMem_ne hb10, hdb1]
  have ha2 : s2.getMem (BitVec.ofNat 64 (aBase + (aOff + 16))) = digestWord (readDigest state (aBase + aOff)) 2 := by
    simp [s2, s1, ← Nat.add_assoc, MachineState.getMem_setMem_ne ha20, MachineState.getMem_setMem_ne ha21, hda2]
  have hb2 : s2.getMem (BitVec.ofNat 64 (bBase + (bOff + 16))) = digestWord (readDigest state (bBase + bOff)) 2 := by
    simp [s2, s1, ← Nat.add_assoc, MachineState.getMem_setMem_ne hb20, MachineState.getMem_setMem_ne hb21, hdb2]
  have ha3 : s3.getMem (BitVec.ofNat 64 (aBase + (aOff + 24))) = digestWord (readDigest state (aBase + aOff)) 3 := by
    simp [s3, s2, s1, ← Nat.add_assoc, MachineState.getMem_setMem_ne ha30, MachineState.getMem_setMem_ne ha31,
      MachineState.getMem_setMem_ne ha32, hda3]
  have hb3 : s3.getMem (BitVec.ofNat 64 (bBase + (bOff + 24))) = digestWord (readDigest state (bBase + bOff)) 3 := by
    simp [s3, s2, s1, ← Nat.add_assoc, MachineState.getMem_setMem_ne hb30, MachineState.getMem_setMem_ne hb31,
      MachineState.getMem_setMem_ne hb32, hdb3]
  rw [ha3, hb3]
  dsimp only [s3]; rw [ha2, hb2]
  dsimp only [s2]; rw [ha1, hb1]
  dsimp only [s1, setDigestWords]; rw [← hda0, ← hdb0]
  simp only [← Nat.add_assoc, ← digestWord_xor]
  cases state
  simp only [MachineState.setMem, MachineState.setReg, MachineState.setPC, MachineState.mk.injEq,
    and_true]
  funext r; cases r <;> rfl

/-- Decoded instruction list of `compressScratch` (6 instructions). -/
def compressScratchInstrs : List Instr :=
  [.ADDI .x5 .x0 0, .ADDI .x10 .x21 0, .ADDI .x11 .x0 64,
   .ADDI .x12 .x21 0, .ADDI .x13 .x0 0, .ECALL]

/-- Post-state of `compressScratch` given compression reply `answer`. -/
def compressScratchNext (state : MachineState) (baseIdx scratch : Nat) (answer : Digest) :
    MachineState :=
  MachineState.setPC
    (MachineState.setReg
      (MachineState.setReg
        (MachineState.setReg
          (MachineState.setReg
            (MachineState.setReg (setDigestWords state scratch answer) .x5 0)
            .x10 (BitVec.ofNat 64 scratch))
          .x11 64)
        .x12 (BitVec.ofNat 64 scratch))
      .x13 0)
    (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 6)))

/-- Execute `compressScratch` (6 steps, `5 + COMPRESSION_CYCLES = 20` cycles, `1` oracle call). -/
theorem execute_compressScratch (image : Image) (baseIdx scratch : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx compressScratchInstrs)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 scratch)
    (halign : scratch % 8 = 0) (hbound : scratch + 64 ≤ MEMORY_BYTES) :
    execute image 6 state allowCoins =
      (do
        let answer ← World.query (.inr (.inl
          (readDigest state (scratch + 32) ++ readDigest state scratch)))
        pure ⟨.unfinished, compressScratchNext state baseIdx scratch answer,
          5 + COMPRESSION_CYCLES, 1⟩) := by
  let preInstrs : List Instr :=
    [.ADDI .x5 .x0 0, .ADDI .x10 .x21 0, .ADDI .x11 .x0 64, .ADDI .x12 .x21 0, .ADDI .x13 .x0 0]
  have hpreSlice : HasSlice image baseIdx preInstrs := by
    have hsub := hasSlice_subslice hslice 0 5 (by simp [compressScratchInstrs])
    simpa [preInstrs, compressScratchInstrs] using hsub
  have hpreLin : ∀ ins ∈ preInstrs, IsLinearOneCycle ins = true := by
    intro ins hins; simp only [preInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hpreMem : ∀ i (hi : i < preInstrs.length),
      memoryArgumentsValid ((preInstrs.take i).foldl execInstrBr state) preInstrs[i] = true := by
    intro i hi; simp only [preInstrs, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  have hpre := execute_linear_block image baseIdx preInstrs state allowCoins
    hpreSlice hpc hpreLin hpreMem
  rw [show preInstrs.length = 5 from rfl] at hpre
  let mid := preInstrs.foldl execInstrBr state
  have hmidPC : mid.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 5)) := by
    simp [mid, preInstrs, execInstrBr, hpc, pc_add_four, Nat.add_assoc]
  have hmidMem : mid.mem = state.mem := by
    simp [mid, preInstrs, execInstrBr, setPC_mem, setReg_mem]
  have hmidFetch : fetch image mid = some (.base .ECALL) := by
    have hf := fetch_of_hasSlice hslice mid 5 (by simp [compressScratchInstrs]) hmidPC
    simpa [compressScratchInstrs] using hf
  have hstep := execute_step_compress image mid allowCoins scratch scratch hmidFetch
    (by simp [mid, preInstrs, execInstrBr, signExtend12])
    (by simp [mid, preInstrs, execInstrBr, signExtend12, hx21])
    (by simp [mid, preInstrs, execInstrBr, signExtend12])
    (by simp [mid, preInstrs, execInstrBr, signExtend12, hx21])
    (by simp [mid, preInstrs, execInstrBr, signExtend12])
    halign hbound halign (by omega)
  have hrb : readBuffer mid scratch 64 =
      readDigest state (scratch + 32) ++ readDigest state scratch := by
    rw [readBuffer_64_eq_readDigest mid scratch halign]
    simp [readDigest, MachineState.getMem, hmidMem]
  rw [hrb] at hstep
  rw [show (6 : Nat) = 5 + 1 from rfl, execute_compose_pure hpre, hstep]
  simp only [bind_assoc, pure_bind, Execution.charge, Nat.add_zero]
  congr 1
  funext answer
  congr 1
  congr 1
  have hwb : writeBits mid (BitVec.ofNat 64 scratch) answer =
      (setDigestWords mid scratch answer).setPC (mid.pc + 4) :=
    writeBits_256_eq_setDigestWords mid scratch answer halign
  rw [hwb, hmidPC, pc_add_four]
  cases state
  simp only [mid, preInstrs, compressScratchNext, setDigestWords, List.foldl, execInstrBr,
    MachineState.setMem, MachineState.setReg, MachineState.setPC, MachineState.getReg,
    signExtend12, MachineState.mk.injEq, true_and, and_true] at hx21 ⊢
  funext r; cases r <;> simp [hx21]

end CommitGolfCandidate.Rv64Macros
