import CommitGolfCandidate.ImageSlices
import CommitGolfCandidate.Model
import CommitGolfCandidate.CanopyVCRSpec

/-! # Basic Shared VCR Subroutines (RV64IM Refinement)

Refines the shared subroutines present across `commit`, `opening`, and `check`
using the `Rv64Slice` / `Rv64Macros` step-composition framework:
- `liInstrs` (`execute_li`)
- `leafSubroutine` → `leafOracle` / `leafDigest` (`8` compression calls)
- `gfMulSub` → `GF256.mul` (`0` compression calls)
- `cosetTreeSub` → `cosetTreeOracle` / `cosetNode` (`2*m - 1` compression calls)
- `bfEncode0Sub` → `bfEncode 0` (`0` compression calls)
- `fsAbsorb` and `cmpDigestOrReject` -/

namespace CommitGolfCandidate.VcrSubBasic

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices

/-! ## 1. BitVec, Memory & PC Helpers -/

theorem bv_and_not_one_of_even (k : Nat) (hk : 2 * k < 2 ^ 64) :
    BitVec.ofNat 64 (2 * k) &&& ~~~1#64 = BitVec.ofNat 64 (2 * k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and]
  cases i with
  | zero =>
    have hmod : (2 * k) % 2 = 0 := by omega
    simp [Nat.testBit_zero, hmod]
  | succ j =>
    have h0 : (1 : Nat).testBit (j + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by
        calc 1 < 2 := by omega
          _ = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega))
      simp [this]
    simp [h0]

theorem pc_sub_4k (a k : Nat) (h : k ≤ a) :
    BitVec.ofNat 64 (0x1000 + 4 * a) + (-BitVec.ofNat 64 (4 * k)) =
      BitVec.ofNat 64 (0x1000 + 4 * (a - k)) := by
  rw [← BitVec.sub_eq_add_neg]
  have heq : 0x1000 + 4 * a = (0x1000 + 4 * (a - k)) + 4 * k := by omega
  rw [heq, BitVec.ofNat_add, add_sub_cancel_right]

theorem bv_ofNat_sub (a b : Nat) (h : b ≤ a) :
    BitVec.ofNat 64 a + (-BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  rw [← BitVec.sub_eq_add_neg]
  have heq : a = (a - b) + b := by omega
  conv_lhs => rw [heq]
  rw [BitVec.ofNat_add, add_sub_cancel_right]

theorem bv_ofNat_eq_iff_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
    exact hnat
  · intro h; rw [h]

theorem bv_ofNat_ne_of_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b :=
  fun h => hne ((bv_ofNat_eq_iff_lt ha hb).mp h)

theorem mem_ne_of_toNat_outside (w : Word) (base j : Nat) (hj : j < 4)
    (hbd : base + 32 < 2 ^ 64) (hout : w.toNat < base ∨ base + 32 ≤ w.toNat) :
    w ≠ BitVec.ofNat 64 (base + 8 * j) := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
  omega

theorem setDigestWords_getMem_of_outside (s : MachineState) (base : Nat) (d : Digest) (w : Word)
    (hbd : base + 32 < 2 ^ 64) (hout : w.toNat < base ∨ base + 32 ≤ w.toNat) :
    (setDigestWords s base d).getMem w = s.getMem w :=
  setDigestWords_getMem_outside s base d w
    (fun j hj => mem_ne_of_toNat_outside w base j hj hbd hout)

/-- Named alias for the post-state of `execute_copyDigest`. -/
def copyDigestState (state : MachineState) (srcBase dstBase srcOff dstOff baseIdx : Nat) :
    MachineState :=
  MachineState.setPC
    (MachineState.setReg
      (setDigestWords state (dstBase + dstOff) (readDigest state (srcBase + srcOff)))
      .x6 (digestWord (readDigest state (srcBase + srcOff)) 3))
    (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8)))

theorem copyDigestState_getMem_of_outside (s : MachineState)
    (srcBase dstBase srcOff dstOff baseIdx : Nat) (w : Word)
    (hbd : dstBase + dstOff + 32 < 2 ^ 64)
    (hout : w.toNat < dstBase + dstOff ∨ dstBase + dstOff + 32 ≤ w.toNat) :
    (copyDigestState s srcBase dstBase srcOff dstOff baseIdx).getMem w = s.getMem w := by
  unfold copyDigestState
  simp only [getMem_setPC', getMem_setReg']
  exact setDigestWords_getMem_of_outside s (dstBase + dstOff) _ w hbd hout

theorem readDigest_of_mem_eq_outside (s1 s2 : MachineState) (addr lo hi : Nat)
    (hbd : addr + 32 < 2 ^ 64)
    (hdisj : addr + 32 ≤ lo ∨ hi ≤ addr)
    (hpres : ∀ w : Word, w.toNat < lo ∨ hi ≤ w.toNat → s1.getMem w = s2.getMem w) :
    readDigest s1 addr = readDigest s2 addr := by
  apply readDigest_congr
  intro j hj
  apply hpres
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 2. `liInstrs` Execution -/

/-- Decoded instruction list of `li rd value`. -/
def liInstrs (rd : Reg) (value : Nat) : List Instr :=
  [.ADDI rd .x0 0] ++ ((Nat.digits 2048 value).reverse.flatMap fun d =>
    [.SLLI rd rd (BitVec.ofNat 6 11), .ADDI rd rd (BitVec.ofNat 12 d)])

private theorem foldl_li_digits (rd : Reg) (hrd : rd ≠ .x0) :
    ∀ (digits : List Nat) (acc : Nat) (s : MachineState),
      (∀ d ∈ digits, d < 2048) →
      s.getReg rd = BitVec.ofNat 64 acc →
      let s' := (digits.flatMap fun d =>
        [.SLLI rd rd (BitVec.ofNat 6 11), .ADDI rd rd (BitVec.ofNat 12 d)]).foldl execInstrBr s
      s' = (s.setReg rd (BitVec.ofNat 64 (digits.foldl (fun a d => a * 2048 + d) acc))).setPC
        (s.pc + BitVec.ofNat 64 (4 * (2 * digits.length)))
  | [], acc, s, _, hreg => by
    cases s
    simp only [MachineState.getReg] at hreg
    simp only [List.flatMap_nil, List.foldl_nil, List.length_nil, Nat.mul_zero,
      BitVec.ofNat_eq_ofNat, BitVec.add_zero, MachineState.setPC, MachineState.setReg,
      hrd, ↓reduceIte, MachineState.mk.injEq, and_true, true_and]
    funext r
    by_cases h : r = rd
    · subst h; simp [hreg]
    · simp [h]
  | d :: ds, acc, s, hlt, hreg => by
    have hd : d < 2048 := hlt d (List.mem_cons_self ..)
    have hds : ∀ x ∈ ds, x < 2048 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_cons]
    let s1 := execInstrBr (execInstrBr s (.SLLI rd rd (BitVec.ofNat 6 11)))
      (.ADDI rd rd (BitVec.ofNat 12 d))
    have hs1 : s1 = (s.setReg rd (BitVec.ofNat 64 (acc * 2048 + d))).setPC (s.pc + 8#64) := by
      have hsh : (BitVec.ofNat 6 11).toNat = 11 := by decide
      have hse : signExtend12 (BitVec.ofNat 12 d) = BitVec.ofNat 64 d := signExtend12_ofNat_lt d hd
      have hshift : BitVec.ofNat 64 acc <<< 11 = BitVec.ofNat 64 (acc * 2048) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hsum : BitVec.ofNat 64 (acc * 2048) + BitVec.ofNat 64 d =
          BitVec.ofNat 64 (acc * 2048 + d) := (BitVec.ofNat_add _ _).symm
      cases s
      simp only [MachineState.getReg] at hreg
      simp only [s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC,
        hsh, hse, hrd, ↓reduceIte, beq_self_eq_true, hreg, hshift, hsum,
        MachineState.mk.injEq, true_and, and_true]
      constructor
      · funext r; by_cases h : r = rd <;> simp [h]
      · rw [add_assoc]; rfl
    have hs1_reg : s1.getReg rd = BitVec.ofNat 64 (acc * 2048 + d) := by
      rw [hs1]; simp [hrd]
    have ih := foldl_li_digits rd hrd ds (acc * 2048 + d) s1 hds hs1_reg
    dsimp only at ih
    rw [ih, hs1]
    cases s
    simp only [MachineState.setReg, MachineState.setPC, hrd, ↓reduceIte,
      MachineState.mk.injEq, true_and, and_true]
    constructor
    · funext r; by_cases h : r = rd <;> simp [h]
    · have hmul : 4 * (2 * (ds.length + 1)) = 8 + 4 * (2 * ds.length) := by omega
      rw [hmul, BitVec.ofNat_add, add_assoc]

private theorem digits_foldl_eq (b : Nat) (hb : 2 ≤ b) (n : Nat) :
    (Nat.digits b n).reverse.foldl (fun a d => a * b + d) 0 = n := by
  have hgen : ∀ (l : List Nat) (acc : Nat),
      l.reverse.foldl (fun a d => a * b + d) acc = acc * b ^ l.length + Nat.ofDigits b l := by
    intro l
    induction l with
    | nil => intro acc; simp [Nat.ofDigits]
    | cons d ds ih =>
      intro acc
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.length_cons, Nat.ofDigits, Nat.cast_id]
      rw [ih acc, pow_succ]
      ring
  rw [hgen, zero_mul, zero_add, Nat.ofDigits_digits b n]

theorem execute_li (image : Image) (baseIdx : Nat) (rd : Reg) (value : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hrd : rd ≠ .x0)
    (hslice : HasSlice image baseIdx (liInstrs rd value))
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx)) :
    execute image (liInstrs rd value).length state allowCoins =
      pure ⟨.unfinished,
        (state.setReg rd (BitVec.ofNat 64 value)).setPC
          (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + (liInstrs rd value).length))),
        (liInstrs rd value).length, 0⟩ := by
  have hlin : ∀ i ∈ liInstrs rd value, IsLinearOneCycle i = true := by
    intro i hi
    simp only [liInstrs, List.mem_append, List.mem_singleton, List.mem_flatMap] at hi
    rcases hi with rfl | ⟨d, _, hd⟩
    · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> rfl
  have hmem : ∀ s i, i ∈ liInstrs rd value → memoryArgumentsValid s i = true := by
    intro s i hi
    simp only [liInstrs, List.mem_append, List.mem_singleton, List.mem_flatMap] at hi
    rcases hi with rfl | ⟨d, _, hd⟩
    · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> rfl
  rw [execute_linear_block image baseIdx (liInstrs rd value) state allowCoins hslice hpc hlin
    (fun k hk => hmem _ _ (List.getElem_mem hk))]
  congr 2
  have hlen : (liInstrs rd value).length = 1 + 2 * (Nat.digits 2048 value).reverse.length := by
    simp [liInstrs, List.length_flatMap, List.map_const', List.sum_replicate]; omega
  conv_lhs => unfold liInstrs
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  let s0 := execInstrBr state (.ADDI rd .x0 0)
  have hs0 : s0 = (state.setReg rd 0#64).setPC (state.pc + 4#64) := by
    simp [s0, execInstrBr, signExtend12]
  have hs0_reg : s0.getReg rd = BitVec.ofNat 64 0 := by
    rw [hs0]; simp [hrd]
  have hlt : ∀ d ∈ (Nat.digits 2048 value).reverse, d < 2048 := by
    intro d hd
    rw [List.mem_reverse] at hd
    exact Nat.digits_lt_base (by omega) hd
  have hres := foldl_li_digits rd hrd (Nat.digits 2048 value).reverse 0 s0 hlt hs0_reg
  dsimp only at hres
  rw [hres, digits_foldl_eq 2048 (by omega) value, hs0, hpc]
  cases state
  simp only [MachineState.setReg, MachineState.setPC, hrd,
    MachineState.mk.injEq, true_and, and_true]
  constructor
  · funext r; by_cases h : r = rd <;> simp [h]
  · rw [hlen]
    have hmul : 0x1000 + 4 * (baseIdx + (1 + 2 * (Nat.digits 2048 value).reverse.length)) =
        (0x1000 + 4 * baseIdx + 4) + 4 * (2 * (Nat.digits 2048 value).reverse.length) := by omega
    rw [hmul]
    simp only [BitVec.ofNat_add]

/-! ## 3. `leafSubroutine` → `leafOracle` / `leafDigest` (`8` Compression Calls) -/

/-- Exact oracle computation of `remaining` iterations of `leafSubroutine`. -/
def leafOracle : Nat → Digest → (Nat → Digest) → Nat → OracleComp World Digest
  | 0, acc, _, _ => pure acc
  | r + 1, acc, blocks, idx => do
    let d ← World.query (.inr (.inl (blocks idx ++ acc)))
    leafOracle r d blocks (idx + 1)

private theorem leafOracle_shift (m : Nat) (acc : Digest) (idx : Nat) (f g : Nat → Digest)
    (h : ∀ j < m, f (idx + j) = g (idx + j + 1)) :
    leafOracle m acc f idx = leafOracle m acc g (idx + 1) := by
  induction m generalizing acc idx with
  | zero => rfl
  | succ m' ih =>
    simp only [leafOracle]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0]
    congr 1; funext ans
    exact ih ans (idx + 1) (fun j hj => by
      simpa [show idx + (j + 1) = idx + 1 + j by omega,
             show idx + (j + 1) + 1 = idx + 1 + j + 1 by omega] using h (j + 1) (by omega))

/-- Exact step count (`138`) and cycle count (`250`) of `leafSubroutine`. -/
def leafStepCount : Nat := 1 + 8 * 17 + 1
def leafCycleCount : Nat := 1 + 8 * (8 + (5 + COMPRESSION_CYCLES) + 3) + 1

/-- Exact final `MachineState` after `remaining ≥ 1` iterations of `leafSubroutine`'s body
(just before `JALR x0 x1 0` at `leafBase + 18`). -/
def leafLoopFinal (state : MachineState) (src remaining leafBase : Nat) (d : Digest) : MachineState :=
  let lastBlk := readDigest state (src + 32 * (remaining - 1))
  let s1 := setDigestWords (setDigestWords state (scratchCompress + 32) lastBlk) scratchCompress d
  MachineState.setPC
    (MachineState.setReg
      (MachineState.setReg
        (MachineState.setReg
          (MachineState.setReg
            (MachineState.setReg
              (MachineState.setReg
                (MachineState.setReg
                  (MachineState.setReg s1 .x6 (digestWord lastBlk 3))
                  .x5 0)
                .x10 (BitVec.ofNat 64 scratchCompress))
              .x11 64)
            .x12 (BitVec.ofNat 64 scratchCompress))
          .x13 0)
        .x8 (BitVec.ofNat 64 (src + 32 * remaining)))
      .x28 0)
    (BitVec.ofNat 64 (0x1000 + 4 * (leafBase + 18)))

/-- Postcondition guaranteed when `leafSubroutine` returns via `JALR x0 x1 0`. -/
structure LeafPost (init : MachineState) (src retIdx : Nat) (d : Digest) (fin : MachineState) : Prop where
  pc_eq : fin.pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx)
  digest_eq : readDigest fin scratchCompress = d
  x8_eq : fin.getReg .x8 = BitVec.ofNat 64 (src + 256)
  reg_pres : ∀ r : Reg,
    r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x28 →
    fin.getReg r = init.getReg r
  mem_pres : ∀ w : Word,
    (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
    fin.getMem w = init.getMem w

private theorem leafSub_head : (leafSubInstrs.drop 0).take 1 = [.ADDI .x28 .x0 8#12] := by decide
private theorem leafSub_copy : (leafSubInstrs.drop 1).take 8 = copyDigestInstrs .x8 .x21 0 32 := by decide
private theorem leafSub_comp : (leafSubInstrs.drop 9).take 6 = compressScratchInstrs := by decide
private theorem leafSub_tail :
    (leafSubInstrs.drop 15).take 4 =
      [.ADDI .x8 .x8 32#12, .ADDI .x28 .x28 (BitVec.ofNat 12 4095),
       .BNE .x28 .x0 (BitVec.ofNat 13 (8192 - 64)), .JALR .x0 .x1 0#12] := by decide

private theorem signExtend12_4095 : signExtend12 (BitVec.ofNat 12 4095) = -1#64 := by decide
private theorem signExtend13_neg64 : signExtend13 (BitVec.ofNat 13 (8192 - 64)) = -BitVec.ofNat 64 (4 * 16) := by decide

private theorem leafLoopFinal_eq_step (state : MachineState) (src leafBase : Nat) (d : Digest)
    (hsrc : state.getReg .x8 = BitVec.ofNat 64 src)
    (hx28 : state.getReg .x28 = 1#64) :
    let s1 := copyDigestState state src scratchCompress 0 32 (leafBase + 1)
    let s2 := compressScratchNext s1 (leafBase + 9) scratchCompress d
    let s3 := ([.ADDI .x8 .x8 32#12, .ADDI .x28 .x28 (BitVec.ofNat 12 4095)] : List Instr).foldl
      execInstrBr s2
    s3.setPC (BitVec.ofNat 64 (0x1000 + 4 * (leafBase + 18))) =
      leafLoopFinal state src 1 leafBase d := by
  dsimp only
  have h32 : signExtend12 32#12 = 32#64 := by decide
  have hx8s : BitVec.ofNat 64 src + 32#64 = BitVec.ofNat 64 (src + 32) :=
    (BitVec.ofNat_add src 32).symm
  have hx28s : (1#64 : BitVec 64) + (-1#64) = 0#64 := by decide
  cases state
  simp only [MachineState.getReg] at hsrc hx28
  simp only [List.foldl, execInstrBr, compressScratchNext, copyDigestState, leafLoopFinal,
    Nat.add_zero, Nat.sub_self, Nat.mul_zero, Nat.mul_one, h32, signExtend12_4095]
  simp only [MachineState.setPC, MachineState.setReg, MachineState.setMem, MachineState.getReg,
    setDigestWords, MachineState.mk.injEq, true_and, and_true]
  funext r
  cases r <;> simp [hsrc, hx28, hx8s, hx28s]

private theorem leafLoopFinal_comp (state s4 : MachineState) (src r' leafBase : Nat) (d' : Digest)
    (hregs : ∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x28 →
      s4.regs reg = state.regs reg)
    (hmem : ∀ w : Word, (∀ k < 8, w ≠ BitVec.ofNat 64 (scratchCompress + 8 * k)) →
      s4.getMem w = state.getMem w)
    (hmeta : s4.code = state.code ∧ s4.committed = state.committed ∧
      s4.publicValues = state.publicValues ∧ s4.privateInput = state.privateInput ∧
      s4.inputBufBase = state.inputBufBase)
    (hlast : readDigest s4 (src + 32 + 32 * r') = readDigest state (src + 32 * (r' + 1))) :
    leafLoopFinal s4 (src + 32) (r' + 1) leafBase d' =
      leafLoopFinal state src (r' + 2) leafBase d' := by
  unfold leafLoopFinal
  have hsub1 : r' + 1 - 1 = r' := by omega
  have hsub2 : r' + 2 - 1 = r' + 1 := by omega
  have hadd : src + 32 + 32 * (r' + 1) = src + 32 * (r' + 2) := by omega
  rw [hsub1, hsub2, hlast, hadd]
  set lastBlk := readDigest state (src + 32 * (r' + 1))
  have hmemEq :
      (setDigestWords (setDigestWords s4 (scratchCompress + 32) lastBlk) scratchCompress d').mem =
      (setDigestWords (setDigestWords state (scratchCompress + 32) lastBlk) scratchCompress d').mem := by
    funext w
    change (setDigestWords (setDigestWords s4 (scratchCompress + 32) lastBlk) scratchCompress d').getMem w =
      (setDigestWords (setDigestWords state (scratchCompress + 32) lastBlk) scratchCompress d').getMem w
    by_cases h0 : ∃ k < 4, w = BitVec.ofNat 64 (scratchCompress + 8 * k)
    · rcases h0 with ⟨k, hk, rfl⟩
      rw [setDigestWords_getMem_eq _ scratchCompress d' (by unfold scratchCompress; omega) k hk,
          setDigestWords_getMem_eq _ scratchCompress d' (by unfold scratchCompress; omega) k hk]
    · push Not at h0
      rw [setDigestWords_getMem_outside _ scratchCompress d' w h0,
          setDigestWords_getMem_outside _ scratchCompress d' w h0]
      by_cases h1 : ∃ k < 4, w = BitVec.ofNat 64 (scratchCompress + 32 + 8 * k)
      · rcases h1 with ⟨k, hk, rfl⟩
        rw [setDigestWords_getMem_eq _ (scratchCompress + 32) lastBlk (by unfold scratchCompress; omega) k hk,
            setDigestWords_getMem_eq _ (scratchCompress + 32) lastBlk (by unfold scratchCompress; omega) k hk]
      · push Not at h1
        rw [setDigestWords_getMem_outside _ (scratchCompress + 32) lastBlk w h1,
            setDigestWords_getMem_outside _ (scratchCompress + 32) lastBlk w h1]
        apply hmem w
        intro k hk
        by_cases hk4 : k < 4
        · exact h0 k hk4
        · have heq : scratchCompress + 8 * k = scratchCompress + 32 + 8 * (k - 4) := by omega
          rw [heq]
          exact h1 (k - 4) (by omega)
  have hregsSDW : ∀ s : MachineState,
      (setDigestWords (setDigestWords s (scratchCompress + 32) lastBlk) scratchCompress d').regs = s.regs :=
    fun _ => rfl
  rcases hmeta with ⟨hcode, hcomm, hpub, hpriv, hinp⟩
  cases s4
  cases state
  simp only at hcode hcomm hpub hpriv hinp hregs
  simp only [MachineState.setPC, MachineState.setReg, MachineState.mk.injEq, hregsSDW,
    setDigestWords, MachineState.setMem, hcode, hcomm, hpub, hpriv, hinp, and_true, true_and]
  constructor
  · funext r
    by_cases h5 : r = .x5; · subst h5; rfl
    by_cases h6 : r = .x6; · subst h6; rfl
    by_cases h8 : r = .x8; · subst h8; rfl
    by_cases h10 : r = .x10; · subst h10; rfl
    by_cases h11 : r = .x11; · subst h11; rfl
    by_cases h12 : r = .x12; · subst h12; rfl
    by_cases h13 : r = .x13; · subst h13; rfl
    by_cases h28 : r = .x28; · subst h28; rfl
    have hneq : ∀ r0, r ≠ r0 → (r == r0) = false := fun r0 h => beq_false_of_ne h
    simp only [hneq .x5 h5, hneq .x6 h6, hneq .x8 h8, hneq .x10 h10, hneq .x11 h11,
      hneq .x12 h12, hneq .x13 h13, hneq .x28 h28, Bool.false_eq_true, ↓reduceIte]
    exact hregs r h5 h6 h8 h10 h11 h12 h13 h28
  · exact hmemEq

private theorem leafStep3_eval (s2 : MachineState) (leafBase src r : Nat)
    (hpc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (leafBase + 15)))
    (hx8 : s2.getReg .x8 = BitVec.ofNat 64 src)
    (hx28 : s2.getReg .x28 = BitVec.ofNat 64 (r + 1)) :
    let s3 := ([.ADDI .x8 .x8 32#12, .ADDI .x28 .x28 (BitVec.ofNat 12 4095)] : List Instr).foldl
      execInstrBr s2
    s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (leafBase + 17)) ∧
    s3.getReg .x8 = BitVec.ofNat 64 (src + 32) ∧
    s3.getReg .x28 = BitVec.ofNat 64 r ∧
    (∀ reg : Reg, reg ≠ .x8 → reg ≠ .x28 → s3.regs reg = s2.regs reg) ∧
    s3.mem = s2.mem ∧
    s3.code = s2.code ∧ s3.committed = s2.committed ∧
    s3.publicValues = s2.publicValues ∧ s3.privateInput = s2.privateInput ∧
    s3.inputBufBase = s2.inputBufBase := by
  dsimp only
  have h32 : signExtend12 32#12 = 32#64 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [List.foldl, execInstrBr, setPC_pc', setReg_pc', hpc, pc_add_four]
  · simp only [List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setReg_eq',
      hx8, h32, ne_eq, reduceCtorEq, not_false_eq_true]
    exact (BitVec.ofNat_add src 32).symm
  · simp only [List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setReg_eq',
      hx28, signExtend12_4095, ne_eq, reduceCtorEq, not_false_eq_true]
    exact bv_ofNat_sub (r + 1) 1 (by omega)
  · intro reg h8 h28
    have hneq : ∀ r0, reg ≠ r0 → (reg == r0) = false := fun r0 h => beq_false_of_ne h
    simp only [List.foldl, execInstrBr, MachineState.setPC, MachineState.setReg,
      hneq .x8 h8, hneq .x28 h28, Bool.false_eq_true, ↓reduceIte]
  · simp only [List.foldl, execInstrBr, setPC_mem, setReg_mem]

private theorem copyDigestState_regs (s : MachineState) (srcBase dstBase srcOff dstOff baseIdx : Nat)
    (r : Reg) (hr : r ≠ .x6) :
    (copyDigestState s srcBase dstBase srcOff dstOff baseIdx).regs r = s.regs r := by
  have hne : (r == .x6) = false := beq_false_of_ne hr
  simp only [copyDigestState, setDigestWords, MachineState.setPC, MachineState.setReg,
    MachineState.setMem, hne, Bool.false_eq_true, ↓reduceIte]

private theorem compressScratchNext_regs (s : MachineState) (baseIdx scratch : Nat) (d : Digest)
    (r : Reg) (h5 : r ≠ .x5) (h10 : r ≠ .x10) (h11 : r ≠ .x11) (h12 : r ≠ .x12) (h13 : r ≠ .x13) :
    (compressScratchNext s baseIdx scratch d).regs r = s.regs r := by
  have hneq : ∀ r0, r ≠ r0 → (r == r0) = false := fun r0 h => beq_false_of_ne h
  simp only [compressScratchNext, setDigestWords, MachineState.setPC, MachineState.setReg,
    MachineState.setMem, hneq .x5 h5, hneq .x10 h10, hneq .x11 h11, hneq .x12 h12, hneq .x13 h13,
    Bool.false_eq_true, ↓reduceIte]

/-- Loop invariant for `leafSubroutine`: `remaining` (`1 ≤ remaining ≤ 8`) iterations from
`leafBase + 1` end at `leafLoopFinal state src remaining leafBase d`. -/
private theorem execute_leaf_loop (image : Image) (leafBase : Nat) (allowCoins : Bool)
    (hleaf : HasLeafSub image leafBase) :
    ∀ (remaining : Nat) (hpos : 0 < remaining) (hle : remaining ≤ 8)
      (src : Nat) (state : MachineState)
      (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (leafBase + 1)))
      (hx21 : state.getReg .x21 = BitVec.ofNat 64 scratchCompress)
      (hx8 : state.getReg .x8 = BitVec.ofNat 64 src)
      (hx28 : state.getReg .x28 = BitVec.ofNat 64 remaining)
      (hsrcA : src % 8 = 0)
      (hsrcB : src + 32 * remaining ≤ MEMORY_BYTES)
      (hdisj : ∀ j < remaining, src + 32 * j + 32 ≤ scratchCompress ∨ scratchCompress + 64 ≤ src + 32 * j),
      execute image (remaining * 17) state allowCoins =
        (do
          let d ← leafOracle remaining (readDigest state scratchCompress)
            (fun i => readDigest state (src + 32 * i)) 0
          pure ⟨.unfinished, leafLoopFinal state src remaining leafBase d,
            remaining * (8 + (5 + COMPRESSION_CYCLES) + 3), remaining⟩)
  | 0, hpos, _, _, _, _, _, _, _, _, _, _ => by omega
  | r + 1, _, hle, src, state, hpc, hx21, hx8, hx28, hsrcA, hsrcB, hdisj => by
    have hcopy_slice : HasSlice image (leafBase + 1) (copyDigestInstrs .x8 .x21 0 32) :=
      hasSlice_extract hleaf 1 (by rw [leafSubInstrs, decodeInstrs_length, leafSubWords_len]; decide)
        leafSub_copy
    have hcomp_slice : HasSlice image (leafBase + 9) compressScratchInstrs :=
      hasSlice_extract hleaf 9 (by rw [leafSubInstrs, decodeInstrs_length, leafSubWords_len]; decide)
        leafSub_comp
    have htail_slice : HasSlice image (leafBase + 15)
        [.ADDI .x8 .x8 32#12, .ADDI .x28 .x28 (BitVec.ofNat 12 4095),
         .BNE .x28 .x0 (BitVec.ofNat 13 (8192 - 64)), .JALR .x0 .x1 0#12] :=
      hasSlice_extract hleaf 15 (by rw [leafSubInstrs, decodeInstrs_length, leafSubWords_len]; decide)
        leafSub_tail
    have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
    have hdisj0 := hdisj 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at hdisj0
    -- Step 1: copyDigest (8 steps)
    have hcopy : execute image 8 state allowCoins =
        pure ⟨.unfinished, copyDigestState state src scratchCompress 0 32 (leafBase + 1), 8, 0⟩ :=
      execute_copyDigest image (leafBase + 1) .x8 .x21 0 32 src scratchCompress state allowCoins
        hcopy_slice hpc hx8 hx21 (by decide) (by decide) (by omega) (by decide)
        (by omega) (by decide) (by omega) (by decide) (by omega)
        (by unfold scratchCompress MEMORY_BYTES; omega)
        (by rcases hdisj0 with h | h
            · left; omega
            · right; left; omega)
    set s1 := copyDigestState state src scratchCompress 0 32 (leafBase + 1)
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (leafBase + 9)) := by
      simp only [s1, copyDigestState, setPC_pc']
    have hs1_x21 : s1.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
      simp only [s1, copyDigestState, getReg_setPC', getReg_setReg_ne', setDigestWords_getReg,
        ne_eq, reduceCtorEq, not_false_eq_true, hx21]
    have hs1_low : readDigest s1 scratchCompress = readDigest state scratchCompress := by
      apply readDigest_of_mem_eq_outside s1 state scratchCompress (scratchCompress + 32) (scratchCompress + 64)
        (by unfold scratchCompress; omega) (Or.inl (by omega))
      intro w hout
      exact copyDigestState_getMem_of_outside state src scratchCompress 0 32 (leafBase + 1) w
        (by unfold scratchCompress; omega) hout
    have hs1_hi : readDigest s1 (scratchCompress + 32) = readDigest state src := by
      have h1 : readDigest s1 (scratchCompress + 32) =
          readDigest (setDigestWords state (scratchCompress + 32) (readDigest state src))
            (scratchCompress + 32) := by
        apply readDigest_congr
        intro j hj
        simp only [s1, copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
      rw [h1]
      exact readDigest_setDigestWords_eq state (scratchCompress + 32) (readDigest state src)
        (by unfold scratchCompress; omega)
    -- Step 2: compressScratch (6 steps)
    have hcomp := execute_compressScratch image (leafBase + 9) scratchCompress s1 allowCoins
      hcomp_slice hs1_pc hs1_x21 (by decide) (by unfold scratchCompress MEMORY_BYTES; omega)
    rw [hs1_low, hs1_hi] at hcomp
    -- Step 3: ADDI x8 x8 32, ADDI x28 x28 (-1), BNE x28 x0 (-64) (3 steps)
    have hadd_slice : HasSlice image (leafBase + 15)
        [.ADDI .x8 .x8 32#12, .ADDI .x28 .x28 (BitVec.ofNat 12 4095)] :=
      hasSlice_subslice htail_slice 0 2 (by decide)
    have hiter : ∀ d : Digest,
        let s2 := compressScratchNext s1 (leafBase + 9) scratchCompress d
        let s3 := ([.ADDI .x8 .x8 32#12, .ADDI .x28 .x28 (BitVec.ofNat 12 4095)] : List Instr).foldl
          execInstrBr s2
        let s4 := s3.setPC (BitVec.ofNat 64 (0x1000 + 4 * (if r = 0 then leafBase + 18 else leafBase + 1)))
        execute image 3 s2 allowCoins = pure ⟨.unfinished, s4, 3, 0⟩ ∧
        readDigest s4 scratchCompress = d ∧
        s4.getReg .x8 = BitVec.ofNat 64 (src + 32) ∧
        s4.getReg .x28 = BitVec.ofNat 64 r ∧
        (∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x28 →
          s4.regs reg = state.regs reg) ∧
        (∀ w : Word, (∀ k < 8, w ≠ BitVec.ofNat 64 (scratchCompress + 8 * k)) →
          s4.getMem w = state.getMem w) ∧
        (s4.code = state.code ∧ s4.committed = state.committed ∧
          s4.publicValues = state.publicValues ∧ s4.privateInput = state.privateInput ∧
          s4.inputBufBase = state.inputBufBase) := by
      intro d
      dsimp only
      set s2 := compressScratchNext s1 (leafBase + 9) scratchCompress d
      set s3 := ([.ADDI .x8 .x8 32#12, .ADDI .x28 .x28 (BitVec.ofNat 12 4095)] : List Instr).foldl
        execInstrBr s2
      have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (leafBase + 15)) := by
        simp only [s2, compressScratchNext, setPC_pc']
      have hs2_x8 : s2.getReg .x8 = BitVec.ofNat 64 src := by
        change s2.regs .x8 = _
        rw [compressScratchNext_regs _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
            copyDigestState_regs _ _ _ _ _ _ _ (by decide)]
        exact hx8
      have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 (r + 1) := by
        change s2.regs .x28 = _
        rw [compressScratchNext_regs _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
            copyDigestState_regs _ _ _ _ _ _ _ (by decide)]
        exact hx28
      have h3 := leafStep3_eval s2 leafBase src r hs2_pc hs2_x8 hs2_x28
      change s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (leafBase + 17)) ∧
        s3.getReg .x8 = BitVec.ofNat 64 (src + 32) ∧
        s3.getReg .x28 = BitVec.ofNat 64 r ∧
        (∀ reg : Reg, reg ≠ .x8 → reg ≠ .x28 → s3.regs reg = s2.regs reg) ∧
        s3.mem = s2.mem ∧
        s3.code = s2.code ∧ s3.committed = s2.committed ∧
        s3.publicValues = s2.publicValues ∧ s3.privateInput = s2.privateInput ∧
        s3.inputBufBase = s2.inputBufBase at h3
      have hadd := execute_linear_block image (leafBase + 15)
        [.ADDI .x8 .x8 32#12, .ADDI .x28 .x28 (BitVec.ofNat 12 4095)] s2 allowCoins hadd_slice hs2_pc
        (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl)
        (by intro k hk; have : k = 0 ∨ k = 1 := by simp at hk; omega
            rcases this with rfl | rfl <;> rfl)
      have hfetch_bne : fetch image s3 = some (.base (.BNE .x28 .x0 (BitVec.ofNat 13 (8192 - 64)))) := by
        have hf := fetch_of_hasSlice htail_slice s3 2 (by decide)
          (by simpa [show leafBase + 15 + 2 = leafBase + 17 by omega] using h3.1)
        simpa using hf
      have hbne := execute_step_base image s3 allowCoins (.BNE .x28 .x0 (BitVec.ofNat 13 (8192 - 64)))
        hfetch_bne rfl rfl
      have hbr_eq : execInstrBr s3 (.BNE .x28 .x0 (BitVec.ofNat 13 (8192 - 64))) =
          s3.setPC (BitVec.ofNat 64 (0x1000 + 4 * (if r = 0 then leafBase + 18 else leafBase + 1))) := by
        simp only [execInstrBr, h3.2.2.1, getReg_x0', h3.1, signExtend13_neg64]
        by_cases hr0 : r = 0
        · subst hr0
          simp [pc_add_four, show leafBase + 17 + 1 = leafBase + 18 by omega]
        · have hne : BitVec.ofNat 64 r ≠ 0#64 :=
            bv_ofNat_ne_of_ne (by omega) (by decide) hr0
          simp only [hr0, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]
          rw [pc_sub_4k (leafBase + 17) 16 (by omega)]
          simp [show leafBase + 17 - 16 = leafBase + 1 by omega]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil] at hadd
        rw [show (3 : Nat) = 2 + 1 from rfl, execute_compose_pure hadd, hbne, hbr_eq]
        simp [Execution.charge, instructionCycles]
      · have hm : readDigest (s3.setPC (BitVec.ofNat 64 (0x1000 + 4 * (if r = 0 then leafBase + 18 else leafBase + 1)))) scratchCompress =
            readDigest (setDigestWords s1 scratchCompress d) scratchCompress := by
          apply readDigest_congr
          intro j hj
          simp only [getMem_setPC', MachineState.getMem, h3.2.2.2.2.1]
          rfl
        rw [hm]
        exact readDigest_setDigestWords_eq s1 scratchCompress d (by unfold scratchCompress; omega)
      · exact h3.2.1
      · exact h3.2.2.1
      · intro reg h5 h6 h8 h10 h11 h12 h13 h28
        change s3.regs reg = state.regs reg
        rw [h3.2.2.2.1 reg h8 h28,
            compressScratchNext_regs _ _ _ _ reg h5 h10 h11 h12 h13,
            copyDigestState_regs _ _ _ _ _ _ reg h6]
      · intro w hne8
        change s3.getMem w = state.getMem w
        simp only [MachineState.getMem, h3.2.2.2.2.1]
        change (compressScratchNext s1 (leafBase + 9) scratchCompress d).getMem w = state.getMem w
        simp only [compressScratchNext, getMem_setPC', getMem_setReg']
        rw [setDigestWords_getMem_outside s1 scratchCompress d w (fun j hj => hne8 j (by omega))]
        simp only [s1, copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
        exact setDigestWords_getMem_outside state (scratchCompress + 32) (readDigest state src) w (fun j hj => by
          have heq : scratchCompress + 32 + 8 * j = scratchCompress + 8 * (j + 4) := by omega
          rw [heq]; exact hne8 (j + 4) (by omega))
      · refine ⟨h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2⟩
    -- Combine 1 iteration (8 + 6 + 3 = 17 steps)
    have h17 : execute image 17 state allowCoins =
        (do
          let d ← World.query (.inr (.inl (readDigest state src ++ readDigest state scratchCompress)))
          let s2 := compressScratchNext s1 (leafBase + 9) scratchCompress d
          let s3 := ([.ADDI .x8 .x8 32#12, .ADDI .x28 .x28 (BitVec.ofNat 12 4095)] : List Instr).foldl
            execInstrBr s2
          let s4 := s3.setPC (BitVec.ofNat 64 (0x1000 + 4 * (if r = 0 then leafBase + 18 else leafBase + 1)))
          pure ⟨.unfinished, s4, 8 + (5 + COMPRESSION_CYCLES) + 3, 1⟩) := by
      have h14 : execute image 14 state allowCoins =
          (do
            let d ← World.query (.inr (.inl (readDigest state src ++ readDigest state scratchCompress)))
            pure ⟨.unfinished, compressScratchNext s1 (leafBase + 9) scratchCompress d,
              8 + (5 + COMPRESSION_CYCLES), 1⟩) := by
        rw [show (14 : Nat) = 8 + 6 from rfl, execute_compose_pure hcopy, hcomp]
        simp [bind_assoc, pure_bind, Execution.charge]
      have h14u : ∀ res ∈ support (execute image 14 state allowCoins), res.exit = .unfinished := by
        rw [h14]; intro res hres; simp at hres; rcases hres with ⟨_, _, rfl⟩; rfl
      rw [show (17 : Nat) = 14 + 3 from rfl, execute_compose_bind h14u, h14]
      simp only [bind_assoc, pure_bind]
      congr 1; funext d
      rw [(hiter d).1]
      simp [Execution.charge, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    cases r with
    | zero =>
      rw [Nat.one_mul, h17]
      simp only [leafOracle, Nat.mul_zero, Nat.add_zero, Nat.one_mul, bind_pure, ↓reduceIte]
      congr 1; funext d
      congr 2
      exact leafLoopFinal_eq_step state src leafBase d hx8 hx28
    | succ r' =>
      have h17u : ∀ res ∈ support (execute image 17 state allowCoins), res.exit = .unfinished := by
        rw [h17]; intro res hres; simp at hres; rcases hres with ⟨_, _, rfl⟩; rfl
      rw [show (r' + 2) * 17 = 17 + (r' + 1) * 17 by omega, execute_compose_bind h17u, h17]
      simp only [leafOracle, Nat.mul_zero, Nat.add_zero, bind_assoc, pure_bind,
        Nat.succ_ne_zero, ↓reduceIte]
      congr 1; funext d
      have hd := hiter d
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hd
      set s2 := compressScratchNext s1 (leafBase + 9) scratchCompress d
      set s3 := ([.ADDI .x8 .x8 32#12, .ADDI .x28 .x28 (BitVec.ofNat 12 4095)] : List Instr).foldl
        execInstrBr s2
      set s4 := s3.setPC (BitVec.ofNat 64 (0x1000 + 4 * (leafBase + 1)))
      have hs4_x21 : s4.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
        have h := hd.2.2.2.2.1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        change s4.regs .x21 = _ at h ⊢
        rw [h]; exact hx21
      have ih := execute_leaf_loop image leafBase allowCoins hleaf (r' + 1) (by omega) (by omega)
        (src + 32) s4 rfl hs4_x21 hd.2.2.1 hd.2.2.2.1
        (by omega) (by omega)
        (fun j hj => by
          have h := hdisj (j + 1) (by omega)
          have heq : src + 32 * (j + 1) = src + 32 + 32 * j := by omega
          rwa [heq] at h)
      rw [ih, hd.2.1]
      have hmemOut : ∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          s4.getMem w = state.getMem w := fun w hout =>
        hd.2.2.2.2.2.1 w (fun k hk heq => by
          have hnat := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchCompress; omega)] at hnat
          omega)
      have hread : ∀ j < r' + 1, readDigest s4 (src + 32 + 32 * j) = readDigest state (src + 32 * (j + 1)) := by
        intro j hj
        have hdj := hdisj (j + 1) (by omega)
        have heq : src + 32 + 32 * j = src + 32 * (j + 1) := by omega
        rw [heq]
        exact readDigest_of_mem_eq_outside s4 state (src + 32 * (j + 1))
          scratchCompress (scratchCompress + 64) (by omega) hdj hmemOut
      have hshift : leafOracle (r' + 1) d (fun i => readDigest s4 (src + 32 + 32 * i)) 0 =
          leafOracle (r' + 1) d (fun i => readDigest state (src + 32 * i)) 1 :=
        leafOracle_shift (r' + 1) d 0 _ _ (fun j hj => by simpa [Nat.zero_add] using hread j hj)
      rw [hshift]
      simp only [bind_assoc, pure_bind]
      apply congrArg (fun f => leafOracle (r' + 1) d (fun i => readDigest state (src + 32 * i)) 1 >>= f)
      funext d'
      have hfin := leafLoopFinal_comp state s4 src r' leafBase d'
        hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2 (hread r' (by omega))
      simp only [Execution.charge]
      have hc : 8 + (5 + COMPRESSION_CYCLES) + 3 + (r' + 1) * (8 + (5 + COMPRESSION_CYCLES) + 3) =
          (r' + 2) * (8 + (5 + COMPRESSION_CYCLES) + 3) := by ring
      have hq : 1 + (r' + 1) = r' + 2 := by omega
      exact congrArg pure (by rw [hfin, hc, hq])

/-- Full refinement of `leafSubroutine`: `138` steps, `250` cycles, `8` compression calls,
computing `leafOracle 8 salt blocks 0` and returning to `retIdx` with `LeafPost`. -/
theorem execute_leafSubroutine (image : Image) (leafBase src retIdx : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hleaf : HasLeafSub image leafBase)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * leafBase))
    (hx1 : state.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 src)
    (hsrcA : src % 8 = 0)
    (hsrcB : src + 256 ≤ MEMORY_BYTES)
    (hdisj : src + 256 ≤ scratchCompress ∨ scratchCompress + 64 ≤ src) :
    ∃ fin : Digest → MachineState,
      (∀ d, LeafPost state src retIdx d (fin d)) ∧
      execute image leafStepCount state allowCoins =
        (do
          let d ← leafOracle 8 (readDigest state scratchCompress)
            (fun i => readDigest state (src + 32 * i)) 0
          pure ⟨.unfinished, fin d, leafCycleCount, 8⟩) := by
  have hhead_slice : HasSlice image leafBase [.ADDI .x28 .x0 8#12] :=
    hasSlice_extract hleaf 0 (by rw [leafSubInstrs, decodeInstrs_length, leafSubWords_len]; decide)
      leafSub_head
  have htail_slice : HasSlice image (leafBase + 15)
      [.ADDI .x8 .x8 32#12, .ADDI .x28 .x28 (BitVec.ofNat 12 4095),
       .BNE .x28 .x0 (BitVec.ofNat 13 (8192 - 64)), .JALR .x0 .x1 0#12] :=
    hasSlice_extract hleaf 15 (by rw [leafSubInstrs, decodeInstrs_length, leafSubWords_len]; decide)
      leafSub_tail
  -- Step 0: ADDI x28 x0 8
  have hstep0 := execute_step_base image state allowCoins (.ADDI .x28 .x0 8#12)
    (by simpa using fetch_of_hasSlice hhead_slice state 0 (by decide) hpc) rfl rfl
  set s0 := execInstrBr state (.ADDI .x28 .x0 8#12)
  have hs0_pc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * (leafBase + 1)) := by
    simp [s0, execInstrBr, hpc, pc_add_four]
  have hs0_x21 : s0.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    simp [s0, execInstrBr, hx21]
  have hs0_x8 : s0.getReg .x8 = BitVec.ofNat 64 src := by
    simp [s0, execInstrBr, hx8]
  have hs0_x28 : s0.getReg .x28 = 8#64 := by
    simp [s0, execInstrBr, signExtend12_ofNat_lt 8 (by omega)]
  have hs0_mem : s0.mem = state.mem := by simp [s0, execInstrBr, setPC_mem, setReg_mem]
  have hs0_rd : ∀ addr, readDigest s0 addr = readDigest state addr := fun addr => by
    simp [readDigest, MachineState.getMem, hs0_mem]
  -- Loop: 8 * 17 = 136 steps
  have hloop := execute_leaf_loop image leafBase allowCoins hleaf 8 (by omega) (by omega)
    src s0 hs0_pc hs0_x21 hs0_x8 hs0_x28 hsrcA (by omega)
    (fun j hj => by rcases hdisj with h | h <;> [left; right] <;> omega)
  simp only [hs0_rd] at hloop
  -- Return: JALR x0 x1 0
  let fin : Digest → MachineState := fun d =>
    (leafLoopFinal s0 src 8 leafBase d).setPC (BitVec.ofNat 64 (0x1000 + 4 * retIdx))
  have hjalr : ∀ d, execute image 1 (leafLoopFinal s0 src 8 leafBase d) allowCoins =
      pure ⟨.unfinished, fin d, 1, 0⟩ := by
    intro d
    have hpc18 : (leafLoopFinal s0 src 8 leafBase d).pc = BitVec.ofNat 64 (0x1000 + 4 * (leafBase + 18)) := rfl
    have hf := fetch_of_hasSlice htail_slice (leafLoopFinal s0 src 8 leafBase d) 3 (by decide)
      (by simpa [show leafBase + 15 + 3 = leafBase + 18 by omega] using hpc18)
    have hs := execute_step_base image (leafLoopFinal s0 src 8 leafBase d) allowCoins (.JALR .x0 .x1 0#12)
      (by simpa using hf) rfl rfl
    rw [hs]
    have hx1' : (leafLoopFinal s0 src 8 leafBase d).getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
      simp only [leafLoopFinal, s0, execInstrBr, getReg_setPC', getReg_setReg_ne', setDigestWords_getReg,
        ne_eq, reduceCtorEq, not_false_eq_true, hx1]
    have heven : 0x1000 + 4 * retIdx = 2 * (0x800 + 2 * retIdx) := by omega
    have hse0 : signExtend12 0#12 = 0#64 := by decide
    have hmask : (BitVec.ofNat 64 (0x1000 + 4 * retIdx) + 0#64) &&& ~~~1#64 =
        BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
      rw [BitVec.add_zero, heven]
      exact bv_and_not_one_of_even (0x800 + 2 * retIdx) (by omega)
    have hsetx0 : (leafLoopFinal s0 src 8 leafBase d).setReg .x0
        ((leafLoopFinal s0 src 8 leafBase d).pc + 4) = leafLoopFinal s0 src 8 leafBase d := by
      cases leafLoopFinal s0 src 8 leafBase d; simp [MachineState.setReg]
    simp only [execInstrBr, hse0, hx1', hmask, hsetx0, instructionCycles, fin]
  refine ⟨fin, ?_, ?_⟩
  · intro d
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · have hfin_eq : readDigest (fin d) scratchCompress =
          readDigest (setDigestWords (setDigestWords s0 (scratchCompress + 32)
            (readDigest s0 (src + 32 * 7))) scratchCompress d) scratchCompress := by
        apply readDigest_congr
        intro j hj
        simp only [fin, leafLoopFinal, getMem_setPC', getMem_setReg']
      rw [hfin_eq]
      exact readDigest_setDigestWords_eq _ scratchCompress d (by unfold scratchCompress; omega)
    · simp only [fin, leafLoopFinal, getReg_setPC', getReg_setReg_ne', getReg_setReg_eq',
        ne_eq, reduceCtorEq, not_false_eq_true]
    · intro r h5 h6 h8 h10 h11 h12 h13 h28
      simp only [fin, leafLoopFinal, s0, execInstrBr, getReg_setPC', getReg_setReg_ne', setDigestWords_getReg,
        ne_eq, h5, h6, h8, h10, h11, h12, h13, h28, not_false_eq_true]
    · intro w hout
      simp only [fin, leafLoopFinal, getMem_setPC', getMem_setReg']
      rw [setDigestWords_getMem_of_outside _ scratchCompress d w
        (by unfold scratchCompress; omega) (by omega),
        setDigestWords_getMem_of_outside _ (scratchCompress + 32) _ w
        (by unfold scratchCompress; omega) (by omega)]
      simp [MachineState.getMem, hs0_mem]
  · have hloopU : ∀ r ∈ support (execute image (8 * 17) s0 allowCoins), r.exit = .unfinished := by
      rw [hloop]; intro r hr; simp at hr; rcases hr with ⟨_, _, rfl⟩; rfl
    rw [leafStepCount, Nat.add_assoc, execute_compose_pure hstep0,
        execute_compose_bind hloopU, hloop]
    simp only [bind_assoc, pure_bind]
    congr 1; funext d
    rw [hjalr d]
    simp [Execution.charge, instructionCycles, leafCycleCount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-! ## 4. Horner Rule Bridge & `gfMulSub` → `GF256.mul` (`0` Compression Calls) -/

theorem ofLimbs_eq_wordsToDigest (w0 w1 w2 w3 : BitVec 64) :
    ofLimbs w0 w1 w2 w3 = wordsToDigest w0 w1 w2 w3 := rfl

/-- Single MSB-first Horner step in `GF(2^256)`: `acc ↦ acc * X + (if bit then a else 0)`. -/
def hornerStep (a acc : GF256) (bit : Bool) : GF256 :=
  let m := GF256.mulX acc
  if bit then GF256.add m a else m

/-- Top `t` bits of `b : BitVec 256` as an element of `GF(2^256)`. -/
def bPrefix (b : BitVec 256) (t : Nat) : GF256 :=
  ⟨BitVec.ofNat 256 (b.toNat >>> (256 - t))⟩

theorem bPrefix_zero (b : BitVec 256) : bPrefix b 0 = 0 := by
  rw [GF256.zero_eq]
  unfold bPrefix
  have h : b.toNat >>> 256 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt b.isLt
  simp [h]

theorem bPrefix_256 (b : BitVec 256) : bPrefix b 256 = ⟨b⟩ := by
  unfold bPrefix
  simp [BitVec.ofNat_toNat]

private theorem bPrefix_step (b : BitVec 256) (t : Nat) (ht : t < 256) :
    bPrefix b (t + 1) =
      bPrefix b t * ⟨BitVec.ofNat 256 2⟩ + (if b.getLsbD (255 - t) then 1 else 0) := by
  rw [← GF256.mulX_eq_mul_two]
  have hlt : b.toNat >>> (256 - t) < 2 ^ 255 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 256 = 2 ^ 255 * 2 ^ 1 := by norm_num
    have hle : 1 ≤ 256 - t := by omega
    have hpow2 : 2 ^ 1 ≤ 2 ^ (256 - t) := Nat.pow_le_pow_right (by omega) hle
    have hlt2 : b.toNat < 2 ^ 255 * 2 ^ (256 - t) := by
      calc b.toNat < 2 ^ 256 := b.isLt
        _ = 2 ^ 255 * 2 ^ 1 := hpow
        _ ≤ 2 ^ 255 * 2 ^ (256 - t) := Nat.mul_le_mul_left _ hpow2
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 hlt2
  have hmsb : (bPrefix b t).bits.msb = false := by
    unfold bPrefix
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
    simp only [show 255 < 256 by omega, decide_true, Bool.true_and]
    have hdiv : (b.toNat >>> (256 - t)) / 2 ^ 255 = 0 := Nat.div_eq_of_lt hlt
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    rfl
  have hmulX : GF256.mulX (bPrefix b t) = ⟨(bPrefix b t).bits <<< 1⟩ := by
    unfold GF256.mulX; simp [hmsb]
  rw [hmulX, GF256.add_eq, GF256.one_eq, GF256.zero_eq]
  apply congrArg GF256.mk
  apply BitVec.eq_of_toNat_eq
  unfold bPrefix
  have hsub : 256 - t = (255 - t) + 1 := by omega
  have hsub' : 256 - (t + 1) = 255 - t := by omega
  have hdiv2 : b.toNat >>> (255 - t) = 2 * (b.toNat >>> (256 - t)) +
      (if b.getLsbD (255 - t) then 1 else 0) := by
    rw [hsub, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ, ← Nat.div_div_eq_div_mul]
    rw [BitVec.getLsbD_eq_getElem (by omega)]
    have hbit : b[255 - t] = ((b.toNat / 2 ^ (255 - t)) % 2 == 1) := by
      change b.toNat.testBit (255 - t) = _
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rfl
    rw [hbit]
    have hmod : (b.toNat / 2 ^ (255 - t)) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hdivmod := Nat.div_add_mod (b.toNat / 2 ^ (255 - t)) 2
    cases h : (b.toNat / 2 ^ (255 - t)) % 2 with
    | zero => simp [h]; omega
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp [h]; omega
  have hlt1 : b.toNat >>> (256 - t) < 2 ^ 256 := lt_trans hlt (by decide)
  have hlt2 : 2 * (b.toNat >>> (256 - t)) < 2 ^ 256 := by
    have : 2 * 2 ^ 255 = 2 ^ 256 := by norm_num
    omega
  have h0bv : (0 : BitVec 256).toNat = 0 := rfl
  have h1bv : (1 : BitVec 256).toNat = 1 := rfl
  cases hb : b.getLsbD (255 - t) with
  | false =>
    rw [hb] at hdiv2
    simp only [Bool.false_eq_true, ↓reduceIte, hsub', BitVec.toNat_ofNat, BitVec.toNat_xor,
      BitVec.toNat_shiftLeft, h0bv, Nat.xor_zero, Nat.shiftLeft_eq, pow_one] at hdiv2 ⊢
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : b.toNat >>> (255 - t) < 2 ^ 256),
      Nat.mod_eq_of_lt (by omega)]
    omega
  | true =>
    rw [hb] at hdiv2
    simp only [↓reduceIte, hsub', BitVec.toNat_ofNat, BitVec.toNat_xor,
      BitVec.toNat_shiftLeft, h1bv, Nat.shiftLeft_eq, pow_one] at hdiv2 ⊢
    rw [Nat.mod_eq_of_lt hlt1,
      Nat.mod_eq_of_lt (by omega : b.toNat >>> (255 - t) < 2 ^ 256),
      Nat.mod_eq_of_lt (by omega)]
    have heven : (b.toNat >>> (256 - t)) * 2 ^^^ 1 = (b.toNat >>> (256 - t)) * 2 + 1 := by
      have h0 : ((b.toNat >>> (256 - t)) * 2) % 2 = 0 := by omega
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero => simp [Nat.testBit_xor, Nat.testBit_zero, h0]
      | succ j =>
        have h1j : (1 : Nat).testBit (j + 1) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by
            calc 1 < 2 := by omega
              _ = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega))
          simp [this]
        have haddj : ((b.toNat >>> (256 - t)) * 2 + 1).testBit (j + 1) =
            ((b.toNat >>> (256 - t)) * 2).testBit (j + 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_succ']
          have h1 : ((b.toNat >>> (256 - t)) * 2 + 1) / (2 * 2 ^ j) =
              ((b.toNat >>> (256 - t)) * 2) / (2 * 2 ^ j) := by
            rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            have hA : ((b.toNat >>> (256 - t)) * 2 + 1) / 2 = (b.toNat >>> (256 - t)) := by omega
            have hB : ((b.toNat >>> (256 - t)) * 2) / 2 = (b.toNat >>> (256 - t)) := by omega
            rw [hA, hB]
          rw [h1]
        simp [Nat.testBit_xor, h1j, haddj]
    rw [heven]
    omega

theorem hornerStep_bPrefix (a : GF256) (b : BitVec 256) (t : Nat) (ht : t < 256) :
    hornerStep a (a * bPrefix b t) (b.getLsbD (255 - t)) = a * bPrefix b (t + 1) := by
  unfold hornerStep
  rw [bPrefix_step b t ht, mul_add, GF256.mulX_eq_mul_two]
  cases b.getLsbD (255 - t)
  · simp [mul_assoc]
  · simp only [↓reduceIte, mul_one]
    rw [← GF256.add_eq, mul_assoc]

end CommitGolfCandidate.VcrSubBasic
