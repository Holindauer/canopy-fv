import CommitGolfCandidate.Execution
import CommitGolfCandidate.Properties
import CommitGolfCandidate.CanopyVCRSpec

/-! # Reusable RV64IM Slice Execution & Digest Helpers

Provides generic, image-independent execution lemmas for decoded RV64IM instruction
slices (`HasSlice`), single-step pure / compression-ECALL / halt transitions, straight-line
block composition, little-endian 4-word digest read/write lemmas, and the read-only
BaseFold twiddle table invariant (`HasTwiddles`) at `x2 = dataBase`. -/

namespace CommitGolfCandidate.Rv64Slice

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.CanopyVCRSpec

/-! ## 1. Decoded Instruction Slices (`HasSlice`) -/

/-- `image` contains the exact base RV64IM instruction list `instrs` starting at word index `baseIdx`. -/
def HasSlice (image : Image) (baseIdx : Nat) (instrs : List Instr) : Prop :=
  baseIdx + instrs.length ≤ image.code.length ∧
  image.code.length ≤ 4096 ∧
  ∀ i < instrs.length,
    (image.code[baseIdx + i]?).bind decodeInstruction =
      some (.base ((instrs[i]?).getD .EBREAK))

theorem hasSlice_of_words (image : Image) (baseIdx : Nat)
    (words : List (BitVec 32)) (instrs : List Instr)
    (hlen : words.length = instrs.length)
    (hcodeLen : image.code.length ≤ 4096)
    (hbound : baseIdx + instrs.length ≤ image.code.length)
    (hslice : (image.code.drop baseIdx).take instrs.length = words)
    (hdec : words.map decodeInstruction = instrs.map (fun i => some (.base i))) :
    HasSlice image baseIdx instrs := by
  refine ⟨hbound, hcodeLen, fun i hi => ?_⟩
  have hcode : image.code[baseIdx + i]? = words[i]? := by
    have h := congrArg (fun l => l[i]?) hslice
    simp only [List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop] at h
    exact h
  rw [hcode]
  have hd := congrArg (fun l => l[i]?) hdec
  simp only [List.getElem?_map] at hd
  have hiW : i < words.length := by omega
  rw [List.getElem?_eq_getElem hiW, List.getElem?_eq_getElem hi] at hd ⊢
  simpa using hd

theorem hasSlice_subslice {image : Image} {baseIdx : Nat} {instrs : List Instr}
    (h : HasSlice image baseIdx instrs) (off len : Nat) (hle : off + len ≤ instrs.length) :
    HasSlice image (baseIdx + off) ((instrs.drop off).take len) := by
  have hb := h.1
  have hsubLen : ((instrs.drop off).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  refine ⟨by omega, h.2.1, fun i hi => ?_⟩
  rw [hsubLen] at hi
  have hi' : off + i < instrs.length := by omega
  have h1 := h.2.2 (off + i) hi'
  rw [Nat.add_assoc]
  rw [h1]
  simp only [List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop]

theorem fetch_of_hasSlice {image : Image} {baseIdx : Nat} {instrs : List Instr}
    (h : HasSlice image baseIdx instrs) (state : MachineState) (i : Nat) (hi : i < instrs.length)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + i))) :
    fetch image state = some (.base ((instrs[i]?).getD .EBREAK)) := by
  have hb := h.1
  have hc := h.2.1
  have hpcNat : state.pc.toNat = 0x1000 + 4 * (baseIdx + i) := by
    rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  rw [fetch, hpcNat]
  have hcond : 0x1000 ≤ 0x1000 + 4 * (baseIdx + i) ∧
      (0x1000 + 4 * (baseIdx + i) - 0x1000) % 4 = 0 := by omega
  simp only [hcond, and_self, ↓reduceIte]
  have hq : (0x1000 + 4 * (baseIdx + i) - 0x1000) / 4 = baseIdx + i := by omega
  rw [hq]
  have hd := h.2.2 i hi
  cases hw : image.code[baseIdx + i]? with
  | none => simp [hw] at hd
  | some w => simpa [hw] using hd

/-! ## 2. Basic `MachineState` & `BitVec` Helpers -/

theorem pc_add_four (a : Nat) :
    BitVec.ofNat 64 (0x1000 + 4 * a) + 4 = BitVec.ofNat 64 (0x1000 + 4 * (a + 1)) := by
  change BitVec.ofNat 64 (0x1000 + 4 * a) + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem pc_add_k (a k : Nat) :
    BitVec.ofNat 64 (0x1000 + 4 * a) + BitVec.ofNat 64 (4 * k) =
      BitVec.ofNat 64 (0x1000 + 4 * (a + k)) := by
  rw [← BitVec.ofNat_add]
  congr 1; omega

theorem getReg_setMem (state : MachineState) (a v : Word) (r : Reg) :
    (state.setMem a v).getReg r = state.getReg r := by
  cases r <;> rfl

theorem getMem_setMem (state : MachineState) (a v q : Word) :
    (state.setMem a v).getMem q = if q = a then v else state.getMem q := by
  simp [MachineState.getMem, MachineState.setMem]

theorem setPC_mem (state : MachineState) (pc' : Word) :
    (state.setPC pc').mem = state.mem := rfl

theorem setReg_mem (state : MachineState) (r : Reg) (v : Word) :
    (state.setReg r v).mem = state.mem := by
  cases r <;> rfl

theorem accessValid_eight (addr : Word) (halign : addr.toNat % 8 = 0)
    (hbound : addr.toNat + 8 ≤ MEMORY_BYTES) :
    accessValid addr 8 = true := by
  simp [accessValid, rangeValid, halign, hbound]

theorem rangeValid_of_le (addr : Word) (bytes : Nat) (h : addr.toNat + bytes ≤ MEMORY_BYTES) :
    rangeValid addr bytes = true := by
  simp [rangeValid, h]

/-! ## 3. Single-Step Execution Theorems -/

/-- Predicate for ordinary (non-ECALL, non-EBREAK, non-pseudo) base instructions. -/
def IsOrdinaryBase : Instr → Bool
  | .ECALL | .EBREAK | .CSRS _ _ | .LI _ _ | .MV _ _ | .NOP => false
  | _ => true

/-- Execute one non-`ECALL`, non-pseudo base instruction when `memoryArgumentsValid` holds. -/
theorem execute_step_base (image : Image) (state : MachineState) (allowCoins : Bool)
    (ins : Instr)
    (hfetch : fetch image state = some (.base ins))
    (hordBase : IsOrdinaryBase ins = true)
    (hmem : memoryArgumentsValid state ins = true) :
    execute image 1 state allowCoins =
      pure ⟨.unfinished, execInstrBr state ins, instructionCycles (.base ins), 0⟩ := by
  have hord : ordinaryStep state (.base ins) = some (execInstrBr state ins) := by
    cases ins <;> first | (simp [IsOrdinaryBase] at hordBase; done) | simp [ordinaryStep, hmem]
  cases ins <;> first
    | (simp [IsOrdinaryBase] at hordBase; done)
    | simp [execute, hfetch, hord, Execution.charge]

/-- Execute one `HALT` `ECALL` (`x5 = 1`, `x10 = 0` → `.success`, `x10 ≠ 0` → `.failure`). -/
theorem execute_step_halt (image : Image) (state : MachineState) (allowCoins : Bool)
    (hfetch : fetch image state = some (.base .ECALL))
    (hx5 : state.getReg .x5 = 1) :
    execute image 1 state allowCoins =
      pure ⟨if state.getReg .x10 = 0 then .success else .failure, state, 1, 0⟩ := by
  simp [execute, hfetch, hx5]

/-- Execute one compression `ECALL` (`x5 = 0`, `x10 = src`, `x11 = 64`, `x12 = dst`, `x13 = 0`). -/
theorem execute_step_compress (image : Image) (state : MachineState) (allowCoins : Bool)
    (src dst : Nat)
    (hfetch : fetch image state = some (.base .ECALL))
    (hx5 : state.getReg .x5 = 0)
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 src)
    (hx11 : state.getReg .x11 = 64)
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 dst)
    (hx13 : state.getReg .x13 = 0)
    (hsrcA : src % 8 = 0) (hsrcB : src + 64 ≤ MEMORY_BYTES)
    (hdstA : dst % 8 = 0) (hdstB : dst + 32 ≤ MEMORY_BYTES) :
    execute image 1 state allowCoins =
      (do
        let answer ← World.query (.inr (.inl (readBuffer state src 64)))
        pure ⟨.unfinished, writeBits state (BitVec.ofNat 64 dst) answer, COMPRESSION_CYCLES, 1⟩) := by
  have hsrcLt : src < 2 ^ 64 := by unfold MEMORY_BYTES at hsrcB; omega
  have hdstLt : dst < 2 ^ 64 := by unfold MEMORY_BYTES at hdstB; omega
  have hx11n : (state.getReg .x11).toNat = 64 := by rw [hx11]; rfl
  have hx13n : (state.getReg .x13).toNat = 0 := by rw [hx13]; rfl
  have hsrcToNat : (BitVec.ofNat 64 src).toNat = src := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrcLt]
  have hdstToNat : (BitVec.ofNat 64 dst).toNat = dst := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdstLt]
  have hOI : oracleInput state = some (.inl (readBuffer state src 64)) := by
    have hrvS : rangeValid (BitVec.ofNat 64 src) 64 = true := by
      simp [rangeValid, hsrcToNat, hsrcB]
    have hrvD : rangeValid (BitVec.ofNat 64 dst) 32 = true := by
      simp [rangeValid, hdstToNat, hdstB]
    have hbuf : BitVec.ofNat COMPRESSION_INPUT_LENGTH (readBuffer state src 64).toNat =
        readBuffer state src 64 := by
      have h512 : BitVec.ofNat 512 (readBuffer state src 64).toNat =
          BitVec.setWidth 512 (readBuffer state src 64) :=
        BitVec.ofNat_toNat 512 (readBuffer state src 64)
      exact h512.trans (BitVec.setWidth_eq (readBuffer state src 64))
    dsimp only [oracleInput]
    rw [hx13n, hx10, hx11n, hx12]
    dsimp only [COMPRESSION_INPUT_LENGTH, COMPRESSION_OUTPUT_LENGTH]
    simp only [↓reduceIte, hsrcToNat, hdstToNat, hsrcA, hdstA, hrvS, hrvD,
      Nat.zero_le, and_self]
    exact congrArg (fun x => some (Sum.inl x)) hbuf
  conv_lhs => unfold execute
  rw [hfetch]
  simp only [hx5, ↓reduceIte, hOI, hx12, execute, writeOracleAnswer, oracleCycles,
    Execution.charge, pure_bind, bind_pure_comp, map_eq_bind_pure_comp, Function.comp_apply,
    Nat.add_zero]

/-! ## 4. Composing Consecutive Execution Steps -/

/-- Compose a pure unfinished execution of `s1` steps with `s2` remaining steps. -/
theorem execute_compose_pure {image : Image} {s1 s2 : Nat} {state state1 : MachineState}
    {allowCoins : Bool} {cyc1 : Nat}
    (h1 : execute image s1 state allowCoins = pure ⟨.unfinished, state1, cyc1, 0⟩) :
    execute image (s1 + s2) state allowCoins =
      (do
        let res ← execute image s2 state1 allowCoins
        pure (res.charge cyc1 0)) := by
  rw [execute_add, h1, pure_bind]
  simp [resume]

/-- Compose any unfinished oracle execution of `s1` steps with `s2` remaining steps. -/
theorem execute_compose_bind {image : Image} {s1 s2 : Nat} {state : MachineState}
    {allowCoins : Bool}
    (h1 : ∀ r ∈ support (execute image s1 state allowCoins), r.exit = .unfinished) :
    execute image (s1 + s2) state allowCoins =
      (do
        let r1 ← execute image s1 state allowCoins
        let r2 ← execute image s2 r1.state allowCoins
        pure (r2.charge r1.cycles r1.oracleCalls)) := by
  rw [execute_add]
  apply bind_congr_of_forall_mem_support
  intro r hr
  simp [resume, h1 r hr]

/-! ## 5. Linear 1-Cycle Pure Straight-Line Block Execution -/

/-- Predicate for 1-cycle non-branching base instructions (`pc' = pc + 4`, `cycles = 1`). -/
def IsLinearOneCycle : Instr → Bool
  | .ADDI .. | .XORI .. | .ANDI .. | .SLLI .. | .SRLI .. | .SRAI ..
  | .ADD .. | .SUB .. | .XOR .. | .OR .. | .AND .. | .SLL .. | .SRL ..
  | .LD .. | .SD .. => true
  | _ => false

theorem execInstrBr_pc_of_linear (state : MachineState) (ins : Instr)
    (h : IsLinearOneCycle ins = true) :
    (execInstrBr state ins).pc = state.pc + 4 := by
  cases ins <;> first
    | (simp [IsLinearOneCycle] at h; done)
    | simp [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem]

theorem instructionCycles_of_linear (ins : Instr) (h : IsLinearOneCycle ins = true) :
    instructionCycles (.base ins) = 1 := by
  cases ins <;> first
    | (simp [IsLinearOneCycle] at h; done)
    | rfl

private theorem isOrdinaryBase_of_linear (ins : Instr) (h : IsLinearOneCycle ins = true) :
    IsOrdinaryBase ins = true := by
  cases ins <;> simp [IsLinearOneCycle, IsOrdinaryBase] at h ⊢

theorem execute_linear_block (image : Image) (baseIdx : Nat) (instrs : List Instr)
    (state : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx instrs)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hlin : ∀ ins ∈ instrs, IsLinearOneCycle ins = true)
    (hmem : ∀ i (hi : i < instrs.length),
      memoryArgumentsValid ((instrs.take i).foldl execInstrBr state) instrs[i] = true) :
    execute image instrs.length state allowCoins =
      pure ⟨.unfinished, instrs.foldl execInstrBr state, instrs.length, 0⟩ := by
  induction instrs generalizing baseIdx state with
  | nil =>
    simp [execute]
  | cons ins rest ih =>
    have hlin0 : IsLinearOneCycle ins = true := hlin ins List.mem_cons_self
    have hfetch0 : fetch image state = some (.base ins) := by
      have hf := fetch_of_hasSlice hslice state 0 (by simp) (by simpa using hpc)
      simpa using hf
    have hmem0 : memoryArgumentsValid state ins = true := by
      have hm := hmem 0 (by simp)
      simpa using hm
    have hord0 := isOrdinaryBase_of_linear ins hlin0
    have hstep0 : execute image 1 state allowCoins =
        pure ⟨.unfinished, execInstrBr state ins, 1, 0⟩ := by
      have hs := execute_step_base image state allowCoins ins hfetch0 hord0 hmem0
      rwa [instructionCycles_of_linear ins hlin0] at hs
    have hrestSlice : HasSlice image (baseIdx + 1) rest := by
      have hsub := hasSlice_subslice hslice 1 rest.length (by simp; omega)
      simpa using hsub
    have hpc1 : (execInstrBr state ins).pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 1)) := by
      rw [execInstrBr_pc_of_linear state ins hlin0, hpc, pc_add_four]
    have hmemRest : ∀ i (hi : i < rest.length),
        memoryArgumentsValid ((rest.take i).foldl execInstrBr (execInstrBr state ins)) rest[i] = true := by
      intro i hi
      have hm := hmem (i + 1) (by simp; omega)
      simpa [List.take_succ_cons, List.foldl_cons] using hm
    have hrest := ih (baseIdx + 1) (execInstrBr state ins) hrestSlice hpc1
      (fun x hx => hlin x (List.mem_cons_of_mem _ hx)) hmemRest
    have hlen : (ins :: rest).length = 1 + rest.length := by simp [Nat.add_comm]
    rw [hlen, execute_compose_pure hstep0, hrest, pure_bind]
    simp [Execution.charge, List.foldl_cons, Nat.add_comm]

/-! ## 6. 4-Word Aligned Digest Helpers (`wordsToDigest`, `digestWord`, `setDigestWords`) -/

/-- Assemble a 256-bit digest from four little-endian 64-bit limbs. -/
def wordsToDigest (w0 w1 w2 w3 : Word) : Digest :=
  ((w3 ++ w2) ++ w1) ++ w0

/-- Extract the `j`-th 64-bit little-endian limb of a 256-bit digest (`j < 4`). -/
def digestWord (d : Digest) (j : Nat) : Word :=
  d.extractLsb' (64 * j) 64

/-- Write the four 64-bit limbs of `d` to `[addr, addr + 32)`. -/
def setDigestWords (state : MachineState) (addr : Nat) (d : Digest) : MachineState :=
  (((state.setMem (BitVec.ofNat 64 addr) (digestWord d 0)).setMem
      (BitVec.ofNat 64 (addr + 8)) (digestWord d 1)).setMem
      (BitVec.ofNat 64 (addr + 16)) (digestWord d 2)).setMem
      (BitVec.ofNat 64 (addr + 24)) (digestWord d 3)

theorem wordsToDigest_digestWord (d : Digest) :
    wordsToDigest (digestWord d 0) (digestWord d 1) (digestWord d 2) (digestWord d 3) = d := by
  unfold wordsToDigest digestWord
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

theorem digestWord_xor (a b : Digest) (j : Nat) :
    digestWord (a ^^^ b) j = digestWord a j ^^^ digestWord b j := by
  unfold digestWord
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem digestWord_wordsToDigest (w0 w1 w2 w3 : Word) :
    digestWord (wordsToDigest w0 w1 w2 w3) 0 = w0 ∧
    digestWord (wordsToDigest w0 w1 w2 w3) 1 = w1 ∧
    digestWord (wordsToDigest w0 w1 w2 w3) 2 = w2 ∧
    digestWord (wordsToDigest w0 w1 w2 w3) 3 = w3 := by
  unfold digestWord wordsToDigest
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact BitVec.extractLsb'_append_eq_right
  · exact (BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 64)).trans
      BitVec.extractLsb'_append_eq_right
  · exact (BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 128)).trans
      ((BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 64)).trans
        BitVec.extractLsb'_append_eq_right)
  · exact (BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 192)).trans
      ((BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 128)).trans
        BitVec.extractLsb'_append_eq_left)

theorem digestWord_ofNat_small (v : Nat) (hv : v < 2 ^ 64) :
    digestWord (BitVec.ofNat 256 v) 0 = BitVec.ofNat 64 v ∧
    digestWord (BitVec.ofNat 256 v) 1 = 0 ∧
    digestWord (BitVec.ofNat 256 v) 2 = 0 ∧
    digestWord (BitVec.ofNat 256 v) 3 = 0 := by
  unfold digestWord BitVec.extractLsb'
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mul_zero, Nat.shiftRight_zero,
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 256), Nat.mod_eq_of_lt hv]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 256)]
    rw [Nat.div_eq_of_lt (by omega : v < 2 ^ 64)]; rfl
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 256)]
    rw [Nat.div_eq_of_lt (by omega : v < 2 ^ 128)]; rfl
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 256)]
    rw [Nat.div_eq_of_lt (by omega : v < 2 ^ 192)]; rfl

theorem setDigestWords_getMem_eq (state : MachineState) (addr : Nat) (d : Digest)
    (hbound : addr + 32 ≤ 2 ^ 64) (j : Nat) (hj : j < 4) :
    (setDigestWords state addr d).getMem (BitVec.ofNat 64 (addr + 8 * j)) = digestWord d j := by
  unfold setDigestWords
  have hne : ∀ a b : Nat, a < 4 → b < 4 → a ≠ b →
      BitVec.ofNat 64 (addr + 8 * a) ≠ BitVec.ofNat 64 (addr + 8 * b) := by
    intro a b ha hb hab h
    have hn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : addr + 8 * a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : addr + 8 * b < 2 ^ 64)] at hn
    omega
  have h01 := hne 0 1 (by omega) (by omega) (by omega)
  have h02 := hne 0 2 (by omega) (by omega) (by omega)
  have h03 := hne 0 3 (by omega) (by omega) (by omega)
  have h12 := hne 1 2 (by omega) (by omega) (by omega)
  have h13 := hne 1 3 (by omega) (by omega) (by omega)
  have h23 := hne 2 3 (by omega) (by omega) (by omega)
  simp only [Nat.reduceMul, Nat.add_zero] at h01 h02 h03 h12 h13 h23
  interval_cases j <;> simp [h01, h02, h03, h12, h13, h23]

theorem setDigestWords_getMem_outside (state : MachineState) (addr : Nat) (d : Digest)
    (q : Word)
    (hq : ∀ j < 4, q ≠ BitVec.ofNat 64 (addr + 8 * j)) :
    (setDigestWords state addr d).getMem q = state.getMem q := by
  unfold setDigestWords
  have h0 := hq 0 (by omega)
  have h1 := hq 1 (by omega)
  have h2 := hq 2 (by omega)
  have h3 := hq 3 (by omega)
  simp only [Nat.reduceMul, Nat.add_zero] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]

theorem setDigestWords_getReg (state : MachineState) (addr : Nat) (d : Digest) (r : Reg) :
    (setDigestWords state addr d).getReg r = state.getReg r := by
  simp [setDigestWords, getReg_setMem]

/-! ## 7. Read-Only Twiddle Table Invariant (`twiddleTable` at `x2 = dataBase`) -/

/-- State `state` holds the 60 BaseFold twiddles at `dataBase + 8*k` (`k < 60`) and `x2 = dataBase`. -/
def HasTwiddles (image : Image) (state : MachineState) : Prop :=
  state.getReg .x2 = BitVec.ofNat 64 (dataBase image) ∧
  ∀ k < 60,
    state.getMem (BitVec.ofNat 64 (dataBase image + 8 * k)) =
      BitVec.ofNat 64 ((twiddleTable[k]?).getD 0)

theorem twiddleTable_eq_bfTwiddleNat_all :
    twiddleTable =
      (List.range 32).map (bfTwiddleNat 0) ++
      (List.range 16).map (bfTwiddleNat 1) ++
      (List.range 8).map (bfTwiddleNat 2) ++
      (List.range 4).map (bfTwiddleNat 3) := by
  decide

theorem twiddleTable_eq_bfTwiddleNat :
    (∀ x < 32, (twiddleTable[x]?).getD 0 = bfTwiddleNat 0 x) ∧
    (∀ x < 16, (twiddleTable[32 + x]?).getD 0 = bfTwiddleNat 1 x) ∧
    (∀ x < 8,  (twiddleTable[48 + x]?).getD 0 = bfTwiddleNat 2 x) ∧
    (∀ x < 4,  (twiddleTable[56 + x]?).getD 0 = bfTwiddleNat 3 x) := by
  rw [twiddleTable_eq_bfTwiddleNat_all]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.append_assoc, List.getElem?_append_left (show x < ((List.range 32).map (bfTwiddleNat 0)).length by simp; omega),
      List.getElem?_map, List.getElem?_range hx, Option.map_some, Option.getD_some]
  · intro x hx
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
    simp [List.getElem?_map, List.getElem?_range hx]
  · intro x hx
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
        List.getElem?_append_left (by simp; omega)]
    have hidx : 48 + x - 32 - 16 = x := by omega
    simp [hidx, List.getElem?_map, List.getElem?_range hx]
  · intro x hx
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
    have hidx : 56 + x - 32 - 16 - 8 = x := by omega
    simp [hidx, List.getElem?_map, List.getElem?_range hx]

private def word64Bytes (w : Nat) : List Byte :=
  (List.range 8).map fun j => BitVec.ofNat 8 (w / 2 ^ (8 * j))

private theorem word64Bytes_sum (v : Nat) (hv : v < 2 ^ 64) :
    (∑ j ∈ Finset.range 8, (((word64Bytes v)[j]?).getD 0).toNat * 2 ^ (8 * j)) = v := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, word64Bytes, List.getElem?_map,
    List.getElem?_range, show (0 : Nat) < 8 by decide, show (1 : Nat) < 8 by decide,
    show (2 : Nat) < 8 by decide, show (3 : Nat) < 8 by decide,
    show (4 : Nat) < 8 by decide, show (5 : Nat) < 8 by decide,
    show (6 : Nat) < 8 by decide, show (7 : Nat) < 8 by decide,
    Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
  omega

private theorem flatMap_word64Bytes_getElem (l : List Nat) (k j : Nat) (hj : j < 8) :
    ((l.flatMap word64Bytes)[8 * k + j]?).getD 0 =
      if k < l.length then ((word64Bytes ((l[k]?).getD 0))[j]?).getD 0 else 0 := by
  induction l generalizing k with
  | nil => simp
  | cons a rest ih =>
    cases k with
    | zero =>
      have hlen : (word64Bytes a).length = 8 := by simp [word64Bytes]
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
        List.getElem?_append_left (show j < (word64Bytes a).length by omega),
        List.length_cons, Nat.zero_lt_succ, ↓reduceIte, List.getElem?_cons_zero, Option.getD_some]
    | succ k' =>
      have hlen : (word64Bytes a).length = 8 := by simp [word64Bytes]
      simp only [List.flatMap_cons, List.length_cons, Nat.succ_lt_succ_iff, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by omega)]
      have hidx : 8 * (k' + 1) + j - (word64Bytes a).length = 8 * k' + j := by omega
      rw [hidx]
      exact ih k'

theorem twiddleData_word (k : Nat) (hk : k < 60) :
    BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
      ((twiddleData[8 * k + j]?).getD 0).toNat * 2 ^ (8 * j)) =
    BitVec.ofNat 64 ((twiddleTable[k]?).getD 0) := by
  have hlen : twiddleTable.length = 60 := by decide
  have hlt64 : (twiddleTable[k]?).getD 0 < 2 ^ 64 := by
    have hall : ∀ i < 60, (twiddleTable[i]?).getD 0 < 2 ^ 64 := by decide
    exact hall k hk
  congr 1
  calc
    (∑ j ∈ Finset.range 8, ((twiddleData[8 * k + j]?).getD 0).toNat * 2 ^ (8 * j))
      = ∑ j ∈ Finset.range 8,
          (((word64Bytes ((twiddleTable[k]?).getD 0))[j]?).getD 0).toNat * 2 ^ (8 * j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj8 := Finset.mem_range.mp hj
        change (((twiddleTable.flatMap word64Bytes)[8 * k + j]?).getD 0).toNat * 2 ^ (8 * j) = _
        simp only [flatMap_word64Bytes_getElem twiddleTable k j hj8,
          show k < twiddleTable.length by omega, ↓reduceIte]
    _ = (twiddleTable[k]?).getD 0 := word64Bytes_sum _ hlt64

private theorem initialState_x2 (s : Submission) (program : Program) (input : Input s.sizes program) :
    (s.initialState program input).getReg .x2 =
      BitVec.ofNat 64 (dataBase (s.image program)) := by
  unfold Submission.initialState
  simp [MachineState.getReg, MachineState.setReg]

private theorem index_sort_length_le (S : Finset Index) :
    (S.sort (· ≤ ·)).length ≤ 2 ^ 24 := by
  rw [Finset.length_sort]
  calc S.card ≤ Fintype.card Index := Finset.card_le_univ _
    _ = 2 ^ 24 := by simp only [Index, LENGTH, LOG_LENGTH]; exact Fintype.card_fin _

private theorem attach_sort_length_le (S : Finset Index) :
    (S.attach.sort (fun i j => i.val ≤ j.val)).length ≤ 2 ^ 24 := by
  rw [Finset.length_sort, Finset.card_attach]
  calc S.card ≤ Fintype.card Index := Finset.card_le_univ _
    _ = 2 ^ 24 := by simp only [Index, LENGTH, LOG_LENGTH]; exact Fintype.card_fin _

theorem hasTwiddles_initialState (program : Program) (input : Input submission.sizes program)
    (hvalid : match program, input with
      | .check, i => i.proof.length ≤ submission.sizes.proof
      | _, _ => True) :
    HasTwiddles (submission.image program) (submission.initialState program input) := by
  constructor
  · exact initialState_x2 submission program input
  · intro k hk
    have hdb := dataBase_submission program
    have haddrLt : dataBase (submission.image program) + 8 * k < 2 ^ 64 := by
      rw [hdb]; unfold MEMORY_BYTES; omega
    have hnone : ∀ j < 8,
        ((submission.inputBuffers program input).find? fun b =>
          decide (b.address ≤ dataBase (submission.image program) + 8 * k + j ∧
            dataBase (submission.image program) + 8 * k + j < b.address + b.length)) = none := by
      intro j hj
      rw [List.find?_eq_none]
      intro b hb
      simp only [decide_eq_true_eq, not_and_or, not_lt]
      right
      rw [hdb]
      cases program with
      | commit =>
        simp only [Submission.inputBuffers, List.mem_singleton] at hb
        subst hb
        dsimp only [messageBuffer]
        simp only [submission, candidate, layout, LENGTH, LOG_LENGTH, LEAF_SIZE, MEMORY_BYTES]
        omega
      | opening =>
        rcases input with ⟨trapdoor, positions⟩
        simp only [Submission.inputBuffers, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · dsimp only [fixedBuffer]
          simp only [submission, candidate, layout, sizes, trapdoorBytes,
            LENGTH, LOG_LENGTH, LEAF_SIZE, DIGEST_BYTES, MEMORY_BYTES]
          omega
        · dsimp only [positionsBuffer]
          have hle := index_sort_length_le positions
          simp only [submission, candidate, layout, trapdoorBytes,
            LENGTH, LOG_LENGTH, LEAF_SIZE, DIGEST_BYTES, MEMORY_BYTES]
          omega
      | check =>
        simp only [Submission.inputBuffers, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · dsimp only [fixedBuffer, Commitment]
          simp only [submission, candidate, layout, sizes, LENGTH, LOG_LENGTH, LEAF_SIZE,
            DIGEST_BYTES, DIGEST_BITS, MEMORY_BYTES]
          omega
        · dsimp only [positionsBuffer]
          have hle := index_sort_length_le input.positions
          simp only [submission, candidate, layout, trapdoorBytes,
            LENGTH, LOG_LENGTH, LEAF_SIZE, DIGEST_BYTES, MEMORY_BYTES]
          omega
        · dsimp only [valuesBuffer]
          have hle := attach_sort_length_le input.positions
          simp only [submission, candidate, layout, trapdoorBytes,
            LENGTH, LOG_LENGTH, LEAF_SIZE, DIGEST_BYTES, MEMORY_BYTES]
          omega
        · dsimp only
          simp only [submission, candidate, layout, sizes, trapdoorBytes, openingBytes,
            canopyBottomDepth, canopyMode1MaxHeaderBytes, canopyMode0HeaderBytes,
            canopyMode1FixedBytes, canopyMode1TranscriptBytes, canopyNumQueries,
            canopyQueryBytes, LENGTH, LOG_LENGTH, LEAF_SIZE, DIGEST_BYTES,
            MEMORY_BYTES] at hvalid ⊢
          omega
    have hget : (submission.initialState program input).getMem
        (BitVec.ofNat 64 (dataBase (submission.image program) + 8 * k)) =
      BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
        ((if dataBase (submission.image program) ≤ dataBase (submission.image program) + 8 * k + j then
          (submission.image program).data[dataBase (submission.image program) + 8 * k + j -
            dataBase (submission.image program)]?.getD 0 else 0).toNat) * 2 ^ (8 * j)) := by
      simp only [Submission.initialState, setReg_mem, MachineState.getMem]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjLt := Finset.mem_range.mp hj
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddrLt, hnone j hjLt]
    rw [hget]
    have hdata : (submission.image program).data = twiddleData := by
      cases program <;> rfl
    rw [hdata]
    have hsimp : (∑ j ∈ Finset.range 8,
        ((if dataBase (submission.image program) ≤ dataBase (submission.image program) + 8 * k + j then
          (twiddleData[dataBase (submission.image program) + 8 * k + j -
            dataBase (submission.image program)]?).getD 0 else 0).toNat) * 2 ^ (8 * j)) =
      (∑ j ∈ Finset.range 8, ((twiddleData[8 * k + j]?).getD 0).toNat * 2 ^ (8 * j)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [show dataBase (submission.image program) ≤ dataBase (submission.image program) + 8 * k + j by omega,
        show dataBase (submission.image program) + 8 * k + j - dataBase (submission.image program) = 8 * k + j by omega]
    rw [hsimp]
    exact twiddleData_word k hk

end CommitGolfCandidate.Rv64Slice
