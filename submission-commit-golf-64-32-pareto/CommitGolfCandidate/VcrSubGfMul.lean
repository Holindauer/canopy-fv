import CommitGolfCandidate.VcrSubBasic

/-! # RV64IM Refinement of `gfMulSub` → `GF256.mul`

Proves that `gfMulSub` (`44` instructions at `libBase + 0` in `vcrLibBasic`) executes in
exactly `6,434` cycles and `0` oracle calls, writes `(GF256.mul a b).bits` to `outAddr`,
preserves all registers outside `{x5, x6, x7, x13, x14, x15, x16, x17, x22, x28, x29, x30, x31}`,
and preserves all memory outside `[outAddr, outAddr + 32)`. -/

namespace CommitGolfCandidate.VcrSubGfMul

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.VcrSubBasic

def gfMulStepCount : Nat := 9 + 4 * (3 + 64 * 25 + 2) + 5

/-- Postcondition guaranteed when `gfMulSub` returns via `JALR x0 x1 0`. -/
structure GfMulPost (init : MachineState) (outAddr retIdx : Nat) (res : GF256)
    (fin : MachineState) : Prop where
  pc_eq : fin.pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx)
  digest_eq : readDigest fin outAddr = res.bits
  reg_pres : ∀ r : Reg,
    r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
    r ≠ .x16 → r ≠ .x17 → r ≠ .x22 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
    fin.getReg r = init.getReg r
  mem_pres : ∀ w : Word,
    (w.toNat < outAddr ∨ outAddr + 32 ≤ w.toNat) →
    fin.getMem w = init.getMem w

/-! ## Concrete Decoded Sub-Slices of `gfMulSub` -/

private def gfPrologueInstrs : List Instr :=
  [.LD .x14 .x10 0#12, .LD .x15 .x10 8#12, .LD .x16 .x10 16#12, .LD .x17 .x10 24#12,
   .ADDI .x29 .x0 0#12, .ADDI .x30 .x0 0#12, .ADDI .x31 .x0 0#12, .ADDI .x5 .x0 0#12,
   .ADDI .x13 .x0 24#12]

private def gfLimbHeadInstrs : List Instr :=
  [.ADD .x6 .x11 .x13, .LD .x22 .x6 0#12, .ADDI .x28 .x0 64#12]

private def gfBitBodyInstrs : List Instr :=
  [.SRAI .x6 .x5 63#6,
   .SLLI .x5 .x5 1#6,   .SRLI .x7 .x31 63#6, .OR .x5 .x5 .x7,
   .SLLI .x31 .x31 1#6, .SRLI .x7 .x30 63#6, .OR .x31 .x31 .x7,
   .SLLI .x30 .x30 1#6, .SRLI .x7 .x29 63#6, .OR .x30 .x30 .x7,
   .SLLI .x29 .x29 1#6, .ANDI .x6 .x6 (BitVec.ofNat 12 0x425), .XOR .x29 .x29 .x6,
   .SRAI .x6 .x22 63#6, .SLLI .x22 .x22 1#6,
   .AND .x7 .x14 .x6, .XOR .x29 .x29 .x7,
   .AND .x7 .x15 .x6, .XOR .x30 .x30 .x7,
   .AND .x7 .x16 .x6, .XOR .x31 .x31 .x7,
   .AND .x7 .x17 .x6, .XOR .x5 .x5 .x7,
   .ADDI .x28 .x28 (BitVec.ofNat 12 4095)]

private def gfBitBneInstr : Instr :=
  .BNE .x28 .x0 (BitVec.ofNat 13 (8192 - 96))

private def gfLimbTailInstrs : List Instr :=
  [.ADDI .x13 .x13 (BitVec.ofNat 12 (4096 - 8)),
   .BGE .x13 .x0 (BitVec.ofNat 13 (8192 - 116))]

private def gfStoreInstrs : List Instr :=
  [.SD .x12 .x29 0#12, .SD .x12 .x30 8#12, .SD .x12 .x31 16#12, .SD .x12 .x5 24#12]

private def gfRetInstr : Instr := .JALR .x0 .x1 0#12

private theorem gf_slice_prologue :
    (vcrLibBasicInstrs.drop 0).take 9 = gfPrologueInstrs := by decide
private theorem gf_slice_limbHead :
    (vcrLibBasicInstrs.drop 9).take 3 = gfLimbHeadInstrs := by decide
private theorem gf_slice_bitBody :
    (vcrLibBasicInstrs.drop 12).take 24 = gfBitBodyInstrs := by decide
private theorem gf_slice_bitBne :
    (vcrLibBasicInstrs.drop 36).take 1 = [gfBitBneInstr] := by decide
private theorem gf_slice_limbTail :
    (vcrLibBasicInstrs.drop 37).take 2 = gfLimbTailInstrs := by decide
private theorem gf_slice_store :
    (vcrLibBasicInstrs.drop 39).take 4 = gfStoreInstrs := by decide
private theorem gf_slice_ret :
    (vcrLibBasicInstrs.drop 43).take 1 = [gfRetInstr] := by decide

private theorem vcrLibBasic_len : vcrLibBasicInstrs.length = 210 := by
  rw [vcrLibBasicInstrs, decodeInstrs_length, vcrLibBasicWords_len]

/-! ## Limb / Bit Arithmetic Helpers -/

private theorem se12_0x425 : signExtend12 (BitVec.ofNat 12 0x425) = BitVec.ofNat 64 0x425 := by decide
private theorem se12_neg1 : signExtend12 (BitVec.ofNat 12 4095) = -1#64 := by decide
private theorem se12_neg8 : signExtend12 (BitVec.ofNat 12 (4096 - 8)) = -8#64 := by decide
private theorem se13_neg96 : signExtend13 (BitVec.ofNat 13 (8192 - 96)) = -BitVec.ofNat 64 (4 * 24) := by decide
private theorem se13_neg116 : signExtend13 (BitVec.ofNat 13 (8192 - 116)) = -BitVec.ofNat 64 (4 * 29) := by decide

private theorem sshiftRight_63_mask (w : BitVec 64) :
    w.sshiftRight 63 = if w.msb then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Nat.add_zero, show 63 < 64 by omega, ↓reduceIte]
    rw [BitVec.msb_eq_getLsbD_last]
    cases w.getLsbD 63 <;> simp
  · have hng : ¬ (63 + i < 64) := by omega
    simp only [hng, ↓reduceIte]
    cases w.msb
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_allOnes]
      simp [hi]

private theorem bv_shl_shl (w : BitVec 64) (a b : Nat) :
    (w <<< a) <<< b = w <<< (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases hb : i < b
  · have hab : i < a + b := by omega
    simp [hb, hab]
  · by_cases ha : i - b < a
    · have hab : i < a + b := by omega
      simp [hb, ha, hab]
    · have hab : ¬ (i < a + b) := by omega
      have hib64 : i - b < 64 := by omega
      simp [hb, ha, hab, hi, hib64, show i - b - a = i - (a + b) by omega]

private theorem memValid_ld (s : MachineState) (rd rs1 : Reg) (off base : Nat)
    (hoff : off < 2048) (hreg : s.getReg rs1 = BitVec.ofNat 64 base)
    (halign : (base + off) % 8 = 0) (hbound : base + off + 8 ≤ MEMORY_BYTES) :
    memoryArgumentsValid s (.LD rd rs1 (BitVec.ofNat 12 off)) = true := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hlt : base + off < 2 ^ 64 := by omega
  change accessValid (s.getReg rs1 + signExtend12 (BitVec.ofNat 12 off)) 8 = true
  rw [hreg, signExtend12_ofNat_lt off hoff, ← BitVec.ofNat_add]
  exact accessValid_eight _
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact halign)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hbound)

private theorem memValid_sd (s : MachineState) (rs1 rs2 : Reg) (off base : Nat)
    (hoff : off < 2048) (hreg : s.getReg rs1 = BitVec.ofNat 64 base)
    (halign : (base + off) % 8 = 0) (hbound : base + off + 8 ≤ MEMORY_BYTES) :
    memoryArgumentsValid s (.SD rs1 rs2 (BitVec.ofNat 12 off)) = true := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hlt : base + off < 2 ^ 64 := by omega
  change accessValid (s.getReg rs1 + signExtend12 (BitVec.ofNat 12 off)) 8 = true
  rw [hreg, signExtend12_ofNat_lt off hoff, ← BitVec.ofNat_add]
  exact accessValid_eight _
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact halign)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hbound)

private theorem gfBitBody_isLinear : ∀ i ∈ gfBitBodyInstrs, IsLinearOneCycle i = true := by
  intro i hi; revert i; decide

private theorem gfBitBody_memValid :
    ∀ ins ∈ gfBitBodyInstrs, ∀ st : MachineState, memoryArgumentsValid st ins = true := by
  intro ins hins st
  simp only [gfBitBodyInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem gfLimbHead_isLinear : ∀ i ∈ gfLimbHeadInstrs, IsLinearOneCycle i = true := by
  intro i hi; revert i; decide

private theorem gfPrologue_isLinear : ∀ i ∈ gfPrologueInstrs, IsLinearOneCycle i = true := by
  intro i hi; revert i; decide

private theorem gfStore_isLinear : ∀ i ∈ gfStoreInstrs, IsLinearOneCycle i = true := by
  intro i hi; revert i; decide

private theorem hornerStep_ofLimbs (a0 a1 a2 a3 w0 w1 w2 w3 bLimb : BitVec 64) :
    let red := w3.sshiftRight 63 &&& BitVec.ofNat 64 0x425
    let m0 := (w0 <<< 1) ^^^ red
    let m1 := (w1 <<< 1) ||| (w0 >>> 63)
    let m2 := (w2 <<< 1) ||| (w1 >>> 63)
    let m3 := (w3 <<< 1) ||| (w2 >>> 63)
    let mask := bLimb.sshiftRight 63
    let r0 := m0 ^^^ (a0 &&& mask)
    let r1 := m1 ^^^ (a1 &&& mask)
    let r2 := m2 ^^^ (a2 &&& mask)
    let r3 := m3 ^^^ (a3 &&& mask)
    (hornerStep ⟨ofLimbs a0 a1 a2 a3⟩ ⟨ofLimbs w0 w1 w2 w3⟩ bLimb.msb).bits =
      ofLimbs r0 r1 r2 r3 := by
  dsimp only
  unfold hornerStep
  have hmulX := GF256.mulX_ofLimbs w0 w1 w2 w3
  rw [sshiftRight_63_mask bLimb]
  cases hb : bLimb.msb
  · simp [hmulX]
  · simp only [↓reduceIte, BitVec.and_allOnes]
    unfold GF256.add
    rw [hmulX]
    exact ofLimbs_xor _ _ _ _ _ _ _ _

private theorem shiftLeft_msb_eq (w : BitVec 64) (k : Nat) (hk : k < 64) :
    (w <<< k).msb = w.getLsbD (63 - k) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  simp [show 63 < 64 by omega, show ¬ (63 < k) by omega]

private theorem digestWord_getLsbD (b : Digest) (limbIdx : Nat) (_hlimb : limbIdx < 4)
    (bitIdx : Nat) (hbit : bitIdx < 64) :
    (digestWord b limbIdx).getLsbD bitIdx = b.getLsbD (64 * limbIdx + bitIdx) := by
  unfold digestWord
  rw [BitVec.getLsbD_extractLsb']
  simp [hbit]

/-! ## Step 1: Single Bit Iteration (`24` linear insns + `1` BNE = `25` steps) -/

/-- Exact effect of the 24-instruction linear bit body `gfBitBodyInstrs`. -/
private theorem eval_gfBitBody (s : MachineState) (libBase : Nat)
    (a0 a1 a2 a3 w0 w1 w2 w3 bCur : BitVec 64) (rem : Nat)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 12)))
    (hx14 : s.getReg .x14 = a0) (hx15 : s.getReg .x15 = a1)
    (hx16 : s.getReg .x16 = a2) (hx17 : s.getReg .x17 = a3)
    (hx29 : s.getReg .x29 = w0) (hx30 : s.getReg .x30 = w1)
    (hx31 : s.getReg .x31 = w2) (hx5  : s.getReg .x5  = w3)
    (hx22 : s.getReg .x22 = bCur)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (rem + 1)) :
    let s' := gfBitBodyInstrs.foldl execInstrBr s
    let red := w3.sshiftRight 63 &&& BitVec.ofNat 64 0x425
    let m0 := (w0 <<< 1) ^^^ red
    let m1 := (w1 <<< 1) ||| (w0 >>> 63)
    let m2 := (w2 <<< 1) ||| (w1 >>> 63)
    let m3 := (w3 <<< 1) ||| (w2 >>> 63)
    let mask := bCur.sshiftRight 63
    s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 36)) ∧
    s'.getReg .x29 = m0 ^^^ (a0 &&& mask) ∧
    s'.getReg .x30 = m1 ^^^ (a1 &&& mask) ∧
    s'.getReg .x31 = m2 ^^^ (a2 &&& mask) ∧
    s'.getReg .x5  = m3 ^^^ (a3 &&& mask) ∧
    s'.getReg .x22 = bCur <<< 1 ∧
    s'.getReg .x28 = BitVec.ofNat 64 rem ∧
    (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x22 → r ≠ .x28 →
      r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
    s'.mem = s.mem := by
  -- Evaluate the 24 pure register-register/immediate instructions cleanly in 4 small chunks
  -- so Lean's `simp` never builds large nested terms.
  set s1 := (gfBitBodyInstrs.take 13).foldl execInstrBr s
  set s2 := ((gfBitBodyInstrs.drop 13).take 2).foldl execInstrBr s1
  set s3 := ((gfBitBodyInstrs.drop 15).take 9).foldl execInstrBr s2
  have hsplit : gfBitBodyInstrs.foldl execInstrBr s = s3 := by
    have hcat : gfBitBodyInstrs = gfBitBodyInstrs.take 13 ++ (gfBitBodyInstrs.drop 13).take 2 ++
        (gfBitBodyInstrs.drop 15).take 9 := by decide
    conv_lhs => rw [hcat, List.foldl_append, List.foldl_append]
  rw [hsplit]
  set red := w3.sshiftRight 63 &&& BitVec.ofNat 64 0x425
  set m0 := (w0 <<< 1) ^^^ red
  set m1 := (w1 <<< 1) ||| (w0 >>> 63)
  set m2 := (w2 <<< 1) ||| (w1 >>> 63)
  set m3 := (w3 <<< 1) ||| (w2 >>> 63)
  -- Chunk 1: mulX on (x29, x30, x31, x5) (13 instructions)
  have hs1 : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 25)) ∧
      s1.getReg .x29 = m0 ∧ s1.getReg .x30 = m1 ∧ s1.getReg .x31 = m2 ∧ s1.getReg .x5 = m3 ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s1.getReg r = s.getReg r) ∧
      s1.mem = s.mem := by
    have htake : gfBitBodyInstrs.take 13 =
        [.SRAI .x6 .x5 63#6,
         .SLLI .x5 .x5 1#6,   .SRLI .x7 .x31 63#6, .OR .x5 .x5 .x7,
         .SLLI .x31 .x31 1#6, .SRLI .x7 .x30 63#6, .OR .x31 .x31 .x7,
         .SLLI .x30 .x30 1#6, .SRLI .x7 .x29 63#6, .OR .x30 .x30 .x7,
         .SLLI .x29 .x29 1#6, .ANDI .x6 .x6 (BitVec.ofNat 12 0x425), .XOR .x29 .x29 .x6] := rfl
    have hs1_def : s1 = ([.SRAI .x6 .x5 63#6,
         .SLLI .x5 .x5 1#6,   .SRLI .x7 .x31 63#6, .OR .x5 .x5 .x7,
         .SLLI .x31 .x31 1#6, .SRLI .x7 .x30 63#6, .OR .x31 .x31 .x7,
         .SLLI .x30 .x30 1#6, .SRLI .x7 .x29 63#6, .OR .x30 .x30 .x7,
         .SLLI .x29 .x29 1#6, .ANDI .x6 .x6 (BitVec.ofNat 12 0x425), .XOR .x29 .x29 .x6] : List Instr).foldl execInstrBr s := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hs1_def, List.foldl, execInstrBr, setPC_pc', setReg_pc', hpc, pc_add_four]
    · simp only [hs1_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hx29, hx5, se12_0x425]; rfl
    · simp only [hs1_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hx30, hx29]; rfl
    · simp only [hs1_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hx31, hx30]; rfl
    · simp only [hs1_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hx5, hx31]; rfl
    · intro r h5 h6 h7 h29 h30 h31
      simp only [hs1_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h5, h6, h7, h29, h30, h31, not_false_eq_true]
    · simp only [hs1_def, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  -- Chunk 2: mask := bCur >>>s 63, bCur := bCur <<< 1 (2 instructions)
  have hs1_x22 : s1.getReg .x22 = bCur := by
    rw [hs1.2.2.2.2.2.1 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx22]
  have hs2 : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 27)) ∧
      s2.getReg .x6 = bCur.sshiftRight 63 ∧ s2.getReg .x22 = bCur <<< 1 ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x22 → s2.getReg r = s1.getReg r) ∧
      s2.mem = s1.mem := by
    have hs2_def : s2 = ([.SRAI .x6 .x22 63#6, .SLLI .x22 .x22 1#6] : List Instr).foldl execInstrBr s1 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [hs2_def, List.foldl, execInstrBr, setPC_pc', setReg_pc', hs1.1, pc_add_four]
    · simp only [hs2_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hs1_x22]; rfl
    · simp only [hs2_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hs1_x22]; rfl
    · intro r h6 h22
      simp only [hs2_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h6, h22, not_false_eq_true]
    · simp only [hs2_def, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  -- Chunk 3: masked XOR with a0..a3 and decrement x28 (9 instructions)
  have hs2_x14 : s2.getReg .x14 = a0 := by
    rw [hs2.2.2.2.1 .x14 (by decide) (by decide),
        hs1.2.2.2.2.2.1 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx14]
  have hs2_x15 : s2.getReg .x15 = a1 := by
    rw [hs2.2.2.2.1 .x15 (by decide) (by decide),
        hs1.2.2.2.2.2.1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15]
  have hs2_x16 : s2.getReg .x16 = a2 := by
    rw [hs2.2.2.2.1 .x16 (by decide) (by decide),
        hs1.2.2.2.2.2.1 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx16]
  have hs2_x17 : s2.getReg .x17 = a3 := by
    rw [hs2.2.2.2.1 .x17 (by decide) (by decide),
        hs1.2.2.2.2.2.1 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx17]
  have hs2_x29 : s2.getReg .x29 = m0 := by rw [hs2.2.2.2.1 .x29 (by decide) (by decide), hs1.2.1]
  have hs2_x30 : s2.getReg .x30 = m1 := by rw [hs2.2.2.2.1 .x30 (by decide) (by decide), hs1.2.2.1]
  have hs2_x31 : s2.getReg .x31 = m2 := by rw [hs2.2.2.2.1 .x31 (by decide) (by decide), hs1.2.2.2.1]
  have hs2_x5  : s2.getReg .x5  = m3 := by rw [hs2.2.2.2.1 .x5  (by decide) (by decide), hs1.2.2.2.2.1]
  have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 (rem + 1) := by
    rw [hs2.2.2.2.1 .x28 (by decide) (by decide),
        hs1.2.2.2.2.2.1 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx28]
  have hs3_def : s3 = ([.AND .x7 .x14 .x6, .XOR .x29 .x29 .x7,
       .AND .x7 .x15 .x6, .XOR .x30 .x30 .x7,
       .AND .x7 .x16 .x6, .XOR .x31 .x31 .x7,
       .AND .x7 .x17 .x6, .XOR .x5 .x5 .x7,
       .ADDI .x28 .x28 (BitVec.ofNat 12 4095)] : List Instr).foldl execInstrBr s2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hs3_def, List.foldl, execInstrBr, setPC_pc', setReg_pc', hs2.1, pc_add_four]
  · simp only [hs3_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hs2_x29, hs2_x14, hs2.2.1]; rfl
  · simp only [hs3_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hs2_x30, hs2_x15, hs2.2.1]
  · simp only [hs3_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hs2_x31, hs2_x16, hs2.2.1]
  · simp only [hs3_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hs2_x5, hs2_x17, hs2.2.1]
  · simp only [hs3_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hs2.2.2.1]
  · simp only [hs3_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hs2_x28, se12_neg1]
    exact bv_ofNat_sub (rem + 1) 1 (by omega)
  · intro r h5 h6 h7 h22 h28 h29 h30 h31
    have h1 : s3.getReg r = s2.getReg r := by
      simp only [hs3_def, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h5, h7, h28, h29, h30, h31, not_false_eq_true]
    rw [h1, hs2.2.2.2.1 r h6 h22, hs1.2.2.2.2.2.1 r h5 h6 h7 h29 h30 h31]
  · have h3m : s3.mem = s2.mem := by
      simp only [hs3_def, List.foldl, execInstrBr, setPC_mem, setReg_mem]
    rw [h3m, hs2.2.2.2.2, hs1.2.2.2.2.2.2]

/-! ## Step 2: Inner 64-Bit Loop (`rem * 25` steps) -/

/-- Running `rem` (`1 ≤ rem ≤ 64`) iterations of the inner bit loop starting at `libBase + 12`
with `bCur = bLimb <<< (64 - rem)` and `acc = a * bPrefix b t` advances `t` by `rem`
and exits to `libBase + 37`. -/
private theorem execute_gfMul_bit_loop (image : Image) (libBase : Nat) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (a : GF256) (b : Digest) (limbIdx : Nat) (hlimb : limbIdx < 4) :
    ∀ (rem : Nat) (hpos : 0 < rem) (hle : rem ≤ 64) (s : MachineState),
      let t := 64 * (3 - limbIdx) + (64 - rem)
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 12)) →
      s.getReg .x14 = digestWord a.bits 0 →
      s.getReg .x15 = digestWord a.bits 1 →
      s.getReg .x16 = digestWord a.bits 2 →
      s.getReg .x17 = digestWord a.bits 3 →
      ofLimbs (s.getReg .x29) (s.getReg .x30) (s.getReg .x31) (s.getReg .x5) =
        (a * bPrefix b t).bits →
      s.getReg .x22 = digestWord b limbIdx <<< (64 - rem) →
      s.getReg .x28 = BitVec.ofNat 64 rem →
      ∃ fin : MachineState,
        fin.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 37)) ∧
        ofLimbs (fin.getReg .x29) (fin.getReg .x30) (fin.getReg .x31) (fin.getReg .x5) =
          (a * bPrefix b (t + rem)).bits ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x22 → r ≠ .x28 →
          r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → fin.getReg r = s.getReg r) ∧
        fin.mem = s.mem ∧
        execute image (rem * 25) s allowCoins = pure ⟨.unfinished, fin, rem * 25, 0⟩ := by
  intro rem
  induction rem with
  | zero => intro hpos; omega
  | succ r ih_rem =>
    intro _ hle s
    dsimp only
    intro hpc hx14 hx15 hx16 hx17 hacc hx22 hx28
    have hbody_slice : HasSlice image (libBase + 12) gfBitBodyInstrs :=
      hasSlice_extract hlib 12 (by rw [vcrLibBasic_len]; decide) gf_slice_bitBody
    have hbne_slice : HasSlice image (libBase + 36) [gfBitBneInstr] :=
      hasSlice_extract hlib 36 (by rw [vcrLibBasic_len]; decide) gf_slice_bitBne
    have hmemV : ∀ k (hk : k < gfBitBodyInstrs.length),
        memoryArgumentsValid ((gfBitBodyInstrs.take k).foldl execInstrBr s) gfBitBodyInstrs[k] = true :=
      fun k hk => gfBitBody_memValid _ (List.getElem_mem hk) _
    have h24 : execute image 24 s allowCoins =
        pure ⟨.unfinished, gfBitBodyInstrs.foldl execInstrBr s, 24, 0⟩ :=
      execute_linear_block image (libBase + 12) gfBitBodyInstrs s allowCoins hbody_slice hpc
        gfBitBody_isLinear hmemV
    have hev := eval_gfBitBody s libBase
      (digestWord a.bits 0) (digestWord a.bits 1) (digestWord a.bits 2) (digestWord a.bits 3)
      (s.getReg .x29) (s.getReg .x30) (s.getReg .x31) (s.getReg .x5)
      (digestWord b limbIdx <<< (64 - (r + 1))) r
      hpc hx14 hx15 hx16 hx17 rfl rfl rfl rfl hx22 hx28
    set s' := gfBitBodyInstrs.foldl execInstrBr s
    -- Compute the new accumulator via `hornerStep_ofLimbs` and `hornerStep_bPrefix`
    set t := 64 * (3 - limbIdx) + (64 - (r + 1))
    have htLt : t < 256 := by omega
    have ha_limbs : ofLimbs (digestWord a.bits 0) (digestWord a.bits 1)
        (digestWord a.bits 2) (digestWord a.bits 3) = a.bits := by
      rw [ofLimbs_eq_wordsToDigest]
      exact wordsToDigest_digestWord a.bits
    have hbit_eq : (digestWord b limbIdx <<< (64 - (r + 1))).msb = b.getLsbD (255 - t) := by
      rw [shiftLeft_msb_eq _ (64 - (r + 1)) (by omega)]
      rw [digestWord_getLsbD b limbIdx hlimb (63 - (64 - (r + 1))) (by omega)]
      congr 1; omega
    have hacc' : ofLimbs (s'.getReg .x29) (s'.getReg .x30) (s'.getReg .x31) (s'.getReg .x5) =
        (a * bPrefix b (t + 1)).bits := by
      rw [hev.2.1, hev.2.2.1, hev.2.2.2.1, hev.2.2.2.2.1]
      rw [← hornerStep_ofLimbs, hbit_eq]
      have haEq : (⟨ofLimbs (digestWord a.bits 0) (digestWord a.bits 1)
          (digestWord a.bits 2) (digestWord a.bits 3)⟩ : GF256) = a := by
        cases a; simp [ha_limbs]
      have hwEq : (⟨ofLimbs (s.getReg .x29) (s.getReg .x30) (s.getReg .x31) (s.getReg .x5)⟩ : GF256) =
          a * bPrefix b t := by
        cases h : a * bPrefix b t; simp only [h] at hacc; simp [hacc]
      rw [haEq, hwEq, hornerStep_bPrefix a b t htLt]
    -- Execute BNE x28 x0 (-96)
    have hfetch_bne : fetch image s' = some (.base gfBitBneInstr) :=
      fetch_of_hasSlice hbne_slice s' 0 (by decide) hev.1
    have hbne := execute_step_base image s' allowCoins gfBitBneInstr hfetch_bne rfl rfl
    have h25 : execute image 25 s allowCoins =
        pure ⟨.unfinished, execInstrBr s' gfBitBneInstr, 25, 0⟩ := by
      rw [show (25 : Nat) = 24 + 1 from rfl, execute_compose_pure h24, hbne]
      simp [Execution.charge, instructionCycles, gfBitBneInstr]
    set sNext := execInstrBr s' gfBitBneInstr
    cases r with
    | zero =>
      have hpcNext : sNext.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 37)) := by
        simp only [sNext, gfBitBneInstr, execInstrBr, hev.2.2.2.2.2.2.1, getReg_x0',
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc', hev.1, pc_add_four]
      refine ⟨sNext, hpcNext, ?_, ?_, ?_, ?_⟩
      · simpa [sNext, gfBitBneInstr, execInstrBr, hev.2.2.2.2.2.2.1, getReg_x0'] using hacc'
      · intro reg h5 h6 h7 h22 h28 h29 h30 h31
        have h1 : sNext.getReg reg = s'.getReg reg := by
          simp [sNext, gfBitBneInstr, execInstrBr, hev.2.2.2.2.2.2.1]
        rw [h1, hev.2.2.2.2.2.2.2.1 reg h5 h6 h7 h22 h28 h29 h30 h31]
      · have h1 : sNext.mem = s'.mem := by
          simp [sNext, gfBitBneInstr, execInstrBr, hev.2.2.2.2.2.2.1, setPC_mem]
        rw [h1, hev.2.2.2.2.2.2.2.2]
      · simpa [Nat.one_mul] using h25
    | succ r' =>
      have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 :=
        bv_ofNat_ne_of_ne (by omega) (by decide) (by omega)
      have hsNext_eq : sNext = s'.setPC (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 12))) := by
        simp only [sNext, gfBitBneInstr, execInstrBr, hev.2.2.2.2.2.2.1, getReg_x0',
          bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte, hev.1, se13_neg96]
        rw [pc_sub_4k (libBase + 36) 24 (by omega)]
        simp [show libBase + 36 - 24 = libBase + 12 by omega]
      have hx22_next : sNext.getReg .x22 = digestWord b limbIdx <<< (64 - (r' + 1)) := by
        rw [hsNext_eq, getReg_setPC', hev.2.2.2.2.2.1, bv_shl_shl,
          show 64 - (r' + 1 + 1) + 1 = 64 - (r' + 1) by omega]
      have hpres := fun reg h5 h6 h7 h22 h28 h29 h30 h31 =>
        (by rw [hsNext_eq, getReg_setPC']; exact hev.2.2.2.2.2.2.2.1 reg h5 h6 h7 h22 h28 h29 h30 h31 :
          sNext.getReg reg = s.getReg reg)
      have ih := ih_rem (by omega) (by omega) sNext
        (by rw [hsNext_eq, setPC_pc'])
        (by rw [hpres .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx14])
        (by rw [hpres .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
        (by rw [hpres .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx16])
        (by rw [hpres .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx17])
        (by
          have htEq : 64 * (3 - limbIdx) + (64 - (r' + 1)) = t + 1 := by omega
          rw [htEq, hsNext_eq]; simpa using hacc')
        hx22_next
        (by rw [hsNext_eq, getReg_setPC', hev.2.2.2.2.2.2.1])
      rcases ih with ⟨fin, hfin_pc, hfin_acc, hfin_reg, hfin_mem, hfin_exec⟩
      refine ⟨fin, hfin_pc, ?_, ?_, ?_, ?_⟩
      · have htEq : 64 * (3 - limbIdx) + (64 - (r' + 1)) + (r' + 1) = t + (r' + 2) := by omega
        rwa [htEq] at hfin_acc
      · intro reg h5 h6 h7 h22 h28 h29 h30 h31
        rw [hfin_reg reg h5 h6 h7 h22 h28 h29 h30 h31,
            hpres reg h5 h6 h7 h22 h28 h29 h30 h31]
      · rw [hfin_mem, hsNext_eq, setPC_mem, hev.2.2.2.2.2.2.2.2]
      · rw [show (r' + 2) * 25 = 25 + (r' + 1) * 25 by omega,
            execute_compose_pure h25, hfin_exec]
        simp only [pure_bind, Execution.charge]

/-! ## Step 3: Outer 4-Limb Loop (`(limbIdx + 1) * 1605` steps) -/

private theorem slt_neg8_zero : BitVec.slt (-8#64 : BitVec 64) 0#64 = true := by decide
private theorem not_slt_0_zero : ¬ BitVec.slt (0#64 : BitVec 64) 0#64 := by decide
private theorem not_slt_8_zero : ¬ BitVec.slt (8#64 : BitVec 64) 0#64 := by decide
private theorem not_slt_16_zero : ¬ BitVec.slt (16#64 : BitVec 64) 0#64 := by decide

/-- One outer limb iteration (`1605` steps) starting at `libBase + 9`. -/
private theorem execute_gfMul_limb_step (image : Image) (libBase bAddr : Nat) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (a : GF256) (b : Digest)
    (hbA : bAddr % 8 = 0) (hbB : bAddr + 32 ≤ MEMORY_BYTES)
    (limbIdx : Nat) (hlimb : limbIdx < 4) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 9)))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 bAddr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (8 * limbIdx))
    (hx14 : s.getReg .x14 = digestWord a.bits 0)
    (hx15 : s.getReg .x15 = digestWord a.bits 1)
    (hx16 : s.getReg .x16 = digestWord a.bits 2)
    (hx17 : s.getReg .x17 = digestWord a.bits 3)
    (hacc : ofLimbs (s.getReg .x29) (s.getReg .x30) (s.getReg .x31) (s.getReg .x5) =
      (a * bPrefix b (64 * (3 - limbIdx))).bits)
    (hbRead : readDigest s bAddr = b) :
    ∃ s4 : MachineState,
      s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (if limbIdx = 0 then libBase + 39 else libBase + 9)) ∧
      (limbIdx > 0 → s4.getReg .x13 = BitVec.ofNat 64 (8 * (limbIdx - 1))) ∧
      ofLimbs (s4.getReg .x29) (s4.getReg .x30) (s4.getReg .x31) (s4.getReg .x5) =
        (a * bPrefix b (64 * (3 - limbIdx) + 64)).bits ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x22 → r ≠ .x28 →
        r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s4.getReg r = s.getReg r) ∧
      s4.mem = s.mem ∧
      execute image 1605 s allowCoins = pure ⟨.unfinished, s4, 1605, 0⟩ := by
  have hhead_slice : HasSlice image (libBase + 9) gfLimbHeadInstrs :=
    hasSlice_extract hlib 9 (by rw [vcrLibBasic_len]; decide) gf_slice_limbHead
  have htail_slice : HasSlice image (libBase + 37) gfLimbTailInstrs :=
    hasSlice_extract hlib 37 (by rw [vcrLibBasic_len]; decide) gf_slice_limbTail
  have hhead_mem : ∀ k (hk : k < gfLimbHeadInstrs.length),
      memoryArgumentsValid ((gfLimbHeadInstrs.take k).foldl execInstrBr s) gfLimbHeadInstrs[k] = true := by
    intro k hk
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by simp [gfLimbHeadInstrs] at hk; omega
    rcases hk3 with rfl | rfl | rfl
    · rfl
    · apply memValid_ld _ .x22 .x6 0 (bAddr + 8 * limbIdx) (by omega) _ (by omega) (by omega)
      simp only [gfLimbHeadInstrs, List.take, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true, hx11, hx13]
      rw [← BitVec.ofNat_add]
    · rfl
  have h3 : execute image 3 s allowCoins =
      pure ⟨.unfinished, gfLimbHeadInstrs.foldl execInstrBr s, 3, 0⟩ :=
    execute_linear_block image (libBase + 9) gfLimbHeadInstrs s allowCoins hhead_slice hpc
      gfLimbHead_isLinear hhead_mem
  set s1 := gfLimbHeadInstrs.foldl execInstrBr s
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 12)) := by
    simp only [s1, gfLimbHeadInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_x22 : s1.getReg .x22 = digestWord b limbIdx := by
    have hdw := digestWord_readDigest s bAddr limbIdx hlimb
    rw [hbRead] at hdw
    simp only [s1, gfLimbHeadInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true,
      hx11, hx13, signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]
    rw [← BitVec.ofNat_add, ← hdw]
  have hs1_x28 : s1.getReg .x28 = 64#64 := by
    simp only [s1, gfLimbHeadInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 64 (by omega), BitVec.zero_add]
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x22 → r ≠ .x28 → s1.getReg r = s.getReg r := by
    intro r h6 h22 h28
    simp only [s1, gfLimbHeadInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h6, h22, h28, not_false_eq_true]
  have hs1_mem : s1.mem = s.mem := by
    simp only [s1, gfLimbHeadInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hbits := execute_gfMul_bit_loop image libBase allowCoins hlib a b limbIdx hlimb
    64 (by omega) (by omega) s1 hs1_pc
    (by rw [hs1_reg .x14 (by decide) (by decide) (by decide), hx14])
    (by rw [hs1_reg .x15 (by decide) (by decide) (by decide), hx15])
    (by rw [hs1_reg .x16 (by decide) (by decide) (by decide), hx16])
    (by rw [hs1_reg .x17 (by decide) (by decide) (by decide), hx17])
    (by
      rw [hs1_reg .x29 (by decide) (by decide) (by decide),
          hs1_reg .x30 (by decide) (by decide) (by decide),
          hs1_reg .x31 (by decide) (by decide) (by decide),
          hs1_reg .x5  (by decide) (by decide) (by decide)]
      rw [Nat.sub_self, Nat.add_zero]
      exact hacc)
    (by rw [Nat.sub_self, BitVec.shiftLeft_zero]; exact hs1_x22)
    hs1_x28
  rcases hbits with ⟨s2, hs2_pc, hs2_acc, hs2_reg, hs2_mem, hs2_exec⟩
  have hs2_x13 : s2.getReg .x13 = BitVec.ofNat 64 (8 * limbIdx) := by
    rw [hs2_reg .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x13 (by decide) (by decide) (by decide), hx13]
  have hfetch_addi : fetch image s2 = some (.base (.ADDI .x13 .x13 (BitVec.ofNat 12 (4096 - 8)))) :=
    fetch_of_hasSlice htail_slice s2 0 (by decide) hs2_pc
  have haddi := execute_step_base image s2 allowCoins (.ADDI .x13 .x13 (BitVec.ofNat 12 (4096 - 8)))
    hfetch_addi rfl rfl
  set s3 := execInstrBr s2 (.ADDI .x13 .x13 (BitVec.ofNat 12 (4096 - 8)))
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 38)) := by
    simp only [s3, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  have hfetch_bge : fetch image s3 = some (.base (.BGE .x13 .x0 (BitVec.ofNat 13 (8192 - 116)))) :=
    fetch_of_hasSlice htail_slice s3 1 (by decide)
      (by simpa [show libBase + 37 + 1 = libBase + 38 by omega] using hs3_pc)
  have hbge := execute_step_base image s3 allowCoins (.BGE .x13 .x0 (BitVec.ofNat 13 (8192 - 116)))
    hfetch_bge rfl rfl
  have h1605 : execute image 1605 s allowCoins =
      pure ⟨.unfinished, execInstrBr s3 (.BGE .x13 .x0 (BitVec.ofNat 13 (8192 - 116))), 1605, 0⟩ := by
    rw [show (1605 : Nat) = 3 + (64 * 25 + (1 + 1)) by omega,
        execute_compose_pure h3, execute_compose_pure hs2_exec,
        execute_compose_pure haddi, hbge]
    simp only [pure_bind, Execution.charge, instructionCycles]
  set s4 := execInstrBr s3 (.BGE .x13 .x0 (BitVec.ofNat 13 (8192 - 116)))
  have hs3_reg : ∀ r : Reg, r ≠ .x13 → s3.getReg r = s2.getReg r := fun r hr => by
    simp only [s3, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, hr, not_false_eq_true]
  have hs3_mem : s3.mem = s2.mem := by simp only [s3, execInstrBr, setPC_mem, setReg_mem]
  have hs4_pc_x13 :
      s4 = s3.setPC (BitVec.ofNat 64 (0x1000 + 4 * (if limbIdx = 0 then libBase + 39 else libBase + 9))) ∧
      (limbIdx > 0 → s3.getReg .x13 = BitVec.ofNat 64 (8 * (limbIdx - 1))) := by
    cases limbIdx with
    | zero =>
      have hs3_x13 : s3.getReg .x13 = -8#64 := by
        simp only [s3, execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
          not_false_eq_true, hs2_x13, se12_neg8]
        rfl
      refine ⟨?_, fun h => by omega⟩
      simp only [↓reduceIte, s4, execInstrBr, hs3_x13, getReg_x0', slt_neg8_zero, not_true_eq_false,
        hs3_pc, pc_add_four]
    | succ l' =>
      have hs3_x13 : s3.getReg .x13 = BitVec.ofNat 64 (8 * l') := by
        simp only [s3, execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
          not_false_eq_true, hs2_x13, se12_neg8]
        have h := bv_ofNat_sub (8 * (l' + 1)) 8 (by omega)
        simpa [show 8 * (l' + 1) - 8 = 8 * l' by omega] using h
      have hnotSlt : ¬ BitVec.slt (BitVec.ofNat 64 (8 * l')) 0#64 := by
        have hl'3 : l' = 0 ∨ l' = 1 ∨ l' = 2 := by omega
        rcases hl'3 with rfl | rfl | rfl
        · exact not_slt_0_zero
        · exact not_slt_8_zero
        · exact not_slt_16_zero
      refine ⟨?_, fun _ => by simpa using hs3_x13⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, s4, execInstrBr, hs3_x13, getReg_x0', hnotSlt,
        hs3_pc, se13_neg116]
      rw [pc_sub_4k (libBase + 38) 29 (by omega)]
      simp [show libBase + 38 - 29 = libBase + 9 by omega]
  rcases hs4_pc_x13 with ⟨hs4_eq, hs3_x13_pos⟩
  refine ⟨s4, by rw [hs4_eq, setPC_pc'], fun hpos => by rw [hs4_eq, getReg_setPC']; exact hs3_x13_pos hpos,
    ?_, ?_, ?_, h1605⟩
  · rw [hs4_eq, getReg_setPC', getReg_setPC', getReg_setPC', getReg_setPC',
        hs3_reg .x29 (by decide), hs3_reg .x30 (by decide), hs3_reg .x31 (by decide), hs3_reg .x5 (by decide)]
    rw [Nat.sub_self, Nat.add_zero] at hs2_acc
    exact hs2_acc
  · intro r h5 h6 h7 h13 h22 h28 h29 h30 h31
    rw [hs4_eq, getReg_setPC', hs3_reg r h13,
        hs2_reg r h5 h6 h7 h22 h28 h29 h30 h31, hs1_reg r h6 h22 h28]
  · rw [hs4_eq, setPC_mem, hs3_mem, hs2_mem, hs1_mem]

private theorem execute_gfMul_limb_loop (image : Image) (libBase bAddr : Nat) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (a : GF256) (b : Digest)
    (hbA : bAddr % 8 = 0) (hbB : bAddr + 32 ≤ MEMORY_BYTES) :
    ∀ (limbIdx : Nat) (hlimb : limbIdx < 4) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 9)) →
      s.getReg .x11 = BitVec.ofNat 64 bAddr →
      s.getReg .x13 = BitVec.ofNat 64 (8 * limbIdx) →
      s.getReg .x14 = digestWord a.bits 0 →
      s.getReg .x15 = digestWord a.bits 1 →
      s.getReg .x16 = digestWord a.bits 2 →
      s.getReg .x17 = digestWord a.bits 3 →
      ofLimbs (s.getReg .x29) (s.getReg .x30) (s.getReg .x31) (s.getReg .x5) =
        (a * bPrefix b (64 * (3 - limbIdx))).bits →
      readDigest s bAddr = b →
      ∃ fin : MachineState,
        fin.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 39)) ∧
        ofLimbs (fin.getReg .x29) (fin.getReg .x30) (fin.getReg .x31) (fin.getReg .x5) =
          (a * bPrefix b 256).bits ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x22 → r ≠ .x28 →
          r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → fin.getReg r = s.getReg r) ∧
        fin.mem = s.mem ∧
        execute image ((limbIdx + 1) * 1605) s allowCoins =
          pure ⟨.unfinished, fin, (limbIdx + 1) * 1605, 0⟩ := by
  intro limbIdx
  induction limbIdx with
  | zero =>
    intro hlimb s hpc hx11 hx13 hx14 hx15 hx16 hx17 hacc hbRead
    rcases execute_gfMul_limb_step image libBase bAddr allowCoins hlib a b hbA hbB 0 hlimb s
      hpc hx11 hx13 hx14 hx15 hx16 hx17 hacc hbRead with
      ⟨s4, hs4_pc, _, hs4_acc, hs4_reg, hs4_mem, hs4_exec⟩
    refine ⟨s4, by simpa using hs4_pc, ?_, hs4_reg, hs4_mem, by rw [Nat.zero_add, Nat.one_mul]; exact hs4_exec⟩
    have h256 : 64 * (3 - 0) + 64 = 256 := by omega
    rwa [h256] at hs4_acc
  | succ l' ih_limb =>
    intro hlimb s hpc hx11 hx13 hx14 hx15 hx16 hx17 hacc hbRead
    rcases execute_gfMul_limb_step image libBase bAddr allowCoins hlib a b hbA hbB (l' + 1) hlimb s
      hpc hx11 hx13 hx14 hx15 hx16 hx17 hacc hbRead with
      ⟨s4, hs4_pc, hs4_x13, hs4_acc, hs4_reg, hs4_mem, hs4_exec⟩
    have ih := ih_limb (by omega) s4
      (by simpa using hs4_pc)
      (by rw [hs4_reg .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx11])
      (by simpa using hs4_x13 (by omega))
      (by rw [hs4_reg .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx14])
      (by rw [hs4_reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
      (by rw [hs4_reg .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx16])
      (by rw [hs4_reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx17])
      (by have heq : 64 * (3 - (l' + 1)) + 64 = 64 * (3 - l') := by omega
          rw [heq] at hs4_acc
          exact hs4_acc)
      (by simp [readDigest, MachineState.getMem, hs4_mem]; exact hbRead)
    rcases ih with ⟨fin, hfin_pc, hfin_acc, hfin_reg, hfin_mem, hfin_exec⟩
    refine ⟨fin, hfin_pc, hfin_acc, ?_, by rw [hfin_mem, hs4_mem], ?_⟩
    · intro r h5 h6 h7 h13 h22 h28 h29 h30 h31
      rw [hfin_reg r h5 h6 h7 h13 h22 h28 h29 h30 h31,
          hs4_reg r h5 h6 h7 h13 h22 h28 h29 h30 h31]
    · rw [show (l' + 1 + 1) * 1605 = 1605 + (l' + 1) * 1605 by omega,
          execute_compose_pure hs4_exec, hfin_exec]
      simp only [pure_bind, Execution.charge]

/-! ## Step 4: Full `gfMulSub` Theorem -/

/-- Full refinement of `gfMulSub`: `6,434` steps/cycles, `0` oracle calls, writing
`(GF256.mul a b).bits` to `outAddr` (`outAddr` may alias `aAddr` or `bAddr`). -/
theorem execute_gfMulSub (image : Image) (libBase aAddr bAddr outAddr retIdx : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * libBase))
    (hx1 : state.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 aAddr)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 bAddr)
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 outAddr)
    (haA : aAddr % 8 = 0) (haB : aAddr + 32 ≤ MEMORY_BYTES)
    (hbA : bAddr % 8 = 0) (hbB : bAddr + 32 ≤ MEMORY_BYTES)
    (hoA : outAddr % 8 = 0) (hoB : outAddr + 32 ≤ MEMORY_BYTES) :
    let a : GF256 := ⟨readDigest state aAddr⟩
    let b : GF256 := ⟨readDigest state bAddr⟩
    ∃ fin : MachineState,
      GfMulPost state outAddr retIdx (a * b) fin ∧
      execute image gfMulStepCount state allowCoins =
        pure ⟨.unfinished, fin, gfMulStepCount, 0⟩ := by
  dsimp only
  set a : GF256 := ⟨readDigest state aAddr⟩
  set b : GF256 := ⟨readDigest state bAddr⟩
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hpro_slice : HasSlice image libBase gfPrologueInstrs :=
    hasSlice_extract hlib 0 (by rw [vcrLibBasic_len]; decide) gf_slice_prologue
  have hst_slice : HasSlice image (libBase + 39) gfStoreInstrs :=
    hasSlice_extract hlib 39 (by rw [vcrLibBasic_len]; decide) gf_slice_store
  have hret_slice : HasSlice image (libBase + 43) [gfRetInstr] :=
    hasSlice_extract hlib 43 (by rw [vcrLibBasic_len]; decide) gf_slice_ret
  -- Prologue (9 instructions)
  have hpro_mem : ∀ k (hk : k < gfPrologueInstrs.length),
      memoryArgumentsValid ((gfPrologueInstrs.take k).foldl execInstrBr state) gfPrologueInstrs[k] = true := by
    intro k hk
    have hk9 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
      simp [gfPrologueInstrs] at hk; omega
    rcases hk9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact memValid_ld state .x14 .x10 0 aAddr (by omega) hx10 (by omega) (by omega)
    · apply memValid_ld _ .x15 .x10 8 aAddr (by omega) _ (by omega) (by omega)
      simp only [gfPrologueInstrs, List.take, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx10]
    · apply memValid_ld _ .x16 .x10 16 aAddr (by omega) _ (by omega) (by omega)
      simp only [gfPrologueInstrs, List.take, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx10]
    · apply memValid_ld _ .x17 .x10 24 aAddr (by omega) _ (by omega) (by omega)
      simp only [gfPrologueInstrs, List.take, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx10]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have h9 : execute image 9 state allowCoins =
      pure ⟨.unfinished, gfPrologueInstrs.foldl execInstrBr state, 9, 0⟩ :=
    execute_linear_block image libBase gfPrologueInstrs state allowCoins hpro_slice hpc
      gfPrologue_isLinear hpro_mem
  set s1 := gfPrologueInstrs.foldl execInstrBr state
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 9)) := by
    simp only [s1, gfPrologueInstrs, List.foldl, execInstrBr, setPC_pc', setReg_pc', hpc, pc_add_four]
  have hs1_reg : ∀ r : Reg, r ≠ .x5 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
      r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s1.getReg r = state.getReg r := by
    intro r h5 h13 h14 h15 h16 h17 h29 h30 h31
    simp only [s1, gfPrologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h5, h13, h14, h15, h16, h17, h29, h30, h31, not_false_eq_true]
  have hs1_mem : s1.mem = state.mem := by
    simp only [s1, gfPrologueInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hdw0 := digestWord_readDigest state aAddr 0 (by omega)
  have hdw1 := digestWord_readDigest state aAddr 1 (by omega)
  have hdw2 := digestWord_readDigest state aAddr 2 (by omega)
  have hdw3 := digestWord_readDigest state aAddr 3 (by omega)
  -- Limb loop (4 * 1605 = 6420 steps)
  have hlimbs := execute_gfMul_limb_loop image libBase bAddr allowCoins hlib a b.bits hbA hbB 3 (by omega) s1
    hs1_pc
    (by rw [hs1_reg .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx11])
    (by simp only [s1, gfPrologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_x0', signExtend12_ofNat_lt 24 (by omega), BitVec.zero_add]; rfl)
    (by simp only [s1, gfPrologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true,
      hx10, signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]; simpa [a] using hdw0.symm)
    (by simp only [s1, gfPrologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true,
      hx10, signExtend12_ofNat_lt 8 (by omega)]; rw [← BitVec.ofNat_add]; simpa [a] using hdw1.symm)
    (by simp only [s1, gfPrologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true,
      hx10, signExtend12_ofNat_lt 16 (by omega)]; rw [← BitVec.ofNat_add]; simpa [a] using hdw2.symm)
    (by simp only [s1, gfPrologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getMem_setPC', getMem_setReg', ne_eq, reduceCtorEq, not_false_eq_true,
      hx10, signExtend12_ofNat_lt 24 (by omega)]; rw [← BitVec.ofNat_add]; simpa [a] using hdw3.symm)
    (by
      have h0 : s1.getReg .x29 = 0#64 ∧ s1.getReg .x30 = 0#64 ∧ s1.getReg .x31 = 0#64 ∧ s1.getReg .x5 = 0#64 := by
        simp [s1, gfPrologueInstrs, List.foldl, execInstrBr, signExtend12_ofNat_lt 0 (by omega)]
      rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
      have hz : a * bPrefix b.bits (64 * (3 - 3)) = 0 := by
        simp only [Nat.sub_self, Nat.mul_zero, bPrefix_zero, mul_zero]
      rw [hz, GF256.zero_eq]
      decide)
    (by simp [readDigest, MachineState.getMem, hs1_mem, b])
  rcases hlimbs with ⟨s2, hs2_pc, hs2_acc, hs2_reg, hs2_mem, hs2_exec⟩
  have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 outAddr := by
    rw [hs2_reg .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx12]
  have hs2_x1 : s2.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
    rw [hs2_reg .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx1]
  -- Epilogue: 4 SDs + JALR x0 x1 0 (5 steps)
  have hst_mem : ∀ k (hk : k < gfStoreInstrs.length),
      memoryArgumentsValid ((gfStoreInstrs.take k).foldl execInstrBr s2) gfStoreInstrs[k] = true := by
    intro k hk
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp [gfStoreInstrs] at hk; omega
    rcases hk4 with rfl | rfl | rfl | rfl
    · exact memValid_sd s2 .x12 .x29 0 outAddr (by omega) hs2_x12 (by omega) (by omega)
    · apply memValid_sd _ .x12 .x30 8 outAddr (by omega) _ (by omega) (by omega)
      simp only [gfStoreInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hs2_x12]
    · apply memValid_sd _ .x12 .x31 16 outAddr (by omega) _ (by omega) (by omega)
      simp only [gfStoreInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hs2_x12]
    · apply memValid_sd _ .x12 .x5 24 outAddr (by omega) _ (by omega) (by omega)
      simp only [gfStoreInstrs, List.take, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hs2_x12]
  have hst : execute image 4 s2 allowCoins =
      pure ⟨.unfinished, gfStoreInstrs.foldl execInstrBr s2, 4, 0⟩ :=
    execute_linear_block image (libBase + 39) gfStoreInstrs s2 allowCoins hst_slice hs2_pc
      gfStore_isLinear hst_mem
  set s3 := gfStoreInstrs.foldl execInstrBr s2
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 43)) := by
    simp only [s3, gfStoreInstrs, List.foldl, execInstrBr, setPC_pc', setMem_pc', hs2_pc, pc_add_four]
  have hfetch_ret : fetch image s3 = some (.base gfRetInstr) :=
    fetch_of_hasSlice hret_slice s3 0 (by decide) hs3_pc
  have hretStep := execute_step_base image s3 allowCoins gfRetInstr hfetch_ret rfl rfl
  set fin := execInstrBr s3 gfRetInstr
  have hfin_eq : fin = s3.setPC (BitVec.ofNat 64 (0x1000 + 4 * retIdx)) := by
    have hs3_x1 : s3.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
      simp only [s3, gfStoreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setMem', hs2_x1]
    have hse0 : signExtend12 0#12 = 0#64 := by decide
    have heven : 0x1000 + 4 * retIdx = 2 * (0x800 + 2 * retIdx) := by omega
    have hmask : (BitVec.ofNat 64 (0x1000 + 4 * retIdx) + 0#64) &&& ~~~1#64 =
        BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
      rw [BitVec.add_zero, heven]
      exact bv_and_not_one_of_even (0x800 + 2 * retIdx) (by omega)
    have hsetx0 : s3.setReg .x0 (s3.pc + 4) = s3 := by cases s3; simp [MachineState.setReg]
    simp only [fin, gfRetInstr, execInstrBr, hse0, hs3_x1, hmask, hsetx0]
  have hresEq : ofLimbs (s2.getReg .x29) (s2.getReg .x30) (s2.getReg .x31) (s2.getReg .x5) =
      (a * b).bits := by
    rw [hs2_acc, bPrefix_256]
  have hfin_mem_eq : ∀ w : Word, fin.getMem w =
      (setDigestWords s2 outAddr (a * b).bits).getMem w := by
    intro w
    rw [hfin_eq, getMem_setPC']
    have hdw := digestWord_wordsToDigest (s2.getReg .x29) (s2.getReg .x30) (s2.getReg .x31) (s2.getReg .x5)
    have h0 : digestWord (a * b).bits 0 = s2.getReg .x29 := by
      rw [← hresEq, ofLimbs_eq_wordsToDigest]; exact hdw.1
    have h1 : digestWord (a * b).bits 1 = s2.getReg .x30 := by
      rw [← hresEq, ofLimbs_eq_wordsToDigest]; exact hdw.2.1
    have h2 : digestWord (a * b).bits 2 = s2.getReg .x31 := by
      rw [← hresEq, ofLimbs_eq_wordsToDigest]; exact hdw.2.2.1
    have h3 : digestWord (a * b).bits 3 = s2.getReg .x5 := by
      rw [← hresEq, ofLimbs_eq_wordsToDigest]; exact hdw.2.2.2
    simp only [s3, gfStoreInstrs, List.foldl, execInstrBr, setDigestWords,
      getMem_setPC', getReg_setPC', getReg_setMem', getMem_setMem, hs2_x12,
      signExtend12_ofNat_lt 0 (by omega), signExtend12_ofNat_lt 8 (by omega),
      signExtend12_ofNat_lt 16 (by omega), signExtend12_ofNat_lt 24 (by omega),
      BitVec.add_zero, h0, h1, h2, h3]
    simp only [BitVec.ofNat_add]
  refine ⟨fin, ?_, ?_⟩
  · refine ⟨by rw [hfin_eq, setPC_pc'], ?_, ?_, ?_⟩
    · have hrd : readDigest fin outAddr = readDigest (setDigestWords s2 outAddr (a * b).bits) outAddr :=
        readDigest_congr _ _ outAddr (fun j _ => hfin_mem_eq _)
      rw [hrd]
      exact readDigest_setDigestWords_eq s2 outAddr (a * b).bits (by omega)
    · intro r h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31
      rw [hfin_eq, getReg_setPC']
      have h3r : s3.getReg r = s2.getReg r := by
        simp only [s3, gfStoreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setMem']
      rw [h3r, hs2_reg r h5 h6 h7 h13 h22 h28 h29 h30 h31,
          hs1_reg r h5 h13 h14 h15 h16 h17 h29 h30 h31]
    · intro w hout
      rw [hfin_mem_eq w, setDigestWords_getMem_of_outside s2 outAddr (a * b).bits w (by omega) hout]
      simp only [MachineState.getMem, hs2_mem, hs1_mem]
  · rw [show gfMulStepCount = 9 + (4 * 1605 + (4 + 1)) by unfold gfMulStepCount; omega,
        execute_compose_pure h9, execute_compose_pure hs2_exec,
        execute_compose_pure hst, hretStep]
    simp only [pure_bind, Execution.charge, instructionCycles, gfRetInstr, gfMulStepCount]

end CommitGolfCandidate.VcrSubGfMul
