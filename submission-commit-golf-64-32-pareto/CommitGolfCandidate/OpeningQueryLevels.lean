import CommitGolfCandidate.OpeningRounds
import CommitGolfCandidate.OpeningSeeds

/-!
# Opening Mode 1 BaseFold Query Level Emitters (`idx 630..806`)

Shared building blocks (`step_sd_x3`, `step_ld_x3`, `step_jal_x1`, `step_li5`),
the generic 15-instruction coset sibling-emit loop (`execute_emitSibLoop`),
and per-level query emitters `exec_level0`, `exec_level1`, `exec_level2`, `exec_level3`.
-/

namespace CommitGolfCandidate.OpeningQueryLevels

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate
open CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.Rv64Slice
open CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.VcrSubFull
open CommitGolfCandidate.ImageSlices
open CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.OpeningChunks
open CommitGolfCandidate.OpeningRoundHelpers
open CommitGolfCandidate.OpeningRoundFoldLoop

/-- Registers preserved across `om1-qm`/`om1-qs` (`621 → 817`). -/
def Om1QueriesPresReg (r : Reg) : Prop :=
  r ≠ .x1 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧
  r ≠ .x14 ∧ r ≠ .x20 ∧ r ≠ .x22 ∧ r ≠ .x25 ∧ r ≠ .x28

/-! ## Small Reusable Building Blocks -/

theorem mem_bytes_lt64 : MEMORY_BYTES < 2 ^ 64 := by decide

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat_ne_of_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h => by
  have := congrArg BitVec.toNat h
  rw [ofNat_toNat_lt ha, ofNat_toNat_lt hb] at this
  exact hne this

theorem hasSlice_append {img : Image} {base : Nat} {a b : List Instr}
    (ha : HasSlice img base a) (hb : HasSlice img (base + a.length) b) :
    HasSlice img base (a ++ b) := by
  refine ⟨by rw [List.length_append]; have := hb.1; omega, ha.2.1, fun k hk => ?_⟩
  rw [List.length_append] at hk
  by_cases h : k < a.length
  · rw [List.getElem?_append_left h]
    exact ha.2.2 k h
  · have h2 : k - a.length < b.length := by omega
    rw [List.getElem?_append_right (by omega),
        show base + k = (base + a.length) + (k - a.length) by omega]
    exact hb.2.2 (k - a.length) h2

theorem pc_add_four (idx : Nat) :
    BitVec.ofNat 64 (0x1000 + 4 * idx) + 4 = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) := by
  rw [show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1

theorem add_ofNat_eq (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv_shl_nat (k n : Nat) (h : k * 2 ^ n < 2 ^ 64) (hn : n < 64 := by decide) :
    BitVec.ofNat 64 k <<< (BitVec.ofNat 6 n).toNat = BitVec.ofNat 64 (k * 2 ^ n) := by
  have hk : k < 2 ^ 64 := by
    have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right k this) h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, ofNat_toNat_lt hk, ofNat_toNat_lt h, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem bv_xori_1 (u : Nat) (hu : u < 2 ^ 63) :
    BitVec.ofNat 64 u ^^^ signExtend12 0x001#12 = BitVec.ofNat 64 (u ^^^ 1) := by
  rw [show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by decide)]
  have h1 : (1 : Nat) < 2 ^ 63 := by decide
  have hlt : (u ^^^ 1) < 2 ^ 63 := Nat.xor_lt_two_pow hu h1
  rw [ofNat_toNat_lt (by omega)]

theorem bv_srli_1 (u : Nat) (hu : u < 2 ^ 64) :
    BitVec.ofNat 64 u >>> (0x01#6 : BitVec 6).toNat = BitVec.ofNat 64 (u / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, ofNat_toNat_lt hu, ofNat_toNat_lt (by omega),
      show (0x01#6 : BitVec 6).toNat = 1 by decide, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem bv_andi_mask (q mask : Nat) (hq : q < 32) (hm : mask < 2048) :
    BitVec.ofNat 64 q &&& signExtend12 (BitVec.ofNat 12 mask) = BitVec.ofNat 64 (q &&& mask) := by
  rw [signExtend12_ofNat_lt mask hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
  have hle : (q &&& mask) ≤ q := Nat.and_le_left
  rw [ofNat_toNat_lt (by omega)]

theorem bv_xori_small (q mask : Nat) (hq : q < 32) (hm : mask < 32) :
    BitVec.ofNat 64 q ^^^ signExtend12 (BitVec.ofNat 12 mask) = BitVec.ofNat 64 (q ^^^ mask) := by
  rw [signExtend12_ofNat_lt mask (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
  have hlt : (q ^^^ mask) < 32 := Nat.xor_lt_two_pow (n := 5) hq hm
  rw [ofNat_toNat_lt (by omega)]

theorem step_sd_x3 {idx off : Nat} {rs : Reg} (hoff : off < 2048) (halign : off % 8 = 0)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hf : fetch (submission.image .opening) s = some (.base (.SD .x3 rs (BitVec.ofNat 12 off)))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + off)) = s.getReg rs ∧
      (∀ r : Reg, s'.getReg r = s.getReg r) ∧
      (∀ w : Word, w ≠ BitVec.ofNat 64 (scratchState + off) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have hvalid : memoryArgumentsValid s (.SD .x3 rs (BitVec.ofNat 12 off)) = true := by
    simp only [memoryArgumentsValid, memAccess, accessValid, hx3, signExtend12_ofNat_lt off hoff,
      add_ofNat_eq, ofNat_toNat_lt (by unfold scratchState; omega : scratchState + off < 2 ^ 64),
      rangeValid, Bool.and_eq_true, decide_eq_true_eq]
    unfold scratchState MEMORY_BYTES; omega
  have hex := execute_step_base (submission.image .opening) s false (.SD .x3 rs (BitVec.ofNat 12 off)) hf rfl hvalid
  refine ⟨execInstrBr s (.SD .x3 rs (BitVec.ofNat 12 off)), ?_, ?_, ?_, ?_, hex⟩
  · simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  · simp only [execInstrBr, getMem_setPC', hx3, signExtend12_ofNat_lt off hoff, add_ofNat_eq, getMem_setMem_eq']
  · intro r; simp only [execInstrBr, getReg_setPC', getReg_setMem']
  · intro w hw; simp only [execInstrBr, getMem_setPC', hx3, signExtend12_ofNat_lt off hoff, add_ofNat_eq]
    exact getMem_setMem_ne' s (s.getReg rs) hw

theorem step_ld_x3 {idx off : Nat} {rd : Reg} (hrd : rd ≠ .x0) (hoff : off < 2048) (halign : off % 8 = 0)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hf : fetch (submission.image .opening) s = some (.base (.LD rd .x3 (BitVec.ofNat 12 off)))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      s'.getReg rd = s.getMem (BitVec.ofNat 64 (scratchState + off)) ∧
      (∀ r : Reg, r ≠ rd → s'.getReg r = s.getReg r) ∧
      s'.mem = s.mem ∧
      execute (submission.image .opening) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have hvalid : memoryArgumentsValid s (.LD rd .x3 (BitVec.ofNat 12 off)) = true := by
    simp only [memoryArgumentsValid, memAccess, accessValid, hx3, signExtend12_ofNat_lt off hoff,
      add_ofNat_eq, ofNat_toNat_lt (by unfold scratchState; omega : scratchState + off < 2 ^ 64),
      rangeValid, Bool.and_eq_true, decide_eq_true_eq]
    unfold scratchState MEMORY_BYTES; omega
  have hex := execute_step_base (submission.image .opening) s false (.LD rd .x3 (BitVec.ofNat 12 off)) hf rfl hvalid
  refine ⟨execInstrBr s (.LD rd .x3 (BitVec.ofNat 12 off)), ?_, ?_, ?_, ?_, hex⟩
  · simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  · simp only [execInstrBr, getReg_setPC', getReg_setReg_eq' _ _ hrd, hx3,
      signExtend12_ofNat_lt off hoff, add_ofNat_eq]
  · intro r hr; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  · simp only [execInstrBr, setPC_mem', setReg_mem']

theorem step_jal_x1 {idx dstIdx : Nat} {imm : BitVec 21}
    (hse : BitVec.ofNat 64 (0x1000 + 4 * idx) + signExtend21 imm = BitVec.ofNat 64 (0x1000 + 4 * dstIdx))
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hf : fetch (submission.image .opening) s = some (.base (.JAL .x1 imm))) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * dstIdx) ∧
      s'.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * (idx + 1)) ∧
      (∀ r : Reg, r ≠ .x1 → s'.getReg r = s.getReg r) ∧
      s'.mem = s.mem ∧
      execute (submission.image .opening) 1 s false = pure ⟨.unfinished, s', 1, 0⟩ := by
  have hex := execute_step_base (submission.image .opening) s false (.JAL .x1 imm) hf rfl rfl
  refine ⟨execInstrBr s (.JAL .x1 imm), ?_, ?_, ?_, ?_, hex⟩
  · simp only [execInstrBr, setPC_pc', hpc, hse]
  · simp only [execInstrBr, getReg_setPC', getReg_setReg_eq' _ _ (by decide : Reg.x1 ≠ .x0), hpc, pc_add_four]
  · intro r hr; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  · simp only [execInstrBr, setPC_mem', setReg_mem']

theorem step_li5 (rd : Reg) (hrd : rd ≠ .x0) (idx hi lo : Nat)
    (hhi : hi < 2048) (hlo : lo < 2048) (s : MachineState)
    (hsl : HasSlice (submission.image .opening) idx
      [.ADDI rd .x0 0x000#12, .SLLI rd rd 0x0b#6, .ADDI rd rd (BitVec.ofNat 12 hi),
       .SLLI rd rd 0x0b#6, .ADDI rd rd (BitVec.ofNat 12 lo)])
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (idx + 5)) ∧
      s'.getReg rd = BitVec.ofNat 64 (hi * 2048 + lo) ∧
      (∀ r : Reg, r ≠ rd → s'.getReg r = s.getReg r) ∧
      s'.mem = s.mem ∧
      execute (submission.image .opening) 5 s false = pure ⟨.unfinished, s', 5, 0⟩ := by
  let blk : List Instr :=
    [.ADDI rd .x0 0x000#12, .SLLI rd rd 0x0b#6, .ADDI rd rd (BitVec.ofNat 12 hi),
     .SLLI rd rd 0x0b#6, .ADDI rd rd (BitVec.ofNat 12 lo)]
  have hex := execute_linear_block (submission.image .opening) idx blk s false hsl hpc
    (by intro ins h; simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro j hj; simp only [blk, List.length_cons, List.length_nil] at hj; interval_cases j <;> rfl)
  obtain ⟨s', hs'⟩ : ∃ s', s' = blk.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show blk.length = 5 from rfl, ← hs'] at hex
  refine ⟨s', ?_, ?_, ?_, ?_, hex⟩
  · simp only [hs', blk, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  · have hzero : (0#64 + BitVec.ofNat 64 0 : Word) = BitVec.ofNat 64 0 := by decide
    have hhiLt : hi * 2 ^ 11 < 2 ^ 64 := by omega
    simp only [hs', blk, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq' _ _ hrd,
      getReg_x0', signExtend12_ofNat_lt 0 (by omega), signExtend12_ofNat_lt hi hhi,
      signExtend12_ofNat_lt lo hlo]
    rw [hzero, show (0x0b#6 : BitVec 6) = BitVec.ofNat 6 11 from rfl,
        bv_shl_nat 0 11 (by decide), Nat.zero_mul, add_ofNat_eq, Nat.zero_add,
        bv_shl_nat hi 11 hhiLt, add_ofNat_eq]
    rfl
  · intro r hr; simp only [hs', blk, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  · simp only [hs', blk, List.foldl, execInstrBr, setPC_mem', setReg_mem']

/-! ## Generic Coset Sibling-Emit Loop (15 Instructions, Used at Levels 0..3) -/

def emitSibLoopInstrs : List Instr :=
  [.XORI .x6 .x20 0x001#12, .SLLI .x6 .x6 0x05#6, .ADD .x22 .x14 .x6] ++
  copyDigestInstrs .x22 .x25 0 0 ++
  [.ADDI .x25 .x25 0x020#12, .SRLI .x20 .x20 0x01#6, .ADDI .x28 .x28 0xfff#12, .BNE .x28 .x0 0x1fc8#13]

private theorem se13_sib_back : signExtend13 0x1fc8#13 = BitVec.ofNat 64 (2 ^ 64 - 56) := by decide

private theorem pc_sib_back (loopIdx : Nat) (h : loopIdx < 1000) :
    BitVec.ofNat 64 (0x1000 + 4 * (loopIdx + 14)) + signExtend13 0x1fc8#13 =
      BitVec.ofNat 64 (0x1000 + 4 * loopIdx) := by
  rw [se13_sib_back, add_ofNat_eq]
  apply BitVec.eq_of_toNat_eq
  have hrew : 0x1000 + 4 * (loopIdx + 14) + (2 ^ 64 - 56) = (0x1000 + 4 * loopIdx) + 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hrew, Nat.add_mod_right]

private theorem emitSib_iter (loopIdx mtBase maxPow node rem pPtr : Nat)
    (hloop : loopIdx < 1000) (hmtA : mtBase % 8 = 0)
    (hpow1 : 1 ≤ maxPow) (hpow6 : maxPow ≤ 6)
    (hmtHi : mtBase + 32 * 2 ^ maxPow ≤ scratchState)
    (hnode : node < 2 ^ maxPow) (hrem : 1 ≤ rem) (hremLt : rem < 8)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 0x480 ≤ pPtr) (hpHi : pPtr + 32 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hsl : HasSlice (submission.image .opening) loopIdx emitSibLoopInstrs)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * loopIdx))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 mtBase)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 node)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 rem) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if rem - 1 = 0 then loopIdx + 15 else loopIdx)) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (node / 2) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) ∧
      s'.getReg .x28 = BitVec.ofNat 64 (rem - 1) ∧
      readDigest s' pPtr = readDigest s (mtBase + 32 * (node ^^^ 1)) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x20 → r ≠ .x22 → r ≠ .x25 → r ≠ .x28 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < pPtr ∨ pPtr + 32 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 15 s false = pure ⟨.unfinished, s', 15, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hpowLe : 2 ^ maxPow ≤ 64 := Nat.pow_le_pow_right (by decide) hpow6
  have h1lt : 1 < 2 ^ maxPow := by
    have : 2 ^ 1 ≤ 2 ^ maxPow := Nat.pow_le_pow_right (by decide) hpow1; omega
  have hxorLt : (node ^^^ 1) < 2 ^ maxPow := Nat.xor_lt_two_pow (n := maxPow) hnode h1lt
  let pre : List Instr := [.XORI .x6 .x20 0x001#12, .SLLI .x6 .x6 0x05#6, .ADD .x22 .x14 .x6]
  have hslPre : HasSlice (submission.image .opening) loopIdx pre :=
    hasSlice_extract hsl 0 (by decide) (by decide)
  have h1 := execute_linear_block (submission.image .opening) loopIdx pre s false hslPre hpc
    (by intro ins h; simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> rfl)
    (by intro j hj; simp only [pre, List.length_cons, List.length_nil] at hj; interval_cases j <;> rfl)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = pre.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show pre.length = 3 from rfl, ← hs1] at h1
  have h1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (loopIdx + 3)) := by
    simp only [hs1, pre, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have h1_mem : s1.mem = s.mem := by simp only [hs1, pre, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have h1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x22 → s1.getReg r = s.getReg r := fun r h6 h22 => by
    simp only [hs1, pre, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h6, h22, not_false_eq_true]
  have h1_x22 : s1.getReg .x22 = BitVec.ofNat 64 (mtBase + 32 * (node ^^^ 1)) := by
    simp only [hs1, pre, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, hx20, hx14]
    rw [bv_xori_1 node (by omega), show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl,
        bv_shl_nat (node ^^^ 1) 5 (by omega), add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hslCp : HasSlice (submission.image .opening) (loopIdx + 3) (copyDigestInstrs .x22 .x25 0 0) :=
    hasSlice_extract hsl 3 (by decide) (by decide)
  have hfInc : fetch (submission.image .opening)
      (s1.setPC (BitVec.ofNat 64 (0x1000 + 4 * (loopIdx + 3 + 8)))) = some (.base (.ADDI .x25 .x25 0x020#12)) := by
    have hf := fetch_of_hasSlice hsl (s1.setPC (BitVec.ofNat 64 (0x1000 + 4 * (loopIdx + 3 + 8)))) 11 (by decide)
      (by simp only [setPC_pc'])
    simpa [emitSibLoopInstrs, copyDigestInstrs] using hf
  rcases execute_emitDigest_post (submission.image .opening) (loopIdx + 3) .x22 0
    (mtBase + 32 * (node ^^^ 1)) pPtr s1 hslCp hfInc h1_pc h1_x22
    (by rw [h1_reg .x25 (by decide) (by decide), hx25]) (by decide) (by omega) (by omega)
    (by omega) hpA (by unfold scratchState at hmtHi; omega) hpHi
    (Or.inl (by omega)) with ⟨s2, h2_pc, h2_x25, h2_rd, h2_reg, h2_mem, h2_ex⟩
  let tail : List Instr := [.SRLI .x20 .x20 0x01#6, .ADDI .x28 .x28 0xfff#12]
  have hslTail : HasSlice (submission.image .opening) (loopIdx + 12) tail :=
    hasSlice_extract hsl 12 (by decide) (by decide)
  have h3 := execute_linear_block (submission.image .opening) (loopIdx + 12) tail s2 false hslTail
    h2_pc
    (by intro ins h; simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl)
    (by intro j hj; simp only [tail, List.length_cons, List.length_nil] at hj; interval_cases j <;> rfl)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = tail.foldl execInstrBr s2 := ⟨_, rfl⟩
  rw [show tail.length = 2 from rfl, ← hs3] at h3
  have h3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (loopIdx + 14)) := by
    simp only [hs3, tail, List.foldl, execInstrBr, setPC_pc', h2_pc, pc_add_four]
  have h3_mem : s3.mem = s2.mem := by simp only [hs3, tail, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have h3_reg : ∀ r : Reg, r ≠ .x20 → r ≠ .x28 → s3.getReg r = s2.getReg r := fun r h20 h28 => by
    simp only [hs3, tail, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h20, h28, not_false_eq_true]
  have h3_x20 : s3.getReg .x20 = BitVec.ofNat 64 (node / 2) := by
    simp only [hs3, tail, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true]
    rw [h2_reg .x20 (by decide) (by decide), h1_reg .x20 (by decide) (by decide), hx20, bv_srli_1 node (by omega)]
  have h3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (rem - 1) := by
    simp only [hs3, tail, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true]
    rw [h2_reg .x28 (by decide) (by decide), h1_reg .x28 (by decide) (by decide), hx28,
        show signExtend12 0xfff#12 = BitVec.ofNat 64 (2 ^ 64 - 1) by decide, add_ofNat_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show rem + (2 ^ 64 - 1) = (rem - 1) + 2 ^ 64 by omega, Nat.add_mod_right]
  have hfBne : fetch (submission.image .opening) s3 = some (.base (.BNE .x28 .x0 0x1fc8#13)) := by
    have hf := fetch_of_hasSlice hsl s3 14 (by decide) h3_pc
    simpa [emitSibLoopInstrs, copyDigestInstrs] using hf
  have h4 := execute_step_base (submission.image .opening) s3 false (.BNE .x28 .x0 0x1fc8#13) hfBne rfl rfl
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = execInstrBr s3 (.BNE .x28 .x0 0x1fc8#13) := ⟨_, rfl⟩
  rw [← hs4] at h4
  have h4_mem : s4.mem = s2.mem := by
    rw [hs4, execInstrBr_br_mem s3 _ (Or.inl ⟨.x28, .x0, 0x1fc8#13, rfl⟩), h3_mem]
  have h4_reg : ∀ r : Reg, s4.getReg r = s3.getReg r := fun r => by
    rw [hs4, execInstrBr_br_getReg s3 _ r (Or.inl ⟨.x28, .x0, 0x1fc8#13, rfl⟩)]
  refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs4]; simp only [execInstrBr, h3_x28, getReg_x0', h3_pc]
    by_cases h0 : rem - 1 = 0
    · simp only [h0, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, setPC_pc', pc_add_four]
    · have hne : (BitVec.ofNat 64 (rem - 1) != 0#64) = true := by
        rw [bne_iff_ne]; exact ofNat_ne_of_ne (by omega) (by decide) h0
      simp only [h0, hne, ↓reduceIte, setPC_pc', pc_sib_back loopIdx hloop]
  · rw [h4_reg, h3_x20]
  · rw [h4_reg, h3_reg .x25 (by decide) (by decide), h2_x25]
  · rw [h4_reg, h3_x28]
  · rw [readDigest_congr s4 s2 _ (fun _ _ => by simp only [MachineState.getMem, h4_mem]), h2_rd, Nat.add_zero,
        readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, h1_mem])]
  · intro r h6 h20 h22 h25 h28
    rw [h4_reg, h3_reg r h20 h28, h2_reg r h6 h25, h1_reg r h6 h22]
  · intro w hw
    have hm : s4.getMem w = s2.getMem w := by simp only [MachineState.getMem, h4_mem]
    rw [hm, h2_mem w hw]; simp only [MachineState.getMem, h1_mem]
  · rw [show (15 : Nat) = 3 + (9 + (2 + 1)) from rfl,
        execute_compose_pure h1, execute_compose_pure h2_ex, execute_compose_pure h3, h4]
    simp only [pure_bind, Execution.charge, instructionCycles]

theorem execute_emitSibLoop (loopIdx mtBase maxPow : Nat)
    (hloop : loopIdx < 1000) (hmtA : mtBase % 8 = 0)
    (hpow1 : 1 ≤ maxPow) (hpow6 : maxPow ≤ 6)
    (hmtHi : mtBase + 32 * 2 ^ maxPow ≤ scratchState)
    (hsl : HasSlice (submission.image .opening) loopIdx emitSibLoopInstrs) :
    ∀ (depth : Nat), 1 ≤ depth → depth < 8 →
    ∀ (node pPtr : Nat), node < 2 ^ maxPow →
    pPtr % 8 = 0 → scratchState + 0x480 ≤ pPtr → pPtr + 32 * depth ≤ MEMORY_BYTES →
    ∀ (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * loopIdx) →
      s.getReg .x14 = BitVec.ofNat 64 mtBase →
      s.getReg .x20 = BitVec.ofNat 64 node →
      s.getReg .x25 = BitVec.ofNat 64 pPtr →
      s.getReg .x28 = BitVec.ofNat 64 depth →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (loopIdx + 15)) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 32 * depth) ∧
        (∀ lvl < depth, readDigest s' (pPtr + 32 * lvl) = readDigest s (mtBase + 32 * ((node / 2 ^ lvl) ^^^ 1))) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x20 → r ≠ .x22 → r ≠ .x25 → r ≠ .x28 → s'.getReg r = s.getReg r) ∧
        (∀ w : Word, (w.toNat < pPtr ∨ pPtr + 32 * depth ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
        execute (submission.image .opening) (15 * depth) s false = pure ⟨.unfinished, s', 15 * depth, 0⟩ := by
  have h1lt : 1 < 2 ^ maxPow := by
    have : 2 ^ 1 ≤ 2 ^ maxPow := Nat.pow_le_pow_right (by decide) hpow1; omega
  intro depth
  induction depth with
  | zero => intro h; omega
  | succ d ih =>
    intro _ hdLt node pPtr hnode hpA hpLo hpHi s hpc hx14 hx20 hx25 hx28
    rcases emitSib_iter loopIdx mtBase maxPow node (d + 1) pPtr hloop hmtA hpow1 hpow6 hmtHi hnode (by omega) hdLt
      hpA hpLo (by omega) s hsl hpc hx14 hx20 hx25 hx28 with
      ⟨s1, h1_pc, h1_x20, h1_x25, h1_x28, h1_rd, h1_reg, h1_mem, h1_ex⟩
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.add_sub_cancel, ↓reduceIte, Nat.mul_one] at h1_pc h1_ex ⊢
      refine ⟨s1, h1_pc, h1_x25, ?_, h1_reg, h1_mem, h1_ex⟩
      intro lvl hlvl
      have h0 : lvl = 0 := by omega
      subst h0; simpa only [Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.div_one] using h1_rd
    · simp only [Nat.add_sub_cancel, hd0, ↓reduceIte] at h1_pc h1_x28
      rcases ih (by omega) (by omega) (node / 2) (pPtr + 32) (by omega) (by omega) (by omega) (by omega)
        s1 h1_pc (by rw [h1_reg .x14 (by decide) (by decide) (by decide) (by decide) (by decide), hx14])
        h1_x20 h1_x25 h1_x28 with ⟨s2, h2_pc, h2_x25, h2_sib, h2_reg, h2_mem, h2_ex⟩
      have hpLt64 : pPtr + 32 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) mem_bytes_lt64
      have hscrLt64 : scratchState < 2 ^ 64 := by decide
      refine ⟨s2, h2_pc, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h2_x25]; congr 1; omega
      · intro lvl hlvl
        rcases lvl with _ | lvl'
        · simp only [Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.div_one]
          rw [readDigest_congr s2 s1 _ (fun j hj => h2_mem _ (Or.inl (by
            rw [ofNat_toNat_lt (by omega)]; omega))), h1_rd]
        · have hs := h2_sib lvl' (by omega)
          rw [show pPtr + 32 * (lvl' + 1) = (pPtr + 32) + 32 * lvl' by omega, hs,
              Nat.div_div_eq_div_mul, show 2 * 2 ^ lvl' = 2 ^ (lvl' + 1) by rw [Nat.pow_succ']]
          have hxorLt : (node / 2 ^ (lvl' + 1)) ^^^ 1 < 2 ^ maxPow :=
            Nat.xor_lt_two_pow (n := maxPow) (by have := Nat.div_le_self node (2 ^ (lvl' + 1)); omega) h1lt
          exact readDigest_congr s1 s _ (fun j hj => h1_mem _ (Or.inl (by
            have haddrLt : mtBase + 32 * ((node / 2 ^ (lvl' + 1)) ^^^ 1) + 8 * j < scratchState := by omega
            rw [ofNat_toNat_lt (Nat.lt_trans haddrLt hscrLt64)]; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le haddrLt (Nat.le_add_right _ _)) hpLo)))
      · intro r h6 h20 h22 h25 h28; rw [h2_reg r h6 h20 h22 h25 h28, h1_reg r h6 h20 h22 h25 h28]
      · intro w hw
        rw [h2_mem w (by rcases hw with h | h; left; omega; right; omega),
            h1_mem w (by rcases hw with h | h; left; omega; right; omega)]
      · rw [show 15 * (d + 1) = 15 + 15 * d by omega, execute_compose_pure h1_ex, h2_ex]
        simp only [pure_bind, Execution.charge]

/-! ## Pure Bitwise Lemmas for Coset Sibling Indices -/

private theorem xor16_eq_coset1 (q : Nat) (hq : q < 32) :
    (q ^^^ 16) = (if 16 ≤ q then q % 16 else q % 16 + 16) := by
  interval_cases q <;> decide

private theorem and15_xor8_eq_coset2 (q : Nat) (hq : q < 32) :
    ((q &&& 15) ^^^ 8) = (if 8 ≤ q % 16 then q % 8 else q % 8 + 8) := by
  interval_cases q <;> decide

private theorem and7_xor4_eq_coset3 (q : Nat) (hq : q < 32) :
    ((q &&& 7) ^^^ 4) = (if 4 ≤ q % 8 then q % 4 else q % 4 + 4) := by
  interval_cases q <;> decide

private theorem and_mod_eq (q : Nat) (hq : q < 32) :
    (q &&& 15) = q % 16 ∧ (q &&& 7) = q % 8 ∧ (q &&& 3) = q % 4 := by
  interval_cases q <;> decide

private theorem savedQ_lt_64 : scratchState + offSavedQ < 2 ^ 64 := by decide
private theorem savedQ_lt_base : scratchState + offSavedQ < scratchState + 0x480 := by decide
private theorem scratch_le_mem : scratchState ≤ MEMORY_BYTES := by decide
private theorem scratch_lt_64 : scratchState < 2 ^ 64 := by decide

private theorem xor1_pos_of_ge2 {n : Nat} (h : 2 ≤ n) : 1 ≤ n ^^^ 1 := by
  by_contra h0
  have hz : n ^^^ 1 = 0 := by omega
  have h1 := congrArg (· ^^^ 1) hz
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1
  omega

private theorem le_pPtr_of_le_scratch {a pPtr : Nat} (ha : a ≤ scratchState) (hp : scratchState + 0x480 ≤ pPtr) :
    a ≤ pPtr :=
  Nat.le_trans ha (Nat.le_trans (Nat.le_add_right scratchState 0x480) hp)

private theorem lt_pPtr_of_lt_scratch {a pPtr : Nat} (ha : a < scratchState) (hp : scratchState + 0x480 ≤ pPtr) :
    a < pPtr :=
  Nat.lt_of_lt_of_le ha (Nat.le_trans (Nat.le_add_right scratchState 0x480) hp)

/-! ## Per-Level Query Emitters (Levels 0, 1, 2, 3) -/

/-- Level 0 (`idx 630 → 679`, 109 steps): emits `L0, R0, sib0[0..4]` (224 B). -/
theorem exec_level0 (compress : Compression) (c0 : Fin 64 → GF256)
    (q pPtr : Nat) (hq : q < 32)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 0x480 ≤ pPtr) (hpHi : pPtr + 224 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 630))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 q)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hsQ : s.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q)
    (hc0 : ∀ i (hi : i < 64), readDigest s (bfCodeAddr 0 + 32 * i) = (c0 ⟨i, hi⟩).bits)
    (hmt0 : ∀ u, 1 ≤ u → u < 64 → readDigest s (bfMtAddr 0 + 32 * u) = cosetNode compress 0 (by omega) c0 u) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 679) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 224) ∧
      readDigest s' pPtr = gfToDigest (c0 ⟨q, by omega⟩) ∧
      readDigest s' (pPtr + 32) = gfToDigest (c0 ⟨q + 32, by omega⟩) ∧
      ((List.range 5).map fun k => readDigest s' (pPtr + 64 + 32 * k)) =
        cosetSiblings compress 0 (by omega) c0 q ∧
      (∀ r : Reg, Om1QueriesPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < pPtr ∨ pPtr + 224 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 109 s false = pure ⟨.unfinished, s', 109, 0⟩ := by
  have hpLt64 : pPtr + 224 < 2 ^ 64 := Nat.lt_of_le_of_lt hpHi mem_bytes_lt64
  have hc0Hi : bfCodeAddr 0 + 32 * 64 ≤ scratchState := by decide
  have hm0Hi : bfMtAddr 0 + 32 * 64 ≤ scratchState := by decide
  have hf630 : fetch (submission.image .opening) s = some (.base (.SLLI .x6 .x10 0x05#6)) :=
    fetch_of_chunk hasSlice_chunkRound3 75 _ s (by decide) (by decide) hpc
  have h1 := execute_step_base (submission.image .opening) s false (.SLLI .x6 .x10 0x05#6) hf630 rfl rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = execInstrBr s (.SLLI .x6 .x10 0x05#6) := ⟨_, rfl⟩; rw [← hs1] at h1
  have h1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 631) := by rw [hs1]; simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  have h1_mem : s1.mem = s.mem := by rw [hs1]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have h1_reg : ∀ r, r ≠ .x6 → s1.getReg r = s.getReg r := fun r hr => by rw [hs1]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have h1_x6 : s1.getReg .x6 = BitVec.ofNat 64 (32 * q) := by
    rw [hs1]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true, hx10]
    rw [show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_nat q 5 (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
  rcases step_li5 .x7 (by decide) 631 1 0 (by decide) (by decide) s1
    (slice_of_chunk hasSlice_chunkRound3 76 (by decide) (by decide)) h1_pc with
    ⟨s2, h2_pc, h2_x7, h2_reg, h2_mem, h2_ex⟩
  have hf636 : fetch (submission.image .opening) s2 = some (.base (.ADD .x22 .x7 .x6)) :=
    fetch_of_chunk hasSlice_chunkRound3 81 _ s2 (by decide) (by decide) h2_pc
  have h3 := execute_step_base (submission.image .opening) s2 false (.ADD .x22 .x7 .x6) hf636 rfl rfl
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = execInstrBr s2 (.ADD .x22 .x7 .x6) := ⟨_, rfl⟩; rw [← hs3] at h3
  have h3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 637) := by rw [hs3]; simp only [execInstrBr, setPC_pc', h2_pc, pc_add_four]
  have h3_mem : s3.mem = s.mem := by rw [hs3]; simp only [execInstrBr, setPC_mem', setReg_mem', h2_mem, h1_mem]
  have h3_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x22 → s3.getReg r = s.getReg r := fun r h6 h7 h22 => by
    rw [hs3]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h22, h2_reg r h7, h1_reg r h6]
  have h3_x22 : s3.getReg .x22 = BitVec.ofNat 64 (bfCodeAddr 0 + 32 * q) := by
    rw [hs3]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true, h2_x7,
      h2_reg .x6 (by decide), h1_x6, add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by simp only [bfCodeAddr, scratchC0])
  have hc0qLe : bfCodeAddr 0 + 32 * q + 0 + 32 ≤ scratchState := by
    have : 32 * q + 32 ≤ 32 * 64 := by omega
    exact Nat.le_trans (by omega) hc0Hi
  rcases execute_emitDigest_post (submission.image .opening) 637 .x22 0 (bfCodeAddr 0 + 32 * q) pPtr s3
    (slice_of_chunk hasSlice_chunkRound3 82 (by decide) (by decide))
    (fetch_of_chunk hasSlice_chunkRound3 90 _ _ (by decide) (by decide) (by simp only [setPC_pc']))
    h3_pc h3_x22 (by rw [h3_reg .x25 (by decide) (by decide) (by decide), hx25]) (by decide) (by omega) (by omega)
    (by simp only [bfCodeAddr, scratchC0]; omega) hpA
    (Nat.le_trans hc0qLe scratch_le_mem)
    (Nat.le_trans (by omega) hpHi)
    (Or.inl (le_pPtr_of_le_scratch hc0qLe hpLo)) with
    ⟨s4, h4_pc, h4_x25, h4_L0, h4_reg, h4_mem, h4_ex⟩
  have hf646 : fetch (submission.image .opening) s4 = some (.base (.ADDI .x22 .x22 0x400#12)) :=
    fetch_of_chunk hasSlice_chunkRound3 91 _ s4 (by decide) (by decide) h4_pc
  have h5 := execute_step_base (submission.image .opening) s4 false (.ADDI .x22 .x22 0x400#12) hf646 rfl rfl
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = execInstrBr s4 (.ADDI .x22 .x22 0x400#12) := ⟨_, rfl⟩; rw [← hs5] at h5
  have h5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 647) := by rw [hs5]; simp only [execInstrBr, setPC_pc', h4_pc, pc_add_four]
  have h5_mem : s5.mem = s4.mem := by rw [hs5]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have h5_reg : ∀ r, r ≠ .x22 → s5.getReg r = s4.getReg r := fun r hr => by rw [hs5]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have h5_x22 : s5.getReg .x22 = BitVec.ofNat 64 (bfCodeAddr 0 + 32 * (q + 32)) := by
    rw [hs5]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
      h4_reg .x22 (by decide) (by decide), h3_x22, signExtend12_ofNat_lt 0x400 (by omega), add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hc0rLe : bfCodeAddr 0 + 32 * (q + 32) + 0 + 32 ≤ scratchState := by
    have h1 : bfCodeAddr 0 + 32 * (q + 32) + 0 + 32 ≤ bfCodeAddr 0 + 32 * 64 := by
      rw [Nat.add_zero, Nat.add_assoc]
      exact Nat.add_le_add_left (by omega) _
    exact Nat.le_trans h1 hc0Hi
  rcases execute_emitDigest_post (submission.image .opening) 647 .x22 0 (bfCodeAddr 0 + 32 * (q + 32)) (pPtr + 32) s5
    (slice_of_chunk hasSlice_chunkRound3 92 (by decide) (by decide))
    (fetch_of_chunk hasSlice_chunkSeeds 0 _ _ (by decide) (by decide) (by simp only [setPC_pc']))
    h5_pc h5_x22 (by rw [h5_reg .x25 (by decide), h4_x25]) (by decide) (by omega) (by omega)
    (by simp only [bfCodeAddr, scratchC0]; omega) (by omega)
    (Nat.le_trans hc0rLe scratch_le_mem)
    (Nat.le_trans (by omega) hpHi)
    (Or.inl (Nat.le_trans (le_pPtr_of_le_scratch hc0rLe hpLo) (Nat.le_add_right pPtr 32))) with
    ⟨s6, h6_pc, h6_x25, h6_R0, h6_reg, h6_mem, h6_ex⟩
  rcases step_li5 .x14 (by decide) 656 2 0 (by decide) (by decide) s6
    (slice_of_chunk hasSlice_chunkSeeds 1 (by decide) (by decide)) h6_pc with
    ⟨s7, h7_pc, h7_x14, h7_reg, h7_mem, h7_ex⟩
  have h7_x3 : s7.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h7_reg .x3 (by decide), h6_reg .x3 (by decide) (by decide), h5_reg .x3 (by decide),
        h4_reg .x3 (by decide) (by decide), h3_reg .x3 (by decide) (by decide) (by decide), hx3]
  rcases step_ld_x3 (idx := 661) (off := offSavedQ) (rd := .x20) (by decide) (by decide) (by decide) s7 h7_pc h7_x3
    (fetch_of_chunk hasSlice_chunkSeeds 6 _ s7 (by decide) (by decide) h7_pc) with
    ⟨s8, h8_pc, h8_x20_raw, h8_reg, h8_mem, h8_ex⟩
  have hm54_all : ∀ w, s5.getMem w = s4.getMem w := fun _ => by simp only [MachineState.getMem, h5_mem]
  have hm3s_all : ∀ w, s3.getMem w = s.getMem w := fun _ => by simp only [MachineState.getMem, h3_mem]
  have h8_x20_q : s8.getReg .x20 = BitVec.ofNat 64 q := by
    rw [h8_x20_raw]; simp only [MachineState.getMem, h7_mem]
    have htn : (BitVec.ofNat 64 (scratchState + offSavedQ)).toNat < pPtr := by
      rw [ofNat_toNat_lt savedQ_lt_64]; exact Nat.lt_of_lt_of_le savedQ_lt_base hpLo
    have htn32 : (BitVec.ofNat 64 (scratchState + offSavedQ)).toNat < pPtr + 32 := Nat.lt_of_lt_of_le htn (by omega)
    change s6.getMem _ = _
    rw [h6_mem _ (Or.inl htn32), hm54_all, h4_mem _ (Or.inl htn), hm3s_all, hsQ]
  let setNode : List Instr := [.ADDI .x20 .x20 0x020#12, .ADDI .x28 .x0 0x005#12]
  have h9 := execute_linear_block (submission.image .opening) 662 setNode s8 false
    (slice_of_chunk hasSlice_chunkSeeds 7 (by decide) (by decide)) h8_pc
    (by intro ins h; simp only [setNode, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl)
    (by intro j hj; simp only [setNode, List.length_cons, List.length_nil] at hj; interval_cases j <;> rfl)
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = setNode.foldl execInstrBr s8 := ⟨_, rfl⟩
  rw [show setNode.length = 2 from rfl, ← hs9] at h9
  have h9_pc : s9.pc = BitVec.ofNat 64 (0x1000 + 4 * 664) := by
    simp only [hs9, setNode, List.foldl, execInstrBr, setPC_pc', h8_pc, pc_add_four]
  have h9_mem : s9.mem = s6.mem := by simp only [hs9, setNode, List.foldl, execInstrBr, setPC_mem', setReg_mem', h8_mem, h7_mem]
  have h9_reg : ∀ r, r ≠ .x20 → r ≠ .x28 → s9.getReg r = s8.getReg r := fun r h20 h28 => by
    simp only [hs9, setNode, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h20, h28, not_false_eq_true]
  rcases execute_emitSibLoop 664 (bfMtAddr 0) 6 (by omega) (by decide)
    (by omega) (by omega) hm0Hi
    (slice_of_chunk hasSlice_chunkSeeds 9 (by decide) (by decide))
    5 (by omega) (by omega) (q + 32) (pPtr + 64) (by omega) (by omega)
    (Nat.le_trans hpLo (by omega)) (Nat.le_trans (by omega) hpHi) s9 h9_pc
    (by rw [h9_reg .x14 (by decide) (by decide), h8_reg .x14 (by decide), h7_x14]; rfl)
    (by simp only [hs9, setNode, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setReg_eq',
        ne_eq, reduceCtorEq, not_false_eq_true, h8_x20_q, signExtend12_ofNat_lt 0x20 (by omega), add_ofNat_eq])
    (by rw [h9_reg .x25 (by decide) (by decide), h8_reg .x25 (by decide), h7_reg .x25 (by decide), h6_x25])
    (by simp only [hs9, setNode, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
        ne_eq, reduceCtorEq, not_false_eq_true]; decide) with
    ⟨s10, h10_pc, h10_x25, h10_sib, h10_reg, h10_mem, h10_ex⟩
  have h6_mem_out : ∀ w : Word, w.toNat < pPtr ∨ pPtr + 64 ≤ w.toNat → s6.getMem w = s.getMem w := fun w hw => by
    rw [h6_mem w (by rcases hw with h | h; left; omega; right; omega),
        show s5.getMem w = s4.getMem w by simp only [MachineState.getMem, h5_mem],
        h4_mem w (by rcases hw with h | h; left; omega; right; omega)]
    simp only [MachineState.getMem, h3_mem]
  refine ⟨s10, h10_pc, h10_x25, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readDigest_congr s10 s6 _ (fun j hj => by
      rw [h10_mem _ (Or.inl (by rw [ofNat_toNat_lt (by omega)]; omega))]
      simp only [MachineState.getMem, h9_mem]),
      readDigest_congr s6 s4 _ (fun j hj => by
        rw [h6_mem _ (Or.inl (by rw [ofNat_toNat_lt (by omega)]; omega))]
        simp only [MachineState.getMem, h5_mem]),
      h4_L0, Nat.add_zero, readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, h3_mem]), hc0 q (by omega)]
    rfl
  · rw [readDigest_congr s10 s6 _ (fun j hj => by
      rw [h10_mem _ (Or.inl (by rw [ofNat_toNat_lt (by omega)]; omega))]
      simp only [MachineState.getMem, h9_mem]),
      h6_R0, Nat.add_zero,
      readDigest_congr s5 s _ (fun j hj => by
        have hltS : bfCodeAddr 0 + 32 * (q + 32) + 8 * j < scratchState := by omega
        rw [hm54_all, h4_mem _ (Or.inl (by rw [ofNat_toNat_lt (Nat.lt_trans hltS scratch_lt_64)]; exact lt_pPtr_of_lt_scratch hltS hpLo)), hm3s_all]),
      hc0 (q + 32) (by omega)]
    rfl
  · unfold cosetSiblings cosetTreeDepth
    apply List.ext_getElem (by simp)
    intro lvl hlvl _
    simp only [List.getElem_map, List.getElem_range, bfCodeLen, Nat.reduceSub, Nat.reducePow, Nat.reduceMul]
    have hhl : lvl < 5 := by simpa using hlvl
    have hxor_lt : ((q + 32) / 2 ^ lvl) ^^^ 1 < 64 :=
      Nat.xor_lt_two_pow (n := 6) (by have := Nat.div_le_self (q + 32) (2 ^ lvl); omega) (by decide)
    have hm96_all : ∀ w, s9.getMem w = s6.getMem w := fun _ => by simp only [MachineState.getMem, h9_mem]
    rw [h10_sib lvl hhl,
        readDigest_congr s9 s _ (fun j hj => by
          have hltS : bfMtAddr 0 + 32 * (((q + 32) / 2 ^ lvl) ^^^ 1) + 8 * j < scratchState := by omega
          rw [hm96_all]
          exact h6_mem_out _ (Or.inl (by rw [ofNat_toNat_lt (Nat.lt_trans hltS scratch_lt_64)]; exact lt_pPtr_of_lt_scratch hltS hpLo)))]
    have hxor_pos : 1 ≤ ((q + 32) / 2 ^ lvl) ^^^ 1 :=
      xor1_pos_of_ge2 (by
        have hpow : 2 ^ lvl ≤ 16 := by interval_cases lvl <;> decide
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega))
    rw [show 4 * 2 ^ (4 - (0 + 1)) + q = q + 32 by omega, hmt0 _ hxor_pos hxor_lt]
  · intro r ⟨_, h6, h7, _, _, _, _, h14, h20, h22, h25, h28⟩
    rw [h10_reg r h6 h20 h22 h25 h28, h9_reg r h20 h28, h8_reg r h20, h7_reg r h14,
        h6_reg r h6 h25, h5_reg r h22, h4_reg r h6 h25, h3_reg r h6 h7 h22]
  · intro w hw
    rw [h10_mem w (by rcases hw with h | h; left; omega; right; omega),
        show s9.getMem w = s6.getMem w by simp only [MachineState.getMem, h9_mem],
        h6_mem_out w (by rcases hw with h | h; left; omega; right; omega)]
  · rw [show (109 : Nat) = 1 + (5 + (1 + (9 + (1 + (9 + (5 + (1 + (2 + 75)))))))) from rfl,
        execute_compose_pure h1, execute_compose_pure h2_ex, execute_compose_pure h3,
        execute_compose_pure h4_ex, execute_compose_pure h5, execute_compose_pure h6_ex,
        execute_compose_pure h7_ex, execute_compose_pure h8_ex, execute_compose_pure h9, h10_ex]
    simp only [pure_bind, Execution.charge, instructionCycles]

private theorem level123_bounds (j : Nat) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (q : Nat) (hq : q < 32) :
    bfCodeAddr j % 8 = 0 ∧ bfCodeAddr j + 32 * bfCodeLen j ≤ scratchState ∧
    bfMtAddr j % 8 = 0 ∧ bfMtAddr j + 32 * bfCodeLen j ≤ scratchState ∧
    bfCodeLen j = 2 ^ (6 - j) ∧ bfCodeLen j = 2 * bfCodeLen (j + 1) ∧
    bfCodeLen (j + 1) ≤ 16 ∧ 1 ≤ bfCodeLen (j + 1) ∧
    2 ≤ cosetTreeDepth j ∧ cosetTreeDepth j ≤ 4 ∧
    (q &&& (bfCodeLen (j + 1) - 1)) = q % bfCodeLen (j + 1) ∧
    2 ^ (cosetTreeDepth j - 1) * 2 = bfCodeLen (j + 1) := by
  have ⟨h15, h7, h3⟩ := and_mod_eq q hq
  interval_cases j
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h15, by decide⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h7, by decide⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h3, by decide⟩

/-- Shared emitter for Levels 1, 2, 3 (`coset_j` + `sib_j`). -/
private theorem exec_level_123 (compress : Compression) (j : Nat) (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (cj : Fin (bfCodeLen j) → GF256) (q pPtr : Nat) (hq : q < 32)
    (baseIdx codeHi codeLo mtHi mtLo : Nat) (cIdx nodeInit : Nat)
    (hbase : baseIdx < 800)
    (hcodeHi : codeHi < 2048) (hcodeLo : codeLo < 2048)
    (hmtHi : mtHi < 2048) (hmtLo : mtLo < 2048)
    (hcodeAddr : codeHi * 2048 + codeLo = bfCodeAddr j)
    (hmtAddr : mtHi * 2048 + mtLo = bfMtAddr j)
    (hcIdx : cIdx < bfCodeLen j)
    (hnodeInit : nodeInit = bfCodeLen (j + 1) + (q % bfCodeLen (j + 1)))
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 0x480 ≤ pPtr)
    (hpHi : pPtr + 32 * (1 + cosetTreeDepth j) ≤ MEMORY_BYTES)
    (preSteps : Nat) (hpreLt : preSteps < 10) (s : MachineState)
    (hpre : ∃ s1,
      s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + preSteps)) ∧
      s1.getReg .x6 = BitVec.ofNat 64 (32 * cIdx) ∧
      (∀ r : Reg, r ≠ .x6 → s1.getReg r = s.getReg r) ∧
      s1.mem = s.mem ∧
      execute (submission.image .opening) preSteps s false = pure ⟨.unfinished, s1, preSteps, 0⟩)
    (hslLiC : HasSlice (submission.image .opening) (baseIdx + preSteps)
      [.ADDI .x7 .x0 0x000#12, .SLLI .x7 .x7 0x0b#6, .ADDI .x7 .x7 (BitVec.ofNat 12 codeHi),
       .SLLI .x7 .x7 0x0b#6, .ADDI .x7 .x7 (BitVec.ofNat 12 codeLo)])
    (hfAdd : ∀ st, st.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + preSteps + 5)) →
      fetch (submission.image .opening) st = some (.base (.ADD .x22 .x7 .x6)))
    (hslCp : HasSlice (submission.image .opening) (baseIdx + preSteps + 6) (copyDigestInstrs .x22 .x25 0 0))
    (hfInc : ∀ st, st.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + preSteps + 14)) →
      fetch (submission.image .opening) st = some (.base (.ADDI .x25 .x25 0x020#12)))
    (hslLiM : HasSlice (submission.image .opening) (baseIdx + preSteps + 15)
      [.ADDI .x14 .x0 0x000#12, .SLLI .x14 .x14 0x0b#6, .ADDI .x14 .x14 (BitVec.ofNat 12 mtHi),
       .SLLI .x14 .x14 0x0b#6, .ADDI .x14 .x14 (BitVec.ofNat 12 mtLo)])
    (hfLdQ : ∀ st, st.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + preSteps + 20)) →
      fetch (submission.image .opening) st = some (.base (.LD .x20 .x3 (BitVec.ofNat 12 offSavedQ))))
    (hslSetN : HasSlice (submission.image .opening) (baseIdx + preSteps + 21)
      [.ANDI .x20 .x20 (BitVec.ofNat 12 (bfCodeLen (j + 1) - 1)),
       .ADDI .x20 .x20 (BitVec.ofNat 12 (bfCodeLen (j + 1))),
       .ADDI .x28 .x0 (BitVec.ofNat 12 (cosetTreeDepth j))])
    (hslSib : HasSlice (submission.image .opening) (baseIdx + preSteps + 24) emitSibLoopInstrs)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hsQ : s.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q)
    (hcj : ∀ i (hi : i < bfCodeLen j), readDigest s (bfCodeAddr j + 32 * i) = (cj ⟨i, hi⟩).bits)
    (hmtj : ∀ u, 1 ≤ u → u < bfCodeLen j →
      readDigest s (bfMtAddr j + 32 * u) = cosetNode compress j (by omega) cj u) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + preSteps + 39)) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 32 * (1 + cosetTreeDepth j)) ∧
      readDigest s' pPtr = gfToDigest (cj ⟨cIdx, hcIdx⟩) ∧
      ((List.range (cosetTreeDepth j)).map fun k => readDigest s' (pPtr + 32 + 32 * k)) =
        cosetSiblings compress j (by omega) cj (q % bfCodeLen (j + 1)) ∧
      (∀ r : Reg, Om1QueriesPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < pPtr ∨ pPtr + 32 * (1 + cosetTreeDepth j) ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) (preSteps + 24 + 15 * cosetTreeDepth j) s false =
        pure ⟨.unfinished, s', preSteps + 24 + 15 * cosetTreeDepth j, 0⟩ := by
  have hpLt64 : pPtr + 32 * (1 + cosetTreeDepth j) < 2 ^ 64 := Nat.lt_of_le_of_lt hpHi mem_bytes_lt64
  obtain ⟨hcA, hcHi, hmA, hmHi, hpowEq, hcl2, hcl16, hclPos, hdLo, hdHi, handMod, hpowD⟩ :=
    level123_bounds j hj1 hj3 q hq
  rcases hpre with ⟨s1, h1_pc, h1_x6, h1_reg, h1_mem, h1_ex⟩
  rcases step_li5 .x7 (by decide) (baseIdx + preSteps) codeHi codeLo hcodeHi hcodeLo s1 hslLiC h1_pc with
    ⟨s2, h2_pc, h2_x7, h2_reg, h2_mem, h2_ex⟩
  have h3 := execute_step_base (submission.image .opening) s2 false (.ADD .x22 .x7 .x6) (hfAdd s2 h2_pc) rfl rfl
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = execInstrBr s2 (.ADD .x22 .x7 .x6) := ⟨_, rfl⟩; rw [← hs3] at h3
  have h3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + preSteps + 6)) := by
    rw [hs3]; simp only [execInstrBr, setPC_pc', h2_pc, pc_add_four]
  have h3_mem : s3.mem = s.mem := by rw [hs3]; simp only [execInstrBr, setPC_mem', setReg_mem', h2_mem, h1_mem]
  have h3_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x22 → s3.getReg r = s.getReg r := fun r h6 h7 h22 => by
    rw [hs3]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h22, h2_reg r h7, h1_reg r h6]
  have h3_x22 : s3.getReg .x22 = BitVec.ofNat 64 (bfCodeAddr j + 32 * cIdx) := by
    rw [hs3]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
      h2_x7, h2_reg .x6 (by decide), h1_x6, add_ofNat_eq, hcodeAddr]
  have hcjLe : bfCodeAddr j + 32 * cIdx + 0 + 32 ≤ scratchState := by
    have : 32 * cIdx + 32 ≤ 32 * bfCodeLen j := by omega
    exact Nat.le_trans (by omega) hcHi
  rcases execute_emitDigest_post (submission.image .opening) (baseIdx + preSteps + 6) .x22 0
    (bfCodeAddr j + 32 * cIdx) pPtr s3 hslCp
    (hfInc _ (by simp only [setPC_pc'])) h3_pc h3_x22
    (by rw [h3_reg .x25 (by decide) (by decide) (by decide), hx25]) (by decide) (by omega) (by omega)
    (by omega) hpA (Nat.le_trans hcjLe scratch_le_mem)
    (Nat.le_trans (by omega) hpHi)
    (Or.inl (le_pPtr_of_le_scratch hcjLe hpLo)) with
    ⟨s4, h4_pc, h4_x25, h4_coset, h4_reg, h4_mem, h4_ex⟩
  rcases step_li5 .x14 (by decide) (baseIdx + preSteps + 15) mtHi mtLo hmtHi hmtLo s4 hslLiM h4_pc with
    ⟨s5, h5_pc, h5_x14, h5_reg, h5_mem, h5_ex⟩
  have h5_x3 : s5.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h5_reg .x3 (by decide), h4_reg .x3 (by decide) (by decide), h3_reg .x3 (by decide) (by decide) (by decide), hx3]
  rcases step_ld_x3 (idx := baseIdx + preSteps + 20) (off := offSavedQ) (rd := .x20) (by decide)
    (by decide) (by decide) s5 h5_pc h5_x3 (hfLdQ s5 h5_pc) with
    ⟨s6, h6_pc, h6_x20_raw, h6_reg, h6_mem, h6_ex⟩
  have hm3s_all : ∀ w, s3.getMem w = s.getMem w := fun _ => by simp only [MachineState.getMem, h3_mem]
  have h6_x20_q : s6.getReg .x20 = BitVec.ofNat 64 q := by
    rw [h6_x20_raw]; simp only [MachineState.getMem, h5_mem]
    have htn : (BitVec.ofNat 64 (scratchState + offSavedQ)).toNat < pPtr := by
      rw [ofNat_toNat_lt savedQ_lt_64]; exact Nat.lt_of_lt_of_le savedQ_lt_base hpLo
    change s4.getMem _ = _
    rw [h4_mem _ (Or.inl htn), hm3s_all, hsQ]
  let setN : List Instr :=
    [.ANDI .x20 .x20 (BitVec.ofNat 12 (bfCodeLen (j + 1) - 1)),
     .ADDI .x20 .x20 (BitVec.ofNat 12 (bfCodeLen (j + 1))),
     .ADDI .x28 .x0 (BitVec.ofNat 12 (cosetTreeDepth j))]
  have h7 := execute_linear_block (submission.image .opening) (baseIdx + preSteps + 21) setN s6 false
    hslSetN h6_pc
    (by intro ins h; simp only [setN, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [setN, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = setN.foldl execInstrBr s6 := ⟨_, rfl⟩
  rw [show setN.length = 3 from rfl, ← hs7] at h7
  have h7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + preSteps + 24)) := by
    simp only [hs7, setN, List.foldl, execInstrBr, setPC_pc', h6_pc, pc_add_four]
  have h7_mem : s7.mem = s4.mem := by simp only [hs7, setN, List.foldl, execInstrBr, setPC_mem', setReg_mem', h6_mem, h5_mem]
  have h7_reg : ∀ r, r ≠ .x20 → r ≠ .x28 → s7.getReg r = s6.getReg r := fun r h20 h28 => by
    simp only [hs7, setN, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h20, h28, not_false_eq_true]
  have h7_x20 : s7.getReg .x20 = BitVec.ofNat 64 nodeInit := by
    simp only [hs7, setN, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, h6_x20_q]
    rw [bv_andi_mask q (bfCodeLen (j + 1) - 1) hq (by omega), handMod,
        signExtend12_ofNat_lt (bfCodeLen (j + 1)) (by omega), add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have h7_x28 : s7.getReg .x28 = BitVec.ofNat 64 (cosetTreeDepth j) := by
    simp only [hs7, setN, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0',
      ne_eq, reduceCtorEq, not_false_eq_true, signExtend12_ofNat_lt (cosetTreeDepth j) (by omega), BitVec.zero_add]
  have hnodeLt : nodeInit < 2 ^ (6 - j) := by
    have hqmod : q % bfCodeLen (j + 1) < bfCodeLen (j + 1) := Nat.mod_lt q (by omega)
    omega
  have hmtHiPow : bfMtAddr j + 32 * 2 ^ (6 - j) ≤ scratchState := by rw [← hpowEq]; exact hmHi
  rcases execute_emitSibLoop (baseIdx + preSteps + 24) (bfMtAddr j) (6 - j) (by omega) hmA
    (by omega) (by omega) hmtHiPow hslSib (cosetTreeDepth j) (by omega) (by omega)
    nodeInit (pPtr + 32) hnodeLt (by omega) (Nat.le_trans hpLo (Nat.le_add_right pPtr 32))
    (Nat.le_trans (by omega) hpHi) s7 h7_pc
    (by rw [h7_reg .x14 (by decide) (by decide), h6_reg .x14 (by decide), h5_x14, hmtAddr])
    h7_x20 (by rw [h7_reg .x25 (by decide) (by decide), h6_reg .x25 (by decide), h5_reg .x25 (by decide), h4_x25])
    h7_x28 with ⟨s8, h8_pc, h8_x25, h8_sib, h8_reg, h8_mem, h8_ex⟩
  refine ⟨s8, h8_pc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h8_x25]; congr 1; omega
  · rw [readDigest_congr s8 s4 _ (fun k hk => by
      rw [h8_mem _ (Or.inl (by rw [ofNat_toNat_lt (by omega)]; omega))]
      simp only [MachineState.getMem, h7_mem]),
      h4_coset, Nat.add_zero, readDigest_congr s3 s _ (fun _ _ => by simp only [MachineState.getMem, h3_mem]),
      hcj cIdx hcIdx]
    rfl
  · unfold cosetSiblings
    apply List.ext_getElem (by simp)
    intro lvl hlvl _
    simp only [List.getElem_map, List.getElem_range]
    have hll : lvl < cosetTreeDepth j := by simpa using hlvl
    have h1lt : 1 < 2 ^ (6 - j) := by
      have : 2 ^ 1 ≤ 2 ^ (6 - j) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hxor_lt : (nodeInit / 2 ^ lvl) ^^^ 1 < 2 ^ (6 - j) :=
      Nat.xor_lt_two_pow (n := 6 - j) (by have := Nat.div_le_self nodeInit (2 ^ lvl); omega) h1lt
    have hm74_all : ∀ w, s7.getMem w = s4.getMem w := fun _ => by simp only [MachineState.getMem, h7_mem]
    rw [h8_sib lvl hll,
        readDigest_congr s7 s _ (fun k hk => by
          have hltS : bfMtAddr j + 32 * ((nodeInit / 2 ^ lvl) ^^^ 1) + 8 * k < scratchState := by omega
          rw [hm74_all, h4_mem _ (Or.inl (by rw [ofNat_toNat_lt (Nat.lt_trans hltS scratch_lt_64)]; exact lt_pPtr_of_lt_scratch hltS hpLo)), hm3s_all])]
    have hxor_pos : 1 ≤ (nodeInit / 2 ^ lvl) ^^^ 1 :=
      xor1_pos_of_ge2 (by
        have hpow_le : 2 ^ lvl ≤ 2 ^ (cosetTreeDepth j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega))
    rw [hmtj _ hxor_pos (by rw [hpowEq]; exact hxor_lt), hnodeInit]
  · intro r ⟨_, h6, h7, _, _, _, _, h14, h20, h22, h25, h28⟩
    rw [h8_reg r h6 h20 h22 h25 h28, h7_reg r h20 h28, h6_reg r h20, h5_reg r h14,
        h4_reg r h6 h25, h3_reg r h6 h7 h22]
  · intro w hw
    rw [h8_mem w (by rcases hw with h | h; left; omega; right; omega),
        show s7.getMem w = s4.getMem w by simp only [MachineState.getMem, h7_mem],
        h4_mem w (by rcases hw with h | h; left; omega; right; omega)]
    simp only [MachineState.getMem, h3_mem]
  · rw [show preSteps + 24 + 15 * cosetTreeDepth j =
        preSteps + (5 + (1 + (9 + (5 + (1 + (3 + 15 * cosetTreeDepth j)))))) by omega,
        execute_compose_pure h1_ex, execute_compose_pure h2_ex, execute_compose_pure h3,
        execute_compose_pure h4_ex, execute_compose_pure h5_ex, execute_compose_pure h6_ex,
        execute_compose_pure h7, h8_ex]
    simp only [pure_bind, Execution.charge, instructionCycles]

/-- Level 1 (`idx 679 → 721`, 87 steps): emits `coset1, sib1[0..3]` (160 B). -/
theorem exec_level1 (compress : Compression) (c1 : Fin 32 → GF256)
    (q pPtr : Nat) (hq : q < 32)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 0x480 ≤ pPtr) (hpHi : pPtr + 160 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 679))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hsQ : s.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q)
    (hc1 : ∀ i (hi : i < 32), readDigest s (bfCodeAddr 1 + 32 * i) = (c1 ⟨i, hi⟩).bits)
    (hmt1 : ∀ u, 1 ≤ u → u < 32 → readDigest s (bfMtAddr 1 + 32 * u) = cosetNode compress 1 (by omega) c1 u) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 721) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 160) ∧
      readDigest s' pPtr = gfToDigest (c1 ⟨if 16 ≤ q then q % 16 else q % 16 + 16, by split_ifs <;> omega⟩) ∧
      ((List.range 4).map fun k => readDigest s' (pPtr + 32 + 32 * k)) =
        cosetSiblings compress 1 (by omega) c1 (q % 16) ∧
      (∀ r : Reg, Om1QueriesPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < pPtr ∨ pPtr + 160 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 87 s false = pure ⟨.unfinished, s', 87, 0⟩ := by
  have hcIdx : (if 16 ≤ q then q % 16 else q % 16 + 16) < bfCodeLen 1 := by
    simp only [bfCodeLen]; split_ifs <;> omega
  have hpre : ∃ s1,
      s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (679 + 3)) ∧
      s1.getReg .x6 = BitVec.ofNat 64 (32 * (if 16 ≤ q then q % 16 else q % 16 + 16)) ∧
      (∀ r : Reg, r ≠ .x6 → s1.getReg r = s.getReg r) ∧
      s1.mem = s.mem ∧
      execute (submission.image .opening) 3 s false = pure ⟨.unfinished, s1, 3, 0⟩ := by
    rcases step_ld_x3 (idx := 679) (off := offSavedQ) (rd := .x6) (by decide) (by decide) (by decide) s hpc hx3
      (fetch_of_chunk hasSlice_chunkSeeds 24 _ s (by decide) (by decide) hpc) with
      ⟨sa, ha_pc, ha_x6, ha_reg, ha_mem, ha_ex⟩
    let blk : List Instr := [.XORI .x6 .x6 0x010#12, .SLLI .x6 .x6 0x05#6]
    have hb := execute_linear_block (submission.image .opening) 680 blk sa false
      (slice_of_chunk hasSlice_chunkSeeds 25 (by decide) (by decide)) ha_pc
      (by intro ins h; simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl)
      (by intro k hk; simp only [blk, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
    obtain ⟨sb, hsb⟩ : ∃ sb, sb = blk.foldl execInstrBr sa := ⟨_, rfl⟩
    rw [show blk.length = 2 from rfl, ← hsb] at hb
    refine ⟨sb, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hsb, blk, List.foldl, execInstrBr, setPC_pc', ha_pc, pc_add_four]
    · simp only [hsb, blk, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        ne_eq, reduceCtorEq, not_false_eq_true, ha_x6, hsQ]
      rw [show (0x010#12 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv_xori_small q 16 hq (by decide),
          xor16_eq_coset1 q hq, show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl,
          bv_shl_nat _ 5 (by split_ifs <;> omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · intro r hr; simp only [hsb, blk, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr, ha_reg r hr]
    · simp only [hsb, blk, List.foldl, execInstrBr, setPC_mem', setReg_mem', ha_mem]
    · rw [show (3 : Nat) = 1 + 2 from rfl, execute_compose_pure ha_ex, hb]; simp only [pure_bind, Execution.charge]
  simpa only [cosetTreeDepth, bfCodeLen, Nat.reduceSub, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul] using
    exec_level_123 compress 1 (by omega) (by omega) c1 q pPtr hq 679 3 0 3 0x400
      (if 16 ≤ q then q % 16 else q % 16 + 16) (16 + q % 16) (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hcIdx (by simp only [bfCodeLen]; omega) hpA hpLo (by simp only [cosetTreeDepth]; omega) 3 (by omega) s hpre
      (slice_of_chunk hasSlice_chunkSeeds 27 (by decide) (by decide))
      (fun st h => fetch_of_chunk hasSlice_chunkSeeds 32 _ st (by decide) (by decide) h)
      (slice_of_chunk hasSlice_chunkSeeds 33 (by decide) (by decide))
      (fun st h => fetch_of_chunk hasSlice_chunkSeeds 41 _ st (by decide) (by decide) h)
      (slice_of_chunk hasSlice_chunkSeeds 42 (by decide) (by decide))
      (fun st h => fetch_of_chunk hasSlice_chunkSeeds 47 _ st (by decide) (by decide) h)
      (slice_of_chunk hasSlice_chunkSeeds 48 (by decide) (by decide))
      (slice_of_chunk hasSlice_chunkSeeds 51 (by decide) (by decide))
      hx3 hx25 hsQ hc1 hmt1

/-- Level 2 (`idx 721 → 764`, 73 steps): emits `coset2, sib2[0..2]` (128 B). -/
theorem exec_level2 (compress : Compression) (c2 : Fin 16 → GF256)
    (q pPtr : Nat) (hq : q < 32)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 0x480 ≤ pPtr) (hpHi : pPtr + 128 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 721))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hsQ : s.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q)
    (hc2 : ∀ i (hi : i < 16), readDigest s (bfCodeAddr 2 + 32 * i) = (c2 ⟨i, hi⟩).bits)
    (hmt2 : ∀ u, 1 ≤ u → u < 16 → readDigest s (bfMtAddr 2 + 32 * u) = cosetNode compress 2 (by omega) c2 u) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 764) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 128) ∧
      readDigest s' pPtr = gfToDigest (c2 ⟨if 8 ≤ q % 16 then q % 8 else q % 8 + 8, by split_ifs <;> omega⟩) ∧
      ((List.range 3).map fun k => readDigest s' (pPtr + 32 + 32 * k)) =
        cosetSiblings compress 2 (by omega) c2 (q % 8) ∧
      (∀ r : Reg, Om1QueriesPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < pPtr ∨ pPtr + 128 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 73 s false = pure ⟨.unfinished, s', 73, 0⟩ := by
  have hcIdx : (if 8 ≤ q % 16 then q % 8 else q % 8 + 8) < bfCodeLen 2 := by
    simp only [bfCodeLen]; split_ifs <;> omega
  have hpre : ∃ s1,
      s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (721 + 4)) ∧
      s1.getReg .x6 = BitVec.ofNat 64 (32 * (if 8 ≤ q % 16 then q % 8 else q % 8 + 8)) ∧
      (∀ r : Reg, r ≠ .x6 → s1.getReg r = s.getReg r) ∧
      s1.mem = s.mem ∧
      execute (submission.image .opening) 4 s false = pure ⟨.unfinished, s1, 4, 0⟩ := by
    rcases step_ld_x3 (idx := 721) (off := offSavedQ) (rd := .x6) (by decide) (by decide) (by decide) s hpc hx3
      (fetch_of_chunk hasSlice_chunkSeeds 66 _ s (by decide) (by decide) hpc) with
      ⟨sa, ha_pc, ha_x6, ha_reg, ha_mem, ha_ex⟩
    let blk : List Instr := [.ANDI .x6 .x6 0x00f#12, .XORI .x6 .x6 0x008#12, .SLLI .x6 .x6 0x05#6]
    have hb := execute_linear_block (submission.image .opening) 722 blk sa false
      (slice_of_chunk hasSlice_chunkSeeds 67 (by decide) (by decide)) ha_pc
      (by intro ins h; simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [blk, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
    obtain ⟨sb, hsb⟩ : ∃ sb, sb = blk.foldl execInstrBr sa := ⟨_, rfl⟩
    rw [show blk.length = 3 from rfl, ← hsb] at hb
    refine ⟨sb, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hsb, blk, List.foldl, execInstrBr, setPC_pc', ha_pc, pc_add_four]
    · simp only [hsb, blk, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        ne_eq, reduceCtorEq, not_false_eq_true, ha_x6, hsQ]
      have h15lt : (q &&& 15) < 32 := by have := Nat.and_le_left (n := q) (m := 15); omega
      rw [show (0x00f#12 : BitVec 12) = BitVec.ofNat 12 15 from rfl, bv_andi_mask q 15 hq (by decide),
          show (0x008#12 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv_xori_small (q &&& 15) 8 h15lt (by decide),
          and15_xor8_eq_coset2 q hq, show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl,
          bv_shl_nat _ 5 (by split_ifs <;> omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · intro r hr; simp only [hsb, blk, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr, ha_reg r hr]
    · simp only [hsb, blk, List.foldl, execInstrBr, setPC_mem', setReg_mem', ha_mem]
    · rw [show (4 : Nat) = 1 + 3 from rfl, execute_compose_pure ha_ex, hb]; simp only [pure_bind, Execution.charge]
  have hslSib2 : HasSlice (submission.image .opening) 749 emitSibLoopInstrs := by
    have ha := slice_of_chunk hasSlice_chunkSeeds 94 (sub := emitSibLoopInstrs.take 6) (by decide) (by decide)
    have hb := slice_of_chunk hasSlice_chunkQueries 0 (sub := emitSibLoopInstrs.drop 6) (by decide) (by decide)
    have h := hasSlice_append ha hb
    rw [List.take_append_drop] at h
    exact h
  simpa only [cosetTreeDepth, bfCodeLen, Nat.reduceSub, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul] using
    exec_level_123 compress 2 (by omega) (by omega) c2 q pPtr hq 721 4 0 4 0x200
      (if 8 ≤ q % 16 then q % 8 else q % 8 + 8) (8 + q % 8) (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hcIdx (by simp only [bfCodeLen]; omega) hpA hpLo (by simp only [cosetTreeDepth]; omega) 4 (by omega) s hpre
      (slice_of_chunk hasSlice_chunkSeeds 70 (by decide) (by decide))
      (fun st h => fetch_of_chunk hasSlice_chunkSeeds 75 _ st (by decide) (by decide) h)
      (slice_of_chunk hasSlice_chunkSeeds 76 (by decide) (by decide))
      (fun st h => fetch_of_chunk hasSlice_chunkSeeds 84 _ st (by decide) (by decide) h)
      (slice_of_chunk hasSlice_chunkSeeds 85 (by decide) (by decide))
      (fun st h => fetch_of_chunk hasSlice_chunkSeeds 90 _ st (by decide) (by decide) h)
      (slice_of_chunk hasSlice_chunkSeeds 91 (by decide) (by decide))
      hslSib2 hx3 hx25 hsQ hc2 hmt2

/-- Level 3 (`idx 764 → 807`, 58 steps): emits `coset3, sib3[0..1]` (96 B). -/
theorem exec_level3 (compress : Compression) (c3 : Fin 8 → GF256)
    (q pPtr : Nat) (hq : q < 32)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 0x480 ≤ pPtr) (hpHi : pPtr + 96 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 764))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hsQ : s.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 q)
    (hc3 : ∀ i (hi : i < 8), readDigest s (bfCodeAddr 3 + 32 * i) = (c3 ⟨i, hi⟩).bits)
    (hmt3 : ∀ u, 1 ≤ u → u < 8 → readDigest s (bfMtAddr 3 + 32 * u) = cosetNode compress 3 (by omega) c3 u) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 807) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 96) ∧
      readDigest s' pPtr = gfToDigest (c3 ⟨if 4 ≤ q % 8 then q % 4 else q % 4 + 4, by split_ifs <;> omega⟩) ∧
      ((List.range 2).map fun k => readDigest s' (pPtr + 32 + 32 * k)) =
        cosetSiblings compress 3 (by omega) c3 (q % 4) ∧
      (∀ r : Reg, Om1QueriesPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < pPtr ∨ pPtr + 96 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) 58 s false = pure ⟨.unfinished, s', 58, 0⟩ := by
  have hcIdx : (if 4 ≤ q % 8 then q % 4 else q % 4 + 4) < bfCodeLen 3 := by
    simp only [bfCodeLen]; split_ifs <;> omega
  have hpre : ∃ s1,
      s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (764 + 4)) ∧
      s1.getReg .x6 = BitVec.ofNat 64 (32 * (if 4 ≤ q % 8 then q % 4 else q % 4 + 4)) ∧
      (∀ r : Reg, r ≠ .x6 → s1.getReg r = s.getReg r) ∧
      s1.mem = s.mem ∧
      execute (submission.image .opening) 4 s false = pure ⟨.unfinished, s1, 4, 0⟩ := by
    rcases step_ld_x3 (idx := 764) (off := offSavedQ) (rd := .x6) (by decide) (by decide) (by decide) s hpc hx3
      (fetch_of_chunk hasSlice_chunkQueries 9 _ s (by decide) (by decide) hpc) with
      ⟨sa, ha_pc, ha_x6, ha_reg, ha_mem, ha_ex⟩
    let blk : List Instr := [.ANDI .x6 .x6 0x007#12, .XORI .x6 .x6 0x004#12, .SLLI .x6 .x6 0x05#6]
    have hb := execute_linear_block (submission.image .opening) 765 blk sa false
      (slice_of_chunk hasSlice_chunkQueries 10 (by decide) (by decide)) ha_pc
      (by intro ins h; simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [blk, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
    obtain ⟨sb, hsb⟩ : ∃ sb, sb = blk.foldl execInstrBr sa := ⟨_, rfl⟩
    rw [show blk.length = 3 from rfl, ← hsb] at hb
    refine ⟨sb, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hsb, blk, List.foldl, execInstrBr, setPC_pc', ha_pc, pc_add_four]
    · simp only [hsb, blk, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        ne_eq, reduceCtorEq, not_false_eq_true, ha_x6, hsQ]
      have h7lt : (q &&& 7) < 32 := by have := Nat.and_le_left (n := q) (m := 7); omega
      rw [show (0x007#12 : BitVec 12) = BitVec.ofNat 12 7 from rfl, bv_andi_mask q 7 hq (by decide),
          show (0x004#12 : BitVec 12) = BitVec.ofNat 12 4 from rfl, bv_xori_small (q &&& 7) 4 h7lt (by decide),
          and7_xor4_eq_coset3 q hq, show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl,
          bv_shl_nat _ 5 (by split_ifs <;> omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · intro r hr; simp only [hsb, blk, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr, ha_reg r hr]
    · simp only [hsb, blk, List.foldl, execInstrBr, setPC_mem', setReg_mem', ha_mem]
    · rw [show (4 : Nat) = 1 + 3 from rfl, execute_compose_pure ha_ex, hb]; simp only [pure_bind, Execution.charge]
  simpa only [cosetTreeDepth, bfCodeLen, Nat.reduceSub, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul] using
    exec_level_123 compress 3 (by omega) (by omega) c3 q pPtr hq 764 4 0x400 4 0x500
      (if 4 ≤ q % 8 then q % 4 else q % 4 + 4) (4 + q % 4) (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hcIdx (by simp only [bfCodeLen]; omega) hpA hpLo (by simp only [cosetTreeDepth]; omega) 4 (by omega) s hpre
      (slice_of_chunk hasSlice_chunkQueries 13 (by decide) (by decide))
      (fun st h => fetch_of_chunk hasSlice_chunkQueries 18 _ st (by decide) (by decide) h)
      (slice_of_chunk hasSlice_chunkQueries 19 (by decide) (by decide))
      (fun st h => fetch_of_chunk hasSlice_chunkQueries 27 _ st (by decide) (by decide) h)
      (slice_of_chunk hasSlice_chunkQueries 28 (by decide) (by decide))
      (fun st h => fetch_of_chunk hasSlice_chunkQueries 33 _ st (by decide) (by decide) h)
      (slice_of_chunk hasSlice_chunkQueries 34 (by decide) (by decide))
      (slice_of_chunk hasSlice_chunkQueries 37 (by decide) (by decide))
      hx3 hx25 hsQ hc3 hmt3

end CommitGolfCandidate.OpeningQueryLevels
