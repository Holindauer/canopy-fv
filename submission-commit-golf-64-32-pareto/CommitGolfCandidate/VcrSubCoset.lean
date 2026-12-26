import CommitGolfCandidate.VcrSubBasic
import CommitGolfCandidate.CanopyVCRSpec

/-! # Canopy VCR Shared Subroutine: `cosetTreeSub`

Exact RV64IM refinement of `cosetTreeSub` (`vcrLibBasic[44..86]`, 43 instructions),
which builds the coset-pair Merkle tree `MT_j` (`m ∈ {4, 8, 16, 32}`, `2 * m - 1`
compression oracle calls) from `2 * m` codeword digests at `codePtr` into a 1-indexed
binary Merkle heap at `heapPtr`:
- Leaves (`x = 0 .. m - 1`): `heap[m + x] := compress(code[x + m] ++ code[x])`
- Internal nodes (`u = m - 1` down to `1`): `heap[u] := compress(heap[2*u + 1] ++ heap[2*u])`

Zero `sorry`, zero `native_decide`. -/

namespace CommitGolfCandidate.VcrSubCoset

open CommitGolf CommitGolf.Riscv OracleComp OracleSpec RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.CanopyVCRSpec

/-! ## Step Counts, Cycle Counts, and Pure Oracle Spec -/

/-- Exact RV64IM instruction step count of `cosetTreeSub` for `m ≥ 2` coset pairs. -/
def cosetTreeStepCount (m : Nat) : Nat := 39 * m - 6

/-- Exact RV64IM cycle count of `cosetTreeSub` for `m ≥ 2` coset pairs. -/
def cosetTreeCycleCount (m : Nat) : Nat :=
  (37 * m - 5) + (2 * m - 1) * COMPRESSION_CYCLES

/-- Exact oracle call count of `cosetTreeSub` (`m` leaves + `m - 1` internal nodes). -/
def cosetTreeCallCount (m : Nat) : Nat := 2 * m - 1

/-- Pure `OracleComp World` specification of the leaf loop (`x = start .. start + count - 1`). -/
def cosetLeafOracle (code : Nat → Digest) (m : Nat) :
    Nat → Nat → (Nat → Digest) → OracleComp World (Nat → Digest)
  | _, 0, heap => pure heap
  | start, count + 1, heap => do
      let d ← World.query (.inr (.inl (code (start + m) ++ code start)))
      let heap' := fun idx => if idx = m + start then d else heap idx
      cosetLeafOracle code m (start + 1) count heap'

/-- Pure `OracleComp World` specification of the internal-node loop (`u = top` down to `1`). -/
def cosetIntOracle : Nat → (Nat → Digest) → OracleComp World (Nat → Digest)
  | 0, heap => pure heap
  | u + 1, heap => do
      let d ← World.query (.inr (.inl (heap (2 * (u + 1) + 1) ++ heap (2 * (u + 1)))))
      let heap' := fun idx => if idx = u + 1 then d else heap idx
      cosetIntOracle u heap'

/-- Full pure `OracleComp World` specification of `cosetTreeSub`. -/
def cosetTreeOracle (code : Nat → Digest) (m : Nat) : OracleComp World (Nat → Digest) := do
  let hLeaf ← cosetLeafOracle code m 0 m (fun _ => 0)
  cosetIntOracle (m - 1) hLeaf

private theorem cosetLeafOracle_zero (code : Nat → Digest) (m start : Nat) (heap0 : Nat → Digest) :
    cosetLeafOracle code m start 0 heap0 = pure heap0 := rfl

private theorem cosetLeafOracle_succ (code : Nat → Digest) (m start c : Nat) (heap0 : Nat → Digest) :
    cosetLeafOracle code m start (c + 1) heap0 =
      (do let d ← World.query (.inr (.inl (code (start + m) ++ code start)))
          cosetLeafOracle code m (start + 1) c (fun idx => if idx = m + start then d else heap0 idx)) := rfl

private theorem cosetIntOracle_zero (heap0 : Nat → Digest) :
    cosetIntOracle 0 heap0 = pure heap0 := rfl

private theorem cosetIntOracle_succ (u : Nat) (heap0 : Nat → Digest) :
    cosetIntOracle (u + 1) heap0 =
      (do let d ← World.query (.inr (.inl (heap0 (2 * (u + 1) + 1) ++ heap0 (2 * (u + 1)))))
          cosetIntOracle u (fun idx => if idx = u + 1 then d else heap0 idx)) := rfl

private theorem cosetLeafOracle_preserves (code : Nat → Digest) (m : Nat) :
    ∀ (count start : Nat) (heap0 heap : Nat → Digest),
      heap ∈ support (cosetLeafOracle code m start count heap0) →
      ∀ idx, idx < m + start ∨ m + start + count ≤ idx → heap idx = heap0 idx
  | 0, _, heap0, heap, hmem, idx, _ => by
      simp [cosetLeafOracle] at hmem; rw [hmem]
  | count + 1, start, heap0, heap, hmem, idx, hidx => by
      simp only [cosetLeafOracle, mem_support_bind_iff] at hmem
      rcases hmem with ⟨d, _, hrest⟩
      have h1 := cosetLeafOracle_preserves code m count (start + 1)
        (fun i => if i = m + start then d else heap0 i) heap hrest idx (by omega)
      rw [h1]
      have hne : idx ≠ m + start := by omega
      simp [hne]

private theorem cosetIntOracle_preserves :
    ∀ (top : Nat) (heap0 heap : Nat → Digest),
      heap ∈ support (cosetIntOracle top heap0) →
      ∀ idx, top < idx → heap idx = heap0 idx
  | 0, heap0, heap, hmem, idx, _ => by
      simp [cosetIntOracle] at hmem; rw [hmem]
  | u + 1, heap0, heap, hmem, idx, hidx => by
      simp only [cosetIntOracle, mem_support_bind_iff] at hmem
      rcases hmem with ⟨d, _, hrest⟩
      have h1 := cosetIntOracle_preserves u (fun i => if i = u + 1 then d else heap0 i) heap hrest idx (by omega)
      rw [h1]
      have hne : idx ≠ u + 1 := by omega
      simp [hne]

/-- Postcondition of `cosetTreeSub`: PC at `retIdx`, `heap[1..2*m-1]` written to `heapPtr`,
non-clobbered registers preserved, memory outside `scratchCompress[0..63]` and
`heapPtr[32..64*m-1]` preserved. -/
structure CosetTreePost (init : MachineState) (heapPtr m retIdx : Nat)
    (heap : Nat → Digest) (fin : MachineState) : Prop where
  pc : fin.pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx)
  heapMem : ∀ u, 1 ≤ u → u < 2 * m → readDigest fin (heapPtr + 32 * u) = heap u
  regs : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
    r ≠ .x13 → r ≠ .x20 → r ≠ .x22 → r ≠ .x23 → r ≠ .x29 → fin.getReg r = init.getReg r
  mem : ∀ w : Word,
    (∀ j < 8, w ≠ BitVec.ofNat 64 (scratchCompress + 8 * j)) →
    (∀ u, 1 ≤ u → u < 2 * m → ∀ j < 4, w ≠ BitVec.ofNat 64 (heapPtr + 32 * u + 8 * j)) →
    fin.getMem w = init.getMem w

/-! ## Decoded Instruction Slices Inside `vcrLibBasic` (`44..86`) -/

private def cosetPrologueInstrs : List Instr :=
  [.ADDI .x20 .x0 0#12, .SLLI .x29 .x16 5#6]

private def cosetLeafPrepInstrs : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x22 .x14 .x6, .ADD .x23 .x22 .x29]

private def cosetLeafCompPrepInstrs : List Instr :=
  [.ADD .x7 .x16 .x20, .SLLI .x7 .x7 5#6, .ADD .x12 .x15 .x7,
   .ADDI .x5 .x0 0#12, .ADDI .x10 .x21 0#12, .ADDI .x11 .x0 64#12, .ADDI .x13 .x0 0#12]

private def cosetLeafBneInstr : Instr :=
  .BNE .x20 .x16 (BitVec.ofNat 13 (8192 - 112))

private def cosetMidInstr : Instr :=
  .ADDI .x20 .x16 (BitVec.ofNat 12 4095)

private def cosetIntPrepInstrs : List Instr :=
  [.SLLI .x6 .x20 6#6, .ADD .x10 .x15 .x6,
   .SLLI .x7 .x20 5#6, .ADD .x12 .x15 .x7,
   .ADDI .x5 .x0 0#12, .ADDI .x11 .x0 64#12, .ADDI .x13 .x0 0#12]

private def cosetIntBneInstr : Instr :=
  .BNE .x20 .x0 (BitVec.ofNat 13 (8192 - 36))

private def cosetRetInstr : Instr := .JALR .x0 .x1 0#12

private theorem vcrLibBasic_len : vcrLibBasicInstrs.length = 210 := by
  rw [vcrLibBasicInstrs, decodeInstrs_length, vcrLibBasicWords_len]

set_option maxRecDepth 65536 in
private theorem coset_slice_prologue :
    (vcrLibBasicInstrs.drop 44).take 2 = cosetPrologueInstrs := by decide

set_option maxRecDepth 65536 in
private theorem coset_slice_leafPrep :
    (vcrLibBasicInstrs.drop 46).take 3 = cosetLeafPrepInstrs := by decide

set_option maxRecDepth 65536 in
private theorem coset_slice_leafCopy0 :
    (vcrLibBasicInstrs.drop 49).take 8 = copyDigestInstrs .x22 .x21 0 0 := by decide

set_option maxRecDepth 65536 in
private theorem coset_slice_leafCopy1 :
    (vcrLibBasicInstrs.drop 57).take 8 = copyDigestInstrs .x23 .x21 0 32 := by decide

set_option maxRecDepth 65536 in
private theorem coset_slice_leafCompPrep :
    (vcrLibBasicInstrs.drop 65).take 7 = cosetLeafCompPrepInstrs := by decide

set_option maxRecDepth 65536 in
private theorem coset_slice_leafEcall :
    (vcrLibBasicInstrs.drop 72).take 1 = [.ECALL] := by decide

set_option maxRecDepth 65536 in
private theorem coset_slice_leafTail :
    (vcrLibBasicInstrs.drop 73).take 2 = [.ADDI .x20 .x20 1#12, cosetLeafBneInstr] := by decide

set_option maxRecDepth 65536 in
private theorem coset_slice_mid :
    (vcrLibBasicInstrs.drop 75).take 1 = [cosetMidInstr] := by decide

set_option maxRecDepth 65536 in
private theorem coset_slice_intPrep :
    (vcrLibBasicInstrs.drop 76).take 7 = cosetIntPrepInstrs := by decide

set_option maxRecDepth 65536 in
private theorem coset_slice_intEcall :
    (vcrLibBasicInstrs.drop 83).take 1 = [.ECALL] := by decide

set_option maxRecDepth 65536 in
private theorem coset_slice_intTail :
    (vcrLibBasicInstrs.drop 84).take 2 =
      [.ADDI .x20 .x20 (BitVec.ofNat 12 4095), cosetIntBneInstr] := by decide

set_option maxRecDepth 65536 in
private theorem coset_slice_ret :
    (vcrLibBasicInstrs.drop 86).take 1 = [cosetRetInstr] := by decide

private theorem cosetPrologue_lin : ∀ i ∈ cosetPrologueInstrs, IsLinearOneCycle i = true := by
  intro i hi; revert i; decide

private theorem cosetLeafPrep_lin : ∀ i ∈ cosetLeafPrepInstrs, IsLinearOneCycle i = true := by
  intro i hi; revert i; decide

private theorem cosetLeafCompPrep_lin : ∀ i ∈ cosetLeafCompPrepInstrs, IsLinearOneCycle i = true := by
  intro i hi; revert i; decide

private theorem cosetIntPrep_lin : ∀ i ∈ cosetIntPrepInstrs, IsLinearOneCycle i = true := by
  intro i hi; revert i; decide

private theorem se12_neg1 : signExtend12 (BitVec.ofNat 12 4095) = -1#64 := by decide
private theorem se13_neg112 : signExtend13 (BitVec.ofNat 13 (8192 - 112)) = -BitVec.ofNat 64 (4 * 28) := by decide
private theorem se13_neg36 : signExtend13 (BitVec.ofNat 13 (8192 - 36)) = -BitVec.ofNat 64 (4 * 9) := by decide

private theorem bv_ofNat_shl (n k : Nat) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod]

private theorem copyDigestState_getReg (s : MachineState) (srcBase dstBase srcOff dstOff baseIdx : Nat)
    (r : Reg) (hr : r ≠ .x6) :
    (copyDigestState s srcBase dstBase srcOff dstOff baseIdx).getReg r = s.getReg r := by
  simp only [copyDigestState, getReg_setPC', getReg_setReg_ne', setDigestWords_getReg,
    ne_eq, hr, not_false_eq_true]

private theorem oc_bind_assoc {α β γ : Type} (mx : OracleComp World α)
    (f : α → OracleComp World β) (g : β → OracleComp World γ) :
    (mx >>= f) >>= g = mx >>= fun a => f a >>= g := bind_assoc mx f g

private theorem oc_pure_bind {α β : Type} (x : α) (f : α → OracleComp World β) :
    (pure x >>= f) = f x := pure_bind x f

/-! ## Step 1: Leaf Loop (`coset-leaf`, `29` steps & `1` call per leaf) -/

private theorem execute_cosetLeaf_step (image : Image) (libBase codePtr heapPtr m x : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (hmLo : 2 ≤ m) (hmHi : m ≤ 32) (hx : x < m)
    (hcA : codePtr % 8 = 0) (hhA : heapPtr % 8 = 0)
    (hdisj1 : scratchCompress + 64 ≤ codePtr)
    (hdisj2 : codePtr + 64 * m ≤ heapPtr)
    (hhB : heapPtr + 64 * m ≤ MEMORY_BYTES)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 46)))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 codePtr)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 heapPtr)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 m)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 x)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (32 * m)) :
    ∃ stepFin : Digest → MachineState,
      (∀ d : Digest,
        (stepFin d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if x + 1 = m then libBase + 75 else libBase + 46)) ∧
        (stepFin d).getReg .x20 = BitVec.ofNat 64 (x + 1) ∧
        readDigest (stepFin d) (heapPtr + 32 * (m + x)) = d ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
          r ≠ .x13 → r ≠ .x20 → r ≠ .x22 → r ≠ .x23 → (stepFin d).getReg r = s.getReg r) ∧
        (∀ w : Word,
          (∀ j < 8, w ≠ BitVec.ofNat 64 (scratchCompress + 8 * j)) →
          (∀ j < 4, w ≠ BitVec.ofNat 64 (heapPtr + 32 * (m + x) + 8 * j)) →
          (stepFin d).getMem w = s.getMem w)) ∧
      execute image 29 s allowCoins =
        (do
          let d ← World.query (.inr (.inl
            (readDigest s (codePtr + 32 * (x + m)) ++ readDigest s (codePtr + 32 * x))))
          pure ⟨.unfinished, stepFin d, 28 + COMPRESSION_CYCLES, 1⟩) := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hscA : scratchCompress % 8 = 0 := by unfold scratchCompress; decide
  have hscB : scratchCompress + 64 ≤ MEMORY_BYTES := by unfold scratchCompress MEMORY_BYTES; omega
  have hprep_sl : HasSlice image (libBase + 46) cosetLeafPrepInstrs :=
    hasSlice_extract hlib 46 (by rw [vcrLibBasic_len]; decide) coset_slice_leafPrep
  have hcp0_sl : HasSlice image (libBase + 49) (copyDigestInstrs .x22 .x21 0 0) :=
    hasSlice_extract hlib 49 (by rw [vcrLibBasic_len]; decide) coset_slice_leafCopy0
  have hcp1_sl : HasSlice image (libBase + 57) (copyDigestInstrs .x23 .x21 0 32) :=
    hasSlice_extract hlib 57 (by rw [vcrLibBasic_len]; decide) coset_slice_leafCopy1
  have hcprep_sl : HasSlice image (libBase + 65) cosetLeafCompPrepInstrs :=
    hasSlice_extract hlib 65 (by rw [vcrLibBasic_len]; decide) coset_slice_leafCompPrep
  have hecall_sl : HasSlice image (libBase + 72) [.ECALL] :=
    hasSlice_extract hlib 72 (by rw [vcrLibBasic_len]; decide) coset_slice_leafEcall
  have htail_sl : HasSlice image (libBase + 73) [.ADDI .x20 .x20 1#12, cosetLeafBneInstr] :=
    hasSlice_extract hlib 73 (by rw [vcrLibBasic_len]; decide) coset_slice_leafTail
  -- 1. Prep (3 steps)
  have hprep_mem : ∀ k (hk : k < cosetLeafPrepInstrs.length),
      memoryArgumentsValid ((cosetLeafPrepInstrs.take k).foldl execInstrBr s) cosetLeafPrepInstrs[k] = true := by
    intro k hk
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by simp [cosetLeafPrepInstrs] at hk; omega
    rcases hk3 with rfl | rfl | rfl <;> rfl
  have h3 : execute image 3 s allowCoins =
      pure ⟨.unfinished, cosetLeafPrepInstrs.foldl execInstrBr s, 3, 0⟩ :=
    execute_linear_block image (libBase + 46) cosetLeafPrepInstrs s allowCoins hprep_sl hpc
      cosetLeafPrep_lin hprep_mem
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cosetLeafPrepInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [← hs1_def] at h3
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 49)) := by
    simp only [hs1_def, cosetLeafPrepInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_x22 : s1.getReg .x22 = BitVec.ofNat 64 (codePtr + 32 * x) := by
    simp only [hs1_def, cosetLeafPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx14, hx20]
    change BitVec.ofNat 64 codePtr + (BitVec.ofNat 64 x <<< 5) = _
    rw [bv_ofNat_shl, ← BitVec.ofNat_add, show x * 2 ^ 5 = 32 * x by omega]
  have hs1_x23 : s1.getReg .x23 = BitVec.ofNat 64 (codePtr + 32 * (x + m)) := by
    simp only [hs1_def, cosetLeafPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx14, hx20, hx29]
    change BitVec.ofNat 64 codePtr + (BitVec.ofNat 64 x <<< 5) + BitVec.ofNat 64 (32 * m) = _
    rw [bv_ofNat_shl, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show codePtr + x * 2 ^ 5 + 32 * m = codePtr + 32 * (x + m) by omega]
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x22 → r ≠ .x23 → s1.getReg r = s.getReg r := by
    intro r h6 h22 h23
    simp only [hs1_def, cosetLeafPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h6, h22, h23, not_false_eq_true]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, cosetLeafPrepInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  -- 2. Copy code[x] -> scratchCompress[0..31] (8 steps)
  have hcp0 := execute_copyDigest image (libBase + 49) .x22 .x21 0 0
    (codePtr + 32 * x) scratchCompress s1 allowCoins hcp0_sl hs1_pc
    hs1_x22 (by rw [hs1_reg .x21 (by decide) (by decide) (by decide), hx21])
    (by decide) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = copyDigestState s1 (codePtr + 32 * x) scratchCompress 0 0 (libBase + 49) := ⟨_, rfl⟩
  have hcp0' : execute image 8 s1 allowCoins = pure ⟨.unfinished, s2, 8, 0⟩ := by
    rw [hs2_def]; exact hcp0
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 57)) := by
    rw [hs2_def]; simp only [copyDigestState, setPC_pc']
  have hs2_x23 : s2.getReg .x23 = BitVec.ofNat 64 (codePtr + 32 * (x + m)) := by
    rw [hs2_def, copyDigestState_getReg _ _ _ _ _ _ .x23 (by decide), hs1_x23]
  have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs2_def, copyDigestState_getReg _ _ _ _ _ _ .x21 (by decide),
        hs1_reg .x21 (by decide) (by decide) (by decide), hx21]
  -- 3. Copy code[x + m] -> scratchCompress[32..63] (8 steps)
  have hcp1 := execute_copyDigest image (libBase + 57) .x23 .x21 0 32
    (codePtr + 32 * (x + m)) scratchCompress s2 allowCoins hcp1_sl hs2_pc
    hs2_x23 hs2_x21 (by decide) (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = copyDigestState s2 (codePtr + 32 * (x + m)) scratchCompress 0 32 (libBase + 57) := ⟨_, rfl⟩
  have hcp1' : execute image 8 s2 allowCoins = pure ⟨.unfinished, s3, 8, 0⟩ := by
    rw [hs3_def]; exact hcp1
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 65)) := by
    rw [hs3_def]; simp only [copyDigestState, setPC_pc']
  have hs3_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x22 → r ≠ .x23 → s3.getReg r = s.getReg r := fun r h6 h22 h23 => by
    rw [hs3_def, copyDigestState_getReg _ _ _ _ _ _ r h6,
        hs2_def, copyDigestState_getReg _ _ _ _ _ _ r h6, hs1_reg r h6 h22 h23]
  -- 4. Prepare compression ECALL (7 steps)
  have hcprep_mem : ∀ k (hk : k < cosetLeafCompPrepInstrs.length),
      memoryArgumentsValid ((cosetLeafCompPrepInstrs.take k).foldl execInstrBr s3) cosetLeafCompPrepInstrs[k] = true := by
    intro k hk
    have hk7 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
      simp [cosetLeafCompPrepInstrs] at hk; omega
    rcases hk7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have h7 : execute image 7 s3 allowCoins =
      pure ⟨.unfinished, cosetLeafCompPrepInstrs.foldl execInstrBr s3, 7, 0⟩ :=
    execute_linear_block image (libBase + 65) cosetLeafCompPrepInstrs s3 allowCoins hcprep_sl hs3_pc
      cosetLeafCompPrep_lin hcprep_mem
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cosetLeafCompPrepInstrs.foldl execInstrBr s3 := ⟨_, rfl⟩
  rw [← hs4_def] at h7
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 72)) := by
    simp only [hs4_def, cosetLeafCompPrepInstrs, List.foldl, execInstrBr, setPC_pc', hs3_pc, pc_add_four]
  have hs4_x5 : s4.getReg .x5 = 0 := by
    simp only [hs4_def, cosetLeafCompPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]; rfl
  have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 scratchCompress := by
    have h21 : s3.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
      rw [hs3_reg .x21 (by decide) (by decide) (by decide), hx21]
    simp only [hs4_def, cosetLeafCompPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, h21,
      signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hs4_x11 : s4.getReg .x11 = 64 := by
    simp only [hs4_def, cosetLeafCompPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 64 (by omega), BitVec.zero_add]; rfl
  have hs4_x12 : s4.getReg .x12 = BitVec.ofNat 64 (heapPtr + 32 * (m + x)) := by
    have h15 : s3.getReg .x15 = BitVec.ofNat 64 heapPtr := by
      rw [hs3_reg .x15 (by decide) (by decide) (by decide), hx15]
    have h16 : s3.getReg .x16 = BitVec.ofNat 64 m := by
      rw [hs3_reg .x16 (by decide) (by decide) (by decide), hx16]
    have h20 : s3.getReg .x20 = BitVec.ofNat 64 x := by
      rw [hs3_reg .x20 (by decide) (by decide) (by decide), hx20]
    simp only [hs4_def, cosetLeafCompPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, h15, h16, h20]
    change BitVec.ofNat 64 heapPtr + ((BitVec.ofNat 64 m + BitVec.ofNat 64 x) <<< 5) = _
    rw [← BitVec.ofNat_add, bv_ofNat_shl, ← BitVec.ofNat_add, show (m + x) * 2 ^ 5 = 32 * (m + x) by omega]
  have hs4_x13 : s4.getReg .x13 = 0 := by
    simp only [hs4_def, cosetLeafCompPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]; rfl
  have hs4_reg : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      r ≠ .x13 → r ≠ .x22 → r ≠ .x23 → s4.getReg r = s.getReg r := by
    intro r h5 h6 h7 h10 h11 h12 h13 h22 h23
    have h1 : s4.getReg r = s3.getReg r := by
      simp only [hs4_def, cosetLeafCompPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h5, h7, h10, h11, h12, h13, not_false_eq_true]
    rw [h1, hs3_reg r h6 h22 h23]
  have hs4_mem : s4.mem = s3.mem := by
    simp only [hs4_def, cosetLeafCompPrepInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  -- Buffer content at scratchCompress[0..63]
  have hbuf64 : readBuffer s4 scratchCompress 64 =
      readDigest s (codePtr + 32 * (x + m)) ++ readDigest s (codePtr + 32 * x) := by
    rw [readBuffer_64_eq_readDigest s4 scratchCompress hscA]
    have hlo : readDigest s4 scratchCompress = readDigest s (codePtr + 32 * x) := by
      have h1 : readDigest s4 scratchCompress = readDigest s3 scratchCompress :=
        readDigest_congr s4 s3 scratchCompress (fun j _ => by simp only [MachineState.getMem, hs4_mem])
      rw [h1]
      have h2 : readDigest s3 scratchCompress = readDigest s2 scratchCompress := by
        apply readDigest_congr; intro j hj
        rw [hs3_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg']
        exact setDigestWords_getMem_outside s2 (scratchCompress + 32) _ _
          (fun k hk => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega))
      rw [h2]
      have h3 : readDigest s2 scratchCompress = readDigest s1 (codePtr + 32 * x) := by
        have hm : readDigest s2 scratchCompress =
            readDigest (setDigestWords s1 scratchCompress (readDigest s1 (codePtr + 32 * x))) scratchCompress :=
          readDigest_congr _ _ scratchCompress (fun j _ => by
            rw [hs2_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero])
        rw [hm]
        exact readDigest_setDigestWords_eq s1 scratchCompress _ (by omega)
      rw [h3]
      exact readDigest_congr s1 s _ (fun j _ => by simp only [MachineState.getMem, hs1_mem])
    have hhi : readDigest s4 (scratchCompress + 32) = readDigest s (codePtr + 32 * (x + m)) := by
      have h1 : readDigest s4 (scratchCompress + 32) = readDigest s3 (scratchCompress + 32) :=
        readDigest_congr s4 s3 _ (fun j _ => by simp only [MachineState.getMem, hs4_mem])
      rw [h1]
      have h2 : readDigest s3 (scratchCompress + 32) = readDigest s2 (codePtr + 32 * (x + m)) := by
        have hm : readDigest s3 (scratchCompress + 32) =
            readDigest (setDigestWords s2 (scratchCompress + 32) (readDigest s2 (codePtr + 32 * (x + m)))) (scratchCompress + 32) :=
          readDigest_congr _ _ _ (fun j _ => by
            rw [hs3_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero])
        rw [hm]
        exact readDigest_setDigestWords_eq s2 (scratchCompress + 32) _ (by omega)
      rw [h2]
      have h3 : readDigest s2 (codePtr + 32 * (x + m)) = readDigest s1 (codePtr + 32 * (x + m)) := by
        apply readDigest_congr; intro j hj
        rw [hs2_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
        exact setDigestWords_getMem_outside s1 scratchCompress _ _
          (fun k hk => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega))
      rw [h3]
      exact readDigest_congr s1 s _ (fun j _ => by simp only [MachineState.getMem, hs1_mem])
    rw [hlo, hhi]
  -- 5. Compression ECALL (1 step, 1 call)
  have hfetch_ec : fetch image s4 = some (.base .ECALL) :=
    fetch_of_hasSlice hecall_sl s4 0 (by decide) hs4_pc
  have hec := execute_step_compress image s4 allowCoins scratchCompress (heapPtr + 32 * (m + x))
    hfetch_ec hs4_x5 hs4_x10 hs4_x11 hs4_x12 hs4_x13 hscA hscB (by omega) (by omega)
  rw [hbuf64] at hec
  have h26 : execute image 26 s allowCoins = pure ⟨.unfinished, s4, 26, 0⟩ := by
    rw [show (26 : Nat) = 3 + (8 + (8 + 7)) by omega,
        execute_compose_pure h3, execute_compose_pure hcp0', execute_compose_pure hcp1', h7]
    simp only [pure_bind, Execution.charge]
  have h27 : execute image 27 s allowCoins =
      (do
        let d ← World.query (.inr (.inl
          (readDigest s (codePtr + 32 * (x + m)) ++ readDigest s (codePtr + 32 * x))))
        pure ⟨.unfinished, writeBits s4 (BitVec.ofNat 64 (heapPtr + 32 * (m + x))) d,
          26 + COMPRESSION_CYCLES, 1⟩) := by
    rw [show (27 : Nat) = 26 + 1 by omega, execute_compose_pure h26, hec]
    simp only [bind_assoc, pure_bind, Execution.charge, Nat.add_zero]
  -- 6. Tail (2 steps): ADDI x20 x20 1; BNE x20 x16 (-112)
  let s5 (d : Digest) : MachineState :=
    (setDigestWords s4 (heapPtr + 32 * (m + x)) d).setPC (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 73)))
  let s6 (d : Digest) : MachineState := execInstrBr (s5 d) (.ADDI .x20 .x20 1#12)
  let stepFin (d : Digest) : MachineState := execInstrBr (s6 d) cosetLeafBneInstr
  have hwb : ∀ d : Digest, writeBits s4 (BitVec.ofNat 64 (heapPtr + 32 * (m + x))) d = s5 d := by
    intro d
    rw [writeBits_256_eq_setDigestWords s4 (heapPtr + 32 * (m + x)) d (by omega)]
    simp only [s5, hs4_pc, pc_add_four]
  have htail : ∀ d : Digest,
      execute image 2 (s5 d) allowCoins = pure ⟨.unfinished, stepFin d, 2, 0⟩ ∧
      (stepFin d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if x + 1 = m then libBase + 75 else libBase + 46)) ∧
      (stepFin d).getReg .x20 = BitVec.ofNat 64 (x + 1) ∧
      readDigest (stepFin d) (heapPtr + 32 * (m + x)) = d ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
        r ≠ .x13 → r ≠ .x20 → r ≠ .x22 → r ≠ .x23 → (stepFin d).getReg r = s.getReg r) ∧
      (∀ w : Word,
        (∀ j < 8, w ≠ BitVec.ofNat 64 (scratchCompress + 8 * j)) →
        (∀ j < 4, w ≠ BitVec.ofNat 64 (heapPtr + 32 * (m + x) + 8 * j)) →
        (stepFin d).getMem w = s.getMem w) := by
    intro d
    have hs5_pc : (s5 d).pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 73)) := setPC_pc' _ _
    have hs5_reg : ∀ r : Reg, (s5 d).getReg r = s4.getReg r := fun r => by
      simp only [s5, getReg_setPC', setDigestWords_getReg]
    have hf1 : fetch image (s5 d) = some (.base (.ADDI .x20 .x20 1#12)) :=
      fetch_of_hasSlice htail_sl (s5 d) 0 (by decide) hs5_pc
    have he1 := execute_step_base image (s5 d) allowCoins (.ADDI .x20 .x20 1#12) hf1 rfl rfl
    have hs6_pc : (s6 d).pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 74)) := by
      simp only [s6, execInstrBr, setPC_pc', hs5_pc, pc_add_four]
    have hf2 : fetch image (s6 d) = some (.base cosetLeafBneInstr) :=
      fetch_of_hasSlice htail_sl (s6 d) 1 (by decide)
        (by simpa [show libBase + 73 + 1 = libBase + 74 by omega] using hs6_pc)
    have he2 := execute_step_base image (s6 d) allowCoins cosetLeafBneInstr hf2 rfl rfl
    have hs6_x20 : (s6 d).getReg .x20 = BitVec.ofNat 64 (x + 1) := by
      have h20 : (s5 d).getReg .x20 = BitVec.ofNat 64 x := by
        rw [hs5_reg .x20, hs4_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), hx20]
      simp only [s6, execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
        not_false_eq_true, h20, signExtend12_ofNat_lt 1 (by omega)]
      rw [← BitVec.ofNat_add]
    have hs6_x16 : (s6 d).getReg .x16 = BitVec.ofNat 64 m := by
      simp only [s6, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, reduceCtorEq,
        not_false_eq_true, hs5_reg .x16]
      rw [hs4_reg .x16 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx16]
    have hfin_eq : stepFin d = (s6 d).setPC
        (BitVec.ofNat 64 (0x1000 + 4 * (if x + 1 = m then libBase + 75 else libBase + 46))) := by
      simp only [stepFin, cosetLeafBneInstr, execInstrBr, hs6_x20, hs6_x16, hs6_pc, se13_neg112]
      by_cases hdone : x + 1 = m
      · subst hdone
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pc_add_four]
      · have hne : BitVec.ofNat 64 (x + 1) ≠ BitVec.ofNat 64 m :=
          bv_ofNat_ne_of_ne (by omega) (by omega) hdone
        simp only [hdone, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]
        rw [pc_sub_4k (libBase + 74) 28 (by omega)]
        simp [show libBase + 74 - 28 = libBase + 46 by omega]
    have hfin_mem : ∀ w : Word, (stepFin d).getMem w = (setDigestWords s4 (heapPtr + 32 * (m + x)) d).getMem w := by
      intro w
      rw [hfin_eq, getMem_setPC']
      simp only [s6, s5, execInstrBr, getMem_setPC', getMem_setReg']
    refine ⟨?_, by rw [hfin_eq, setPC_pc'], by rw [hfin_eq, getReg_setPC', hs6_x20], ?_, ?_, ?_⟩
    · rw [show (2 : Nat) = 1 + 1 from rfl, execute_compose_pure he1, he2]
      simp only [pure_bind, Execution.charge, instructionCycles]
      rfl
    · have hrd := readDigest_congr (stepFin d) (setDigestWords s4 (heapPtr + 32 * (m + x)) d)
        (heapPtr + 32 * (m + x)) (fun j _ => hfin_mem _)
      rw [hrd]
      exact readDigest_setDigestWords_eq s4 (heapPtr + 32 * (m + x)) d (by omega)
    · intro r h5 h6 h7 h10 h11 h12 h13 h20 h22 h23
      rw [hfin_eq, getReg_setPC']
      have h1 : (s6 d).getReg r = (s5 d).getReg r := by
        simp only [s6, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h20, not_false_eq_true]
      rw [h1, hs5_reg r, hs4_reg r h5 h6 h7 h10 h11 h12 h13 h22 h23]
    · intro w hnotSc hnotH
      rw [hfin_mem w, setDigestWords_getMem_outside s4 (heapPtr + 32 * (m + x)) d w hnotH]
      simp only [MachineState.getMem, hs4_mem]
      change s3.getMem w = s.getMem w
      rw [hs3_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg']
      rw [setDigestWords_getMem_outside s2 (scratchCompress + 32) _ w
        (fun j hj => by have heq : scratchCompress + 32 + 8 * j = scratchCompress + 8 * (j + 4) := by omega
                        rw [heq]; exact hnotSc (j + 4) (by omega))]
      rw [hs2_def]; simp only [copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
      rw [setDigestWords_getMem_outside s1 scratchCompress _ w
        (fun j hj => hnotSc j (by omega))]
      simp only [MachineState.getMem, hs1_mem]
  refine ⟨stepFin, fun d => (htail d).2, ?_⟩
  have h27u : ∀ res ∈ support (execute image 27 s allowCoins), res.exit = .unfinished := by
    rw [h27]; intro res hres; simp at hres; rcases hres with ⟨_, _, rfl⟩; rfl
  rw [show (29 : Nat) = 27 + 2 by omega, execute_compose_bind h27u, h27]
  simp only [bind_assoc, pure_bind]
  congr 1; funext d
  have h2s : execute image 2 (writeBits s4 (BitVec.ofNat 64 (heapPtr + 32 * (m + x))) d) allowCoins =
      pure ⟨.unfinished, stepFin d, 2, 0⟩ :=
    (congrArg (fun st => execute image 2 st allowCoins) (hwb d)).trans (htail d).1
  change (do let r2 ← execute image 2 (writeBits s4 (BitVec.ofNat 64 (heapPtr + 32 * (m + x))) d) allowCoins
             pure (r2.charge (26 + COMPRESSION_CYCLES) 1)) = _
  rw [h2s]
  simp only [pure_bind, Execution.charge, Nat.add_zero]
  have hc : 26 + COMPRESSION_CYCLES + 2 = 28 + COMPRESSION_CYCLES := by omega
  rw [hc]

/-- Full leaf loop (`count` remaining leaves starting at `start`, `start + count = m`). -/
private theorem execute_cosetLeaf_loop (image : Image) (libBase codePtr heapPtr m : Nat)
    (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (hmLo : 2 ≤ m) (hmHi : m ≤ 32)
    (hcA : codePtr % 8 = 0) (hhA : heapPtr % 8 = 0)
    (hdisj1 : scratchCompress + 64 ≤ codePtr)
    (hdisj2 : codePtr + 64 * m ≤ heapPtr)
    (hhB : heapPtr + 64 * m ≤ MEMORY_BYTES)
    (code : Nat → Digest) :
    ∀ (count start : Nat) (_hpos : 0 < count) (hsum : start + count = m)
      (heap0 : Nat → Digest) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 46)) →
      s.getReg .x14 = BitVec.ofNat 64 codePtr →
      s.getReg .x15 = BitVec.ofNat 64 heapPtr →
      s.getReg .x16 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 start →
      s.getReg .x21 = BitVec.ofNat 64 scratchCompress →
      s.getReg .x29 = BitVec.ofNat 64 (32 * m) →
      (∀ i < 2 * m, readDigest s (codePtr + 32 * i) = code i) →
      (∀ x < start, readDigest s (heapPtr + 32 * (m + x)) = heap0 (m + x)) →
      ∃ fin : (Nat → Digest) → MachineState,
        (∀ heap ∈ support (cosetLeafOracle code m start count heap0),
          (fin heap).pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 75)) ∧
          (∀ x < m, readDigest (fin heap) (heapPtr + 32 * (m + x)) = heap (m + x)) ∧
          (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
            r ≠ .x13 → r ≠ .x20 → r ≠ .x22 → r ≠ .x23 → (fin heap).getReg r = s.getReg r) ∧
          (∀ w : Word,
            (∀ j < 8, w ≠ BitVec.ofNat 64 (scratchCompress + 8 * j)) →
            (∀ x, start ≤ x → x < m → ∀ j < 4, w ≠ BitVec.ofNat 64 (heapPtr + 32 * (m + x) + 8 * j)) →
            (fin heap).getMem w = s.getMem w)) ∧
        execute image (count * 29) s allowCoins =
          (do
            let heap ← cosetLeafOracle code m start count heap0
            pure ⟨.unfinished, fin heap, count * (28 + COMPRESSION_CYCLES), count⟩) := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  intro count
  induction count with
  | zero => intro _ hpos; omega
  | succ c ih =>
    intro start _ hsum heap0 s hpc hx14 hx15 hx16 hx20 hx21 hx29 hcode hprev
    have hstep := execute_cosetLeaf_step image libBase codePtr heapPtr m start s allowCoins
      hlib hmLo hmHi (by omega) hcA hhA hdisj1 hdisj2 hhB hpc hx14 hx15 hx16 hx20 hx21 hx29
    rcases hstep with ⟨stepFin, hstepPost, hstepExec⟩
    have hc1 : readDigest s (codePtr + 32 * start) = code start := hcode start (by omega)
    have hc2 : readDigest s (codePtr + 32 * (start + m)) = code (start + m) := hcode (start + m) (by omega)
    rw [hc1, hc2] at hstepExec
    cases c with
    | zero =>
      have hsm : start + 1 = m := by omega
      refine ⟨fun heap => stepFin (heap (m + start)), fun heap hmem => ?_, ?_⟩
      · have hp := hstepPost (heap (m + start))
        refine ⟨by simpa [hsm] using hp.1, ?_, hp.2.2.2.1, ?_⟩
        · intro x hx
          by_cases hxs : x = start
          · subst hxs; exact hp.2.2.1
          · have hlt : x < start := by omega
            have hrd : readDigest (stepFin (heap (m + start))) (heapPtr + 32 * (m + x)) =
                readDigest s (heapPtr + 32 * (m + x)) :=
              readDigest_congr _ _ _ (fun j hj => hp.2.2.2.2 _
                (fun k hk => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega))
                (fun k hk => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega)))
            rw [hrd, hprev x hlt]
            exact (cosetLeafOracle_preserves code m 1 start heap0 heap hmem (m + x) (by omega)).symm
        · intro w hsc hH
          exact hp.2.2.2.2 w hsc (fun j hj => hH start (by omega) (by omega) j hj)
      · rw [Nat.one_mul, hstepExec, cosetLeafOracle_succ]
        conv_rhs => rw [oc_bind_assoc]
        congr 1; funext d
        rw [cosetLeafOracle_zero, oc_pure_bind]
        simp only [↓reduceIte, Nat.zero_add, Nat.one_mul]
    | succ c' =>
      have hne : ¬ (start + 1 = m) := by omega
      have hstep_ih : ∀ d : Digest,
          let heap1 := fun idx => if idx = m + start then d else heap0 idx
          ∃ restFin : (Nat → Digest) → MachineState,
            (∀ heap ∈ support (cosetLeafOracle code m (start + 1) (c' + 1) heap1),
              (restFin heap).pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 75)) ∧
              (∀ x < m, readDigest (restFin heap) (heapPtr + 32 * (m + x)) = heap (m + x)) ∧
              (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
                r ≠ .x13 → r ≠ .x20 → r ≠ .x22 → r ≠ .x23 → (restFin heap).getReg r = (stepFin d).getReg r) ∧
              (∀ w : Word,
                (∀ j < 8, w ≠ BitVec.ofNat 64 (scratchCompress + 8 * j)) →
                (∀ x, start + 1 ≤ x → x < m → ∀ j < 4, w ≠ BitVec.ofNat 64 (heapPtr + 32 * (m + x) + 8 * j)) →
                (restFin heap).getMem w = (stepFin d).getMem w)) ∧
            execute image ((c' + 1) * 29) (stepFin d) allowCoins =
              (do
                let heap ← cosetLeafOracle code m (start + 1) (c' + 1) heap1
                pure ⟨.unfinished, restFin heap, (c' + 1) * (28 + COMPRESSION_CYCLES), c' + 1⟩) := by
        intro d
        have hp := hstepPost d
        exact ih (start + 1) (by omega) (by omega)
          (fun idx => if idx = m + start then d else heap0 idx) (stepFin d)
          (by simpa [hne] using hp.1)
          (by rw [hp.2.2.2.1 .x14 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), hx14])
          (by rw [hp.2.2.2.1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
          (by rw [hp.2.2.2.1 .x16 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), hx16])
          hp.2.1
          (by rw [hp.2.2.2.1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), hx21])
          (by rw [hp.2.2.2.1 .x29 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), hx29])
          (fun i hi => by
            rw [readDigest_congr _ s _ (fun j hj => hp.2.2.2.2 _
              (fun k hk => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega))
              (fun k hk => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega)))]
            exact hcode i hi)
          (fun x hx => by
            by_cases hxs : x = start
            · subst hxs; simp only [↓reduceIte]; exact hp.2.2.1
            · have hlt : x < start := by omega
              have hneIdx : m + x ≠ m + start := by omega
              simp only [hneIdx, ↓reduceIte]
              rw [readDigest_congr _ s _ (fun j hj => hp.2.2.2.2 _
                (fun k hk => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega))
                (fun k hk => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega)))]
              exact hprev x hlt)
      let restFin (d : Digest) := Classical.choose (hstep_ih d)
      have hrestSpec (d : Digest) := Classical.choose_spec (hstep_ih d)
      let fin (heap : Nat → Digest) : MachineState := restFin (heap (m + start)) heap
      refine ⟨fin, fun heap hmem => ?_, ?_⟩
      · rw [cosetLeafOracle, mem_support_bind_iff] at hmem
        rcases hmem with ⟨d, _, hrestMem⟩
        have hhd : heap (m + start) = d := by
          have h1 := cosetLeafOracle_preserves code m (c' + 1) (start + 1)
            (fun idx => if idx = m + start then d else heap0 idx) heap hrestMem (m + start) (by omega)
          simpa using h1
        have hrp := (hrestSpec d).1 heap hrestMem
        have hp := hstepPost d
        refine ⟨by simpa [fin, hhd] using hrp.1, fun x hx => by simpa [fin, hhd] using hrp.2.1 x hx, ?_, ?_⟩
        · intro r h5 h6 h7 h10 h11 h12 h13 h20 h22 h23
          simp only [fin, hhd]
          rw [hrp.2.2.1 r h5 h6 h7 h10 h11 h12 h13 h20 h22 h23,
              hp.2.2.2.1 r h5 h6 h7 h10 h11 h12 h13 h20 h22 h23]
        · intro w hsc hH
          simp only [fin, hhd]
          rw [hrp.2.2.2 w hsc (fun x hx1 hx2 j hj => hH x (by omega) hx2 j hj),
              hp.2.2.2.2 w hsc (fun j hj => hH start (by omega) (by omega) j hj)]
      · have h29u : ∀ res ∈ support (execute image 29 s allowCoins), res.exit = .unfinished := by
          rw [hstepExec]; intro res hres; simp at hres; rcases hres with ⟨_, _, rfl⟩; rfl
        rw [show (c' + 2) * 29 = 29 + (c' + 1) * 29 by omega,
            execute_compose_bind h29u, hstepExec, cosetLeafOracle_succ]
        conv_lhs => rw [oc_bind_assoc]
        conv_rhs => rw [oc_bind_assoc]
        congr 1; funext d
        rw [oc_pure_bind, (hrestSpec d).2]
        conv_lhs => rw [oc_bind_assoc]
        apply bind_congr_of_forall_mem_support
        intro heap hrestMem
        rw [oc_pure_bind]
        have hhd : heap (m + start) = d := by
          have h1 := cosetLeafOracle_preserves code m (c' + 1) (start + 1)
            (fun idx => if idx = m + start then d else heap0 idx) heap hrestMem (m + start) (by omega)
          simpa using h1
        dsimp only [Execution.charge, fin]
        rw [hhd]
        have hc1 : 28 + COMPRESSION_CYCLES + (c' + 1) * (28 + COMPRESSION_CYCLES) =
            (c' + 2) * (28 + COMPRESSION_CYCLES) := by ring
        have hc2 : 1 + (c' + 1) = c' + 2 := by omega
        rw [hc1, hc2]

/-! ## Step 2: Internal-Node Loop (`coset-int`, `10` steps & `1` call per internal node) -/

private theorem execute_cosetInt_step (image : Image) (libBase heapPtr m u : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (hmLo : 2 ≤ m) (hmHi : m ≤ 32) (huPos : 1 ≤ u) (huLt : u < m)
    (hhA : heapPtr % 8 = 0) (hhB : heapPtr + 64 * m ≤ MEMORY_BYTES)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 76)))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 heapPtr)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 u) :
    ∃ stepFin : Digest → MachineState,
      (∀ d : Digest,
        (stepFin d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if u = 1 then libBase + 86 else libBase + 76)) ∧
        (stepFin d).getReg .x20 = BitVec.ofNat 64 (u - 1) ∧
        readDigest (stepFin d) (heapPtr + 32 * u) = d ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
          r ≠ .x13 → r ≠ .x20 → (stepFin d).getReg r = s.getReg r) ∧
        (∀ w : Word,
          (∀ j < 4, w ≠ BitVec.ofNat 64 (heapPtr + 32 * u + 8 * j)) →
          (stepFin d).getMem w = s.getMem w)) ∧
      execute image 10 s allowCoins =
        (do
          let d ← World.query (.inr (.inl
            (readDigest s (heapPtr + 32 * (2 * u + 1)) ++ readDigest s (heapPtr + 32 * (2 * u)))))
          pure ⟨.unfinished, stepFin d, 9 + COMPRESSION_CYCLES, 1⟩) := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hprep_sl : HasSlice image (libBase + 76) cosetIntPrepInstrs :=
    hasSlice_extract hlib 76 (by rw [vcrLibBasic_len]; decide) coset_slice_intPrep
  have hecall_sl : HasSlice image (libBase + 83) [.ECALL] :=
    hasSlice_extract hlib 83 (by rw [vcrLibBasic_len]; decide) coset_slice_intEcall
  have htail_sl : HasSlice image (libBase + 84) [.ADDI .x20 .x20 (BitVec.ofNat 12 4095), cosetIntBneInstr] :=
    hasSlice_extract hlib 84 (by rw [vcrLibBasic_len]; decide) coset_slice_intTail
  -- 1. Prep (7 steps)
  have hprep_mem : ∀ k (hk : k < cosetIntPrepInstrs.length),
      memoryArgumentsValid ((cosetIntPrepInstrs.take k).foldl execInstrBr s) cosetIntPrepInstrs[k] = true := by
    intro k hk
    have hk7 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
      simp [cosetIntPrepInstrs] at hk; omega
    rcases hk7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have h7 : execute image 7 s allowCoins =
      pure ⟨.unfinished, cosetIntPrepInstrs.foldl execInstrBr s, 7, 0⟩ :=
    execute_linear_block image (libBase + 76) cosetIntPrepInstrs s allowCoins hprep_sl hpc
      cosetIntPrep_lin hprep_mem
  set s1 := cosetIntPrepInstrs.foldl execInstrBr s
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 83)) := by
    simp only [s1, cosetIntPrepInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_x5 : s1.getReg .x5 = 0 := by
    simp only [s1, cosetIntPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]; rfl
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 (heapPtr + 32 * (2 * u)) := by
    simp only [s1, cosetIntPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx15, hx20]
    change BitVec.ofNat 64 heapPtr + (BitVec.ofNat 64 u <<< 6) = _
    rw [bv_ofNat_shl, ← BitVec.ofNat_add, show u * 2 ^ 6 = 32 * (2 * u) by omega]
  have hs1_x11 : s1.getReg .x11 = 64 := by
    simp only [s1, cosetIntPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 64 (by omega), BitVec.zero_add]; rfl
  have hs1_x12 : s1.getReg .x12 = BitVec.ofNat 64 (heapPtr + 32 * u) := by
    simp only [s1, cosetIntPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx15, hx20]
    change BitVec.ofNat 64 heapPtr + (BitVec.ofNat 64 u <<< 5) = _
    rw [bv_ofNat_shl, ← BitVec.ofNat_add, show u * 2 ^ 5 = 32 * u by omega]
  have hs1_x13 : s1.getReg .x13 = 0 := by
    simp only [s1, cosetIntPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]; rfl
  have hs1_reg : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      r ≠ .x13 → s1.getReg r = s.getReg r := by
    intro r h5 h6 h7 h10 h11 h12 h13
    simp only [s1, cosetIntPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h5, h6, h7, h10, h11, h12, h13, not_false_eq_true]
  have hs1_mem : s1.mem = s.mem := by
    simp only [s1, cosetIntPrepInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  have hbuf64 : readBuffer s1 (heapPtr + 32 * (2 * u)) 64 =
      readDigest s (heapPtr + 32 * (2 * u + 1)) ++ readDigest s (heapPtr + 32 * (2 * u)) := by
    rw [readBuffer_64_eq_readDigest s1 (heapPtr + 32 * (2 * u)) (by omega)]
    rw [show heapPtr + 32 * (2 * u) + 32 = heapPtr + 32 * (2 * u + 1) by omega]
    rw [readDigest_congr s1 s _ (fun j _ => by simp only [MachineState.getMem, hs1_mem]),
        readDigest_congr s1 s _ (fun j _ => by simp only [MachineState.getMem, hs1_mem])]
  -- 2. Compression ECALL (1 step, 1 call)
  have hfetch_ec : fetch image s1 = some (.base .ECALL) :=
    fetch_of_hasSlice hecall_sl s1 0 (by decide) hs1_pc
  have hec := execute_step_compress image s1 allowCoins (heapPtr + 32 * (2 * u)) (heapPtr + 32 * u)
    hfetch_ec hs1_x5 hs1_x10 hs1_x11 hs1_x12 hs1_x13 (by omega) (by omega) (by omega) (by omega)
  rw [hbuf64] at hec
  have h8 : execute image 8 s allowCoins =
      (do
        let d ← World.query (.inr (.inl
          (readDigest s (heapPtr + 32 * (2 * u + 1)) ++ readDigest s (heapPtr + 32 * (2 * u)))))
        pure ⟨.unfinished, writeBits s1 (BitVec.ofNat 64 (heapPtr + 32 * u)) d,
          7 + COMPRESSION_CYCLES, 1⟩) := by
    rw [show (8 : Nat) = 7 + 1 by omega, execute_compose_pure h7, hec]
    simp only [bind_assoc, pure_bind, Execution.charge, Nat.add_zero]
  -- 3. Tail (2 steps): ADDI x20 x20 (-1); BNE x20 x0 (-36)
  let s2 (d : Digest) : MachineState :=
    (setDigestWords s1 (heapPtr + 32 * u) d).setPC (BitVec.ofNat 64 (0x1000 + 4 * (libBase + 84)))
  let s3 (d : Digest) : MachineState := execInstrBr (s2 d) (.ADDI .x20 .x20 (BitVec.ofNat 12 4095))
  let stepFin (d : Digest) : MachineState := execInstrBr (s3 d) cosetIntBneInstr
  have hwb : ∀ d : Digest, writeBits s1 (BitVec.ofNat 64 (heapPtr + 32 * u)) d = s2 d := by
    intro d
    rw [writeBits_256_eq_setDigestWords s1 (heapPtr + 32 * u) d (by omega)]
    simp only [s2, hs1_pc, pc_add_four]
  have htail : ∀ d : Digest,
      execute image 2 (s2 d) allowCoins = pure ⟨.unfinished, stepFin d, 2, 0⟩ ∧
      (stepFin d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if u = 1 then libBase + 86 else libBase + 76)) ∧
      (stepFin d).getReg .x20 = BitVec.ofNat 64 (u - 1) ∧
      readDigest (stepFin d) (heapPtr + 32 * u) = d ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
        r ≠ .x13 → r ≠ .x20 → (stepFin d).getReg r = s.getReg r) ∧
      (∀ w : Word,
        (∀ j < 4, w ≠ BitVec.ofNat 64 (heapPtr + 32 * u + 8 * j)) →
        (stepFin d).getMem w = s.getMem w) := by
    intro d
    have hs2_pc : (s2 d).pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 84)) := setPC_pc' _ _
    have hs2_reg : ∀ r : Reg, (s2 d).getReg r = s1.getReg r := fun r => by
      simp only [s2, getReg_setPC', setDigestWords_getReg]
    have hf1 : fetch image (s2 d) = some (.base (.ADDI .x20 .x20 (BitVec.ofNat 12 4095))) :=
      fetch_of_hasSlice htail_sl (s2 d) 0 (by decide) hs2_pc
    have he1 := execute_step_base image (s2 d) allowCoins (.ADDI .x20 .x20 (BitVec.ofNat 12 4095)) hf1 rfl rfl
    have hs3_pc : (s3 d).pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 85)) := by
      simp only [s3, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
    have hf2 : fetch image (s3 d) = some (.base cosetIntBneInstr) :=
      fetch_of_hasSlice htail_sl (s3 d) 1 (by decide)
        (by simpa [show libBase + 84 + 1 = libBase + 85 by omega] using hs3_pc)
    have he2 := execute_step_base image (s3 d) allowCoins cosetIntBneInstr hf2 rfl rfl
    have hs3_x20 : (s3 d).getReg .x20 = BitVec.ofNat 64 (u - 1) := by
      have h20 : (s2 d).getReg .x20 = BitVec.ofNat 64 u := by
        rw [hs2_reg .x20, hs1_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), hx20]
      simp only [s3, execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
        not_false_eq_true, h20, se12_neg1]
      exact bv_ofNat_sub u 1 (by omega)
    have hfin_eq : stepFin d = (s3 d).setPC
        (BitVec.ofNat 64 (0x1000 + 4 * (if u = 1 then libBase + 86 else libBase + 76))) := by
      simp only [stepFin, cosetIntBneInstr, execInstrBr, hs3_x20, getReg_x0', hs3_pc, se13_neg36]
      by_cases hu1 : u = 1
      · subst hu1
        simp only [Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pc_add_four]
      · have hne : BitVec.ofNat 64 (u - 1) ≠ 0#64 :=
          bv_ofNat_ne_of_ne (by omega) (by decide) (by omega)
        simp only [hu1, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]
        rw [pc_sub_4k (libBase + 85) 9 (by omega)]
        simp [show libBase + 85 - 9 = libBase + 76 by omega]
    have hfin_mem : ∀ w : Word, (stepFin d).getMem w = (setDigestWords s1 (heapPtr + 32 * u) d).getMem w := by
      intro w
      rw [hfin_eq, getMem_setPC']
      simp only [s3, s2, execInstrBr, getMem_setPC', getMem_setReg']
    refine ⟨?_, by rw [hfin_eq, setPC_pc'], by rw [hfin_eq, getReg_setPC', hs3_x20], ?_, ?_, ?_⟩
    · rw [show (2 : Nat) = 1 + 1 from rfl, execute_compose_pure he1, he2]
      simp only [pure_bind, Execution.charge, instructionCycles]
      rfl
    · have hrd := readDigest_congr (stepFin d) (setDigestWords s1 (heapPtr + 32 * u) d)
        (heapPtr + 32 * u) (fun j _ => hfin_mem _)
      rw [hrd]
      exact readDigest_setDigestWords_eq s1 (heapPtr + 32 * u) d (by omega)
    · intro r h5 h6 h7 h10 h11 h12 h13 h20
      rw [hfin_eq, getReg_setPC']
      have h1 : (s3 d).getReg r = (s2 d).getReg r := by
        simp only [s3, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h20, not_false_eq_true]
      rw [h1, hs2_reg r, hs1_reg r h5 h6 h7 h10 h11 h12 h13]
    · intro w hnotH
      rw [hfin_mem w, setDigestWords_getMem_outside s1 (heapPtr + 32 * u) d w hnotH]
      simp only [MachineState.getMem, hs1_mem]
  refine ⟨stepFin, fun d => (htail d).2, ?_⟩
  have h8u : ∀ res ∈ support (execute image 8 s allowCoins), res.exit = .unfinished := by
    rw [h8]; intro res hres; simp at hres; rcases hres with ⟨_, _, rfl⟩; rfl
  rw [show (10 : Nat) = 8 + 2 by omega, execute_compose_bind h8u, h8]
  simp only [bind_assoc, pure_bind]
  congr 1; funext d
  have h2s : execute image 2 (writeBits s1 (BitVec.ofNat 64 (heapPtr + 32 * u)) d) allowCoins =
      pure ⟨.unfinished, stepFin d, 2, 0⟩ :=
    (congrArg (fun st => execute image 2 st allowCoins) (hwb d)).trans (htail d).1
  change (do let r2 ← execute image 2 (writeBits s1 (BitVec.ofNat 64 (heapPtr + 32 * u)) d) allowCoins
             pure (r2.charge (7 + COMPRESSION_CYCLES) 1)) = _
  rw [h2s]
  simp only [pure_bind, Execution.charge, Nat.add_zero]
  have hc : 7 + COMPRESSION_CYCLES + 2 = 9 + COMPRESSION_CYCLES := by omega
  rw [hc]

/-- Full internal-node loop (`top` down to `1`, `1 ≤ top < m`). -/
private theorem execute_cosetInt_loop (image : Image) (libBase heapPtr m : Nat)
    (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (hmLo : 2 ≤ m) (hmHi : m ≤ 32)
    (hhA : heapPtr % 8 = 0) (hhB : heapPtr + 64 * m ≤ MEMORY_BYTES) :
    ∀ (top : Nat) (_hpos : 0 < top) (hlt : top < m) (heap0 : Nat → Digest) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 76)) →
      s.getReg .x15 = BitVec.ofNat 64 heapPtr →
      s.getReg .x20 = BitVec.ofNat 64 top →
      (∀ u, top < u → u < 2 * m → readDigest s (heapPtr + 32 * u) = heap0 u) →
      ∃ fin : (Nat → Digest) → MachineState,
        (∀ heap ∈ support (cosetIntOracle top heap0),
          (fin heap).pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 86)) ∧
          (∀ u, 1 ≤ u → u < 2 * m → readDigest (fin heap) (heapPtr + 32 * u) = heap u) ∧
          (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
            r ≠ .x13 → r ≠ .x20 → (fin heap).getReg r = s.getReg r) ∧
          (∀ w : Word,
            (∀ u, 1 ≤ u → u ≤ top → ∀ j < 4, w ≠ BitVec.ofNat 64 (heapPtr + 32 * u + 8 * j)) →
            (fin heap).getMem w = s.getMem w)) ∧
        execute image (top * 10) s allowCoins =
          (do
            let heap ← cosetIntOracle top heap0
            pure ⟨.unfinished, fin heap, top * (9 + COMPRESSION_CYCLES), top⟩) := by
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  intro top
  induction top with
  | zero => intro hpos; omega
  | succ u ih =>
    intro _ hlt heap0 s hpc hx15 hx20 hupper
    have hstep := execute_cosetInt_step image libBase heapPtr m (u + 1) s allowCoins
      hlib hmLo hmHi (by omega) hlt hhA hhB hpc hx15 hx20
    rcases hstep with ⟨stepFin, hstepPost, hstepExec⟩
    have hcL : readDigest s (heapPtr + 32 * (2 * (u + 1))) = heap0 (2 * (u + 1)) :=
      hupper (2 * (u + 1)) (by omega) (by omega)
    have hcR : readDigest s (heapPtr + 32 * (2 * (u + 1) + 1)) = heap0 (2 * (u + 1) + 1) :=
      hupper (2 * (u + 1) + 1) (by omega) (by omega)
    rw [hcL, hcR] at hstepExec
    cases u with
    | zero =>
      refine ⟨fun heap => stepFin (heap 1), fun heap hmem => ?_, ?_⟩
      · have hp := hstepPost (heap 1)
        refine ⟨by simpa using hp.1, ?_, hp.2.2.2.1, ?_⟩
        · intro v hv1 hv2
          by_cases hv : v = 1
          · subst hv; exact hp.2.2.1
          · have hgt : 1 < v := by omega
            have hrd : readDigest (stepFin (heap 1)) (heapPtr + 32 * v) =
                readDigest s (heapPtr + 32 * v) :=
              readDigest_congr _ _ _ (fun j hj => hp.2.2.2.2 _
                (fun k hk => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega)))
            rw [hrd, hupper v hgt hv2]
            exact (cosetIntOracle_preserves 1 heap0 heap hmem v hgt).symm
        · intro w hH
          exact hp.2.2.2.2 w (fun j hj => hH 1 (by omega) (by omega) j hj)
      · rw [Nat.one_mul, hstepExec, cosetIntOracle_succ]
        conv_rhs => rw [oc_bind_assoc]
        congr 1
    | succ u' =>
      have hne1 : ¬ (u' + 2 = 1) := by omega
      have hstep_ih : ∀ d : Digest,
          let heap1 := fun idx => if idx = u' + 2 then d else heap0 idx
          ∃ restFin : (Nat → Digest) → MachineState,
            (∀ heap ∈ support (cosetIntOracle (u' + 1) heap1),
              (restFin heap).pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 86)) ∧
              (∀ v, 1 ≤ v → v < 2 * m → readDigest (restFin heap) (heapPtr + 32 * v) = heap v) ∧
              (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
                r ≠ .x13 → r ≠ .x20 → (restFin heap).getReg r = (stepFin d).getReg r) ∧
              (∀ w : Word,
                (∀ v, 1 ≤ v → v ≤ u' + 1 → ∀ j < 4, w ≠ BitVec.ofNat 64 (heapPtr + 32 * v + 8 * j)) →
                (restFin heap).getMem w = (stepFin d).getMem w)) ∧
            execute image ((u' + 1) * 10) (stepFin d) allowCoins =
              (do
                let heap ← cosetIntOracle (u' + 1) heap1
                pure ⟨.unfinished, restFin heap, (u' + 1) * (9 + COMPRESSION_CYCLES), u' + 1⟩) := by
        intro d
        have hp := hstepPost d
        exact ih (by omega) (by omega)
          (fun idx => if idx = u' + 2 then d else heap0 idx) (stepFin d)
          (by simpa [hne1] using hp.1)
          (by rw [hp.2.2.2.1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), hx15])
          (by simpa using hp.2.1)
          (fun v hv1 hv2 => by
            by_cases hvu : v = u' + 2
            · subst hvu; simp only [↓reduceIte]; exact hp.2.2.1
            · have hgt : u' + 2 < v := by omega
              simp only [hvu, ↓reduceIte]
              rw [readDigest_congr _ s _ (fun j hj => hp.2.2.2.2 _
                (fun k hk => bv_ofNat_ne_of_ne (by omega) (by omega) (by omega)))]
              exact hupper v hgt hv2)
      let restFin (d : Digest) := Classical.choose (hstep_ih d)
      have hrestSpec (d : Digest) := Classical.choose_spec (hstep_ih d)
      let fin (heap : Nat → Digest) : MachineState := restFin (heap (u' + 2)) heap
      refine ⟨fin, fun heap hmem => ?_, ?_⟩
      · rw [cosetIntOracle, mem_support_bind_iff] at hmem
        rcases hmem with ⟨d, _, hrestMem⟩
        have hhd : heap (u' + 2) = d := by
          have h1 := cosetIntOracle_preserves (u' + 1)
            (fun idx => if idx = u' + 2 then d else heap0 idx) heap hrestMem (u' + 2) (by omega)
          simpa using h1
        have hrp := (hrestSpec d).1 heap hrestMem
        have hp := hstepPost d
        refine ⟨by simpa [fin, hhd] using hrp.1, fun v hv1 hv2 => by simpa [fin, hhd] using hrp.2.1 v hv1 hv2, ?_, ?_⟩
        · intro r h5 h6 h7 h10 h11 h12 h13 h20
          simp only [fin, hhd]
          rw [hrp.2.2.1 r h5 h6 h7 h10 h11 h12 h13 h20,
              hp.2.2.2.1 r h5 h6 h7 h10 h11 h12 h13 h20]
        · intro w hH
          simp only [fin, hhd]
          rw [hrp.2.2.2 w (fun v hv1 hv2 j hj => hH v hv1 (by omega) j hj),
              hp.2.2.2.2 w (fun j hj => hH (u' + 2) (by omega) (by omega) j hj)]
      · have h10u : ∀ res ∈ support (execute image 10 s allowCoins), res.exit = .unfinished := by
          rw [hstepExec]; intro res hres; simp at hres; rcases hres with ⟨_, _, rfl⟩; rfl
        rw [show (u' + 2) * 10 = 10 + (u' + 1) * 10 by omega,
            execute_compose_bind h10u, hstepExec, cosetIntOracle_succ]
        conv_lhs => rw [oc_bind_assoc]
        conv_rhs => rw [oc_bind_assoc]
        congr 1; funext d
        rw [oc_pure_bind, (hrestSpec d).2]
        conv_lhs => rw [oc_bind_assoc]
        apply bind_congr_of_forall_mem_support
        intro heap hrestMem
        rw [oc_pure_bind]
        have hhd : heap (u' + 2) = d := by
          have h1 := cosetIntOracle_preserves (u' + 1)
            (fun idx => if idx = u' + 2 then d else heap0 idx) heap hrestMem (u' + 2) (by omega)
          simpa using h1
        dsimp only [Execution.charge, fin]
        rw [hhd]
        have hc1 : 9 + COMPRESSION_CYCLES + (u' + 1) * (9 + COMPRESSION_CYCLES) =
            (u' + 2) * (9 + COMPRESSION_CYCLES) := by ring
        have hc2 : 1 + (u' + 1) = u' + 2 := by omega
        rw [hc1, hc2]

/-! ## Step 3: Full `cosetTreeSub` Theorem -/

/-- Full refinement of `cosetTreeSub`: executes in `39 * m - 6` steps, `2 * m - 1` compression
calls, writing `MT_j` (`heap[1..2*m-1]`) into `heapPtr` with exact `cosetTreeOracle` semantics. -/
theorem execute_cosetTreeSub (image : Image) (libBase codePtr heapPtr m retIdx : Nat)
    (state : MachineState) (allowCoins : Bool)
    (hlib : HasVcrLibBasic image libBase)
    (hmLo : 2 ≤ m) (hmHi : m ≤ 32)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 44)))
    (hx1 : state.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 codePtr)
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 heapPtr)
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 m)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hcA : codePtr % 8 = 0) (hhA : heapPtr % 8 = 0)
    (hdisj1 : scratchCompress + 64 ≤ codePtr)
    (hdisj2 : codePtr + 64 * m ≤ heapPtr)
    (hhB : heapPtr + 64 * m ≤ MEMORY_BYTES) :
    let code := fun i => readDigest state (codePtr + 32 * i)
    ∃ fin : (Nat → Digest) → MachineState,
      (∀ heap ∈ support (cosetTreeOracle code m), CosetTreePost state heapPtr m retIdx heap (fin heap)) ∧
      execute image (cosetTreeStepCount m) state allowCoins =
        (do
          let heap ← cosetTreeOracle code m
          pure ⟨.unfinished, fin heap, cosetTreeCycleCount m, cosetTreeCallCount m⟩) := by
  dsimp only
  set code := fun i => readDigest state (codePtr + 32 * i)
  have hMb : MEMORY_BYTES < 2 ^ 64 := by unfold MEMORY_BYTES; omega
  have hpro_sl : HasSlice image (libBase + 44) cosetPrologueInstrs :=
    hasSlice_extract hlib 44 (by rw [vcrLibBasic_len]; decide) coset_slice_prologue
  have hmid_sl : HasSlice image (libBase + 75) [cosetMidInstr] :=
    hasSlice_extract hlib 75 (by rw [vcrLibBasic_len]; decide) coset_slice_mid
  have hret_sl : HasSlice image (libBase + 86) [cosetRetInstr] :=
    hasSlice_extract hlib 86 (by rw [vcrLibBasic_len]; decide) coset_slice_ret
  -- 1. Prologue (2 steps)
  have hpro_mem : ∀ k (hk : k < cosetPrologueInstrs.length),
      memoryArgumentsValid ((cosetPrologueInstrs.take k).foldl execInstrBr state) cosetPrologueInstrs[k] = true := by
    intro k hk
    have hk2 : k = 0 ∨ k = 1 := by simp [cosetPrologueInstrs] at hk; omega
    rcases hk2 with rfl | rfl <;> rfl
  have h2 : execute image 2 state allowCoins =
      pure ⟨.unfinished, cosetPrologueInstrs.foldl execInstrBr state, 2, 0⟩ :=
    execute_linear_block image (libBase + 44) cosetPrologueInstrs state allowCoins hpro_sl hpc
      cosetPrologue_lin hpro_mem
  set s1 := cosetPrologueInstrs.foldl execInstrBr state
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 46)) := by
    simp only [s1, cosetPrologueInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_x20 : s1.getReg .x20 = 0#64 := by
    simp only [s1, cosetPrologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (32 * m) := by
    simp only [s1, cosetPrologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx16]
    change BitVec.ofNat 64 m <<< 5 = _
    rw [bv_ofNat_shl, show m * 2 ^ 5 = 32 * m by omega]
  have hs1_reg : ∀ r : Reg, r ≠ .x20 → r ≠ .x29 → s1.getReg r = state.getReg r := by
    intro r h20 h29
    simp only [s1, cosetPrologueInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h20, h29, not_false_eq_true]
  have hs1_mem : s1.mem = state.mem := by
    simp only [s1, cosetPrologueInstrs, List.foldl, execInstrBr, setPC_mem, setReg_mem]
  -- 2. Leaf loop (m * 29 steps, m calls)
  have hleaves := execute_cosetLeaf_loop image libBase codePtr heapPtr m allowCoins
    hlib hmLo hmHi hcA hhA hdisj1 hdisj2 hhB code m 0 (by omega) (by omega) (fun _ => 0) s1
    hs1_pc
    (by rw [hs1_reg .x14 (by decide) (by decide), hx14])
    (by rw [hs1_reg .x15 (by decide) (by decide), hx15])
    (by rw [hs1_reg .x16 (by decide) (by decide), hx16])
    hs1_x20
    (by rw [hs1_reg .x21 (by decide) (by decide), hx21])
    hs1_x29
    (fun i _ => readDigest_congr s1 state _ (fun j _ => by simp only [MachineState.getMem, hs1_mem]))
    (fun _ hx => by omega)
  rcases hleaves with ⟨leafFin, hleafPost, hleafExec⟩
  -- 3. Transition + Internal loop + Return, parameterized by `hLeaf ∈ support (cosetLeafOracle ...)`
  have hrest_of_leaf : ∀ hLeaf ∈ support (cosetLeafOracle code m 0 m (fun _ => 0)),
      ∃ fin2 : (Nat → Digest) → MachineState,
        (∀ heap ∈ support (cosetIntOracle (m - 1) hLeaf),
          CosetTreePost state heapPtr m retIdx heap (fin2 heap)) ∧
        execute image (1 + ((m - 1) * 10 + 1)) (leafFin hLeaf) allowCoins =
          (do
            let heap ← cosetIntOracle (m - 1) hLeaf
            pure ⟨.unfinished, fin2 heap, 1 + ((m - 1) * (9 + COMPRESSION_CYCLES) + 1), m - 1⟩) := by
    intro hLeaf hLeafMem
    have hlp := hleafPost hLeaf hLeafMem
    -- Mid instruction: ADDI x20 x16 (-1)
    have hfMid : fetch image (leafFin hLeaf) = some (.base cosetMidInstr) :=
      fetch_of_hasSlice hmid_sl (leafFin hLeaf) 0 (by decide) hlp.1
    have heMid := execute_step_base image (leafFin hLeaf) allowCoins cosetMidInstr hfMid rfl rfl
    set s2 := execInstrBr (leafFin hLeaf) cosetMidInstr
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (libBase + 76)) := by
      simp only [s2, cosetMidInstr, execInstrBr, setPC_pc', hlp.1, pc_add_four]
    have hs2_x15 : s2.getReg .x15 = BitVec.ofNat 64 heapPtr := by
      simp only [s2, cosetMidInstr, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq,
        reduceCtorEq, not_false_eq_true]
      rw [hlp.2.2.1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x15 (by decide) (by decide), hx15]
    have hs2_x20 : s2.getReg .x20 = BitVec.ofNat 64 (m - 1) := by
      have h16 : (leafFin hLeaf).getReg .x16 = BitVec.ofNat 64 m := by
        rw [hlp.2.2.1 .x16 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
          hs1_reg .x16 (by decide) (by decide), hx16]
      simp only [s2, cosetMidInstr, execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq,
        reduceCtorEq, not_false_eq_true, h16, se12_neg1]
      exact bv_ofNat_sub m 1 (by omega)
    have hs2_reg : ∀ r : Reg, r ≠ .x20 → s2.getReg r = (leafFin hLeaf).getReg r := fun r hr => by
      simp only [s2, cosetMidInstr, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, hr, not_false_eq_true]
    have hs2_mem : s2.mem = (leafFin hLeaf).mem := by
      simp only [s2, cosetMidInstr, execInstrBr, setPC_mem, setReg_mem]
    -- Internal loop ((m - 1) * 10 steps, m - 1 calls)
    have hint := execute_cosetInt_loop image libBase heapPtr m allowCoins
      hlib hmLo hmHi hhA hhB (m - 1) (by omega) (by omega) hLeaf s2
      hs2_pc hs2_x15 hs2_x20
      (fun u hu1 hu2 => by
        rw [readDigest_congr s2 (leafFin hLeaf) _ (fun j _ => by simp only [MachineState.getMem, hs2_mem])]
        have hux : u = m + (u - m) := by omega
        rw [hux]
        exact hlp.2.1 (u - m) (by omega))
    rcases hint with ⟨intFin, hintPost, hintExec⟩
    -- Return instruction: JALR x0 x1 0
    let fin2 (heap : Nat → Digest) : MachineState := execInstrBr (intFin heap) cosetRetInstr
    have hret_of : ∀ heap ∈ support (cosetIntOracle (m - 1) hLeaf),
        execute image 1 (intFin heap) allowCoins = pure ⟨.unfinished, fin2 heap, 1, 0⟩ ∧
        CosetTreePost state heapPtr m retIdx heap (fin2 heap) := by
      intro heap hIntMem
      have hip := hintPost heap hIntMem
      have hfRet : fetch image (intFin heap) = some (.base cosetRetInstr) :=
        fetch_of_hasSlice hret_sl (intFin heap) 0 (by decide) hip.1
      have heRet := execute_step_base image (intFin heap) allowCoins cosetRetInstr hfRet rfl rfl
      have hx1_int : (intFin heap).getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
        rw [hip.2.2.1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide),
          hs2_reg .x1 (by decide),
          hlp.2.2.1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
          hs1_reg .x1 (by decide) (by decide), hx1]
      have hse0 : signExtend12 0#12 = 0#64 := by decide
      have heven : 0x1000 + 4 * retIdx = 2 * (0x800 + 2 * retIdx) := by omega
      have hmask : (BitVec.ofNat 64 (0x1000 + 4 * retIdx) + 0#64) &&& ~~~1#64 =
          BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
        rw [BitVec.add_zero, heven]
        exact bv_and_not_one_of_even (0x800 + 2 * retIdx) (by omega)
      have hsetx0 : (intFin heap).setReg .x0 ((intFin heap).pc + 4) = intFin heap := by
        cases intFin heap; simp [MachineState.setReg]
      have hfin2_eq : fin2 heap = (intFin heap).setPC (BitVec.ofNat 64 (0x1000 + 4 * retIdx)) := by
        simp only [fin2, cosetRetInstr, execInstrBr, hse0, hx1_int, hmask, hsetx0]
      refine ⟨by simpa only [instructionCycles, cosetRetInstr, fin2] using heRet, ?_⟩
      refine ⟨by rw [hfin2_eq, setPC_pc'], ?_, ?_, ?_⟩
      · intro u hu1 hu2
        rw [readDigest_congr (fin2 heap) (intFin heap) _ (fun j _ => by rw [hfin2_eq, getMem_setPC'])]
        exact hip.2.1 u hu1 hu2
      · intro r h5 h6 h7 h10 h11 h12 h13 h20 h22 h23 h29
        rw [hfin2_eq, getReg_setPC',
            hip.2.2.1 r h5 h6 h7 h10 h11 h12 h13 h20,
            hs2_reg r h20,
            hlp.2.2.1 r h5 h6 h7 h10 h11 h12 h13 h20 h22 h23,
            hs1_reg r h20 h29]
      · intro w hsc hH
        rw [hfin2_eq, getMem_setPC',
            hip.2.2.2 w (fun u hu1 hu2 j hj => hH u hu1 (by omega) j hj)]
        simp only [MachineState.getMem, hs2_mem]
        change (leafFin hLeaf).getMem w = state.getMem w
        rw [hlp.2.2.2 w hsc (fun x _ hx2 j hj => hH (m + x) (by omega) (by omega) j hj)]
        simp only [MachineState.getMem, hs1_mem]
    refine ⟨fin2, fun heap hIntMem => (hret_of heap hIntMem).2, ?_⟩
    have hIntU : ∀ res ∈ support (execute image ((m - 1) * 10) s2 allowCoins), res.exit = .unfinished := by
      rw [hintExec]; intro res hres; simp at hres; rcases hres with ⟨_, _, rfl⟩; rfl
    rw [execute_compose_pure heMid, execute_compose_bind hIntU, hintExec]
    simp only [bind_assoc, pure_bind]
    apply bind_congr_of_forall_mem_support
    intro heap hIntMem
    rw [(hret_of heap hIntMem).1]
    simp only [pure_bind, Execution.charge, instructionCycles, cosetMidInstr, Nat.add_zero, Nat.zero_add]
  -- Extract final state map using `hLeaf` reconstructed from `heap[m..2*m-1]`!
  -- Wait: `cosetIntOracle (m - 1) hLeaf` preserves `heap u = hLeaf u` for all `u ≥ m`!
  -- And `cosetIntOracle` ONLY reads `hLeaf u` for `u ≥ m`! So `fin` only depends on `heap`!
  -- Even simpler: index `fin` via `Classical.choose` on `hLeaf_of_heap`!
  let hLeafOf (heap : Nat → Digest) : Nat → Digest := fun u => if m ≤ u then heap u else 0
  have hLeafOf_eq : ∀ hLeaf ∈ support (cosetLeafOracle code m 0 m (fun _ => 0)),
      ∀ heap ∈ support (cosetIntOracle (m - 1) hLeaf), hLeafOf heap = hLeaf := by
    intro hLeaf hLeafMem heap hIntMem
    funext u
    simp only [hLeafOf]
    by_cases hu : m ≤ u
    · simp only [hu, ↓reduceIte]
      exact cosetIntOracle_preserves (m - 1) hLeaf heap hIntMem u (by omega)
    · simp only [hu, ↓reduceIte]
      exact (cosetLeafOracle_preserves code m m 0 (fun _ => 0) hLeaf hLeafMem u (by omega)).symm
  open Classical in
  let fin (heap : Nat → Digest) : MachineState :=
    if h : hLeafOf heap ∈ support (cosetLeafOracle code m 0 m (fun _ => 0)) then
      (Classical.choose (hrest_of_leaf (hLeafOf heap) h)) heap
    else state
  have hchoose_eq : ∀ (a b : Nat → Digest)
      (ha : a ∈ support (cosetLeafOracle code m 0 m (fun _ => 0)))
      (hb : b ∈ support (cosetLeafOracle code m 0 m (fun _ => 0))),
      a = b → Classical.choose (hrest_of_leaf a ha) = Classical.choose (hrest_of_leaf b hb) := by
    rintro a _ ha _ rfl; rfl
  refine ⟨fin, fun heap hmem => ?_, ?_⟩
  · rw [cosetTreeOracle, mem_support_bind_iff] at hmem
    rcases hmem with ⟨hLeaf, hLeafMem, hIntMem⟩
    have heq := hLeafOf_eq hLeaf hLeafMem heap hIntMem
    dsimp only [fin]
    rw [dif_pos (by rw [heq]; exact hLeafMem)]
    rw [hchoose_eq (hLeafOf heap) hLeaf (by rw [heq]; exact hLeafMem) hLeafMem heq]
    exact (Classical.choose_spec (hrest_of_leaf hLeaf hLeafMem)).1 heap hIntMem
  · have h2l_u : ∀ res ∈ support (execute image (m * 29) s1 allowCoins), res.exit = .unfinished := by
      rw [hleafExec]; intro res hres; simp at hres; rcases hres with ⟨_, _, rfl⟩; rfl
    rw [show cosetTreeStepCount m = 2 + (m * 29 + (1 + ((m - 1) * 10 + 1))) by
          unfold cosetTreeStepCount; omega,
        execute_compose_pure h2, execute_compose_bind h2l_u, hleafExec]
    dsimp only [cosetTreeOracle]
    simp only [bind_assoc, pure_bind]
    apply bind_congr_of_forall_mem_support
    intro hLeaf hLeafMem
    rw [(Classical.choose_spec (hrest_of_leaf hLeaf hLeafMem)).2]
    simp only [bind_assoc, pure_bind]
    apply bind_congr_of_forall_mem_support
    intro heap hIntMem
    have heq := hLeafOf_eq hLeaf hLeafMem heap hIntMem
    have hfin_eq : fin heap = (Classical.choose (hrest_of_leaf hLeaf hLeafMem)) heap := by
      dsimp only [fin]
      rw [dif_pos (by rw [heq]; exact hLeafMem)]
      exact congrFun (hchoose_eq (hLeafOf heap) hLeaf (by rw [heq]; exact hLeafMem) hLeafMem heq) heap
    dsimp only [Execution.charge]
    have hc : 2 + (m * (28 + COMPRESSION_CYCLES) + (1 + ((m - 1) * (9 + COMPRESSION_CYCLES) + 1))) =
        cosetTreeCycleCount m := by
      unfold cosetTreeCycleCount
      have h37 : 37 * m - 5 = 2 + (m * 28 + (1 + ((m - 1) * 9 + 1))) := by omega
      have h2m : 2 * m - 1 = m + (m - 1) := by omega
      rw [h37, h2m]; ring
    have hq : 0 + (m + (m - 1)) = cosetTreeCallCount m := by unfold cosetTreeCallCount; omega
    exact congrArg pure (congr (congr (congrArg (Execution.mk .unfinished) hfin_eq.symm) hc) hq)

/-! ## Step 4: Deterministic Realization Link to `CanopyVCRSpec.cosetNode` -/

private theorem simulateQ_world_compress {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (x : BitVec COMPRESSION_INPUT_LENGTH) :
    simulateQ impl (World.query (.inr (.inl x))) = pure (compress x) := by
  rw [simulateQ_spec_query, hcomp]

/-- Under any `World` implementation answering compression queries with `compress` (no side
effects on `pure`), `cosetLeafOracle` fills `heap[n + x] = combine compress (code x) (code (x + n))`. -/
theorem cosetLeafOracle_simulate {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (code : Nat → Digest) (n : Nat) :
    ∀ (count start : Nat) (heap0 : Nat → Digest),
      ∃ heap : Nat → Digest,
        (∀ x, start ≤ x → x < start + count → heap (n + x) = combine compress (code x) (code (x + n))) ∧
        (∀ idx, idx < n + start ∨ n + start + count ≤ idx → heap idx = heap0 idx) ∧
        simulateQ impl (cosetLeafOracle code n start count heap0) = pure heap := by
  intro count
  induction count with
  | zero =>
    intro start heap0
    refine ⟨heap0, fun _ h1 h2 => by omega, fun _ _ => rfl, by simp [cosetLeafOracle]⟩
  | succ c ih =>
    intro start heap0
    let d := combine compress (code start) (code (start + n))
    let heap1 := fun idx => if idx = n + start then d else heap0 idx
    rcases ih (start + 1) heap1 with ⟨heap, hfill, hpres, hsim⟩
    refine ⟨heap, ?_, ?_, ?_⟩
    · intro x hx1 hx2
      by_cases hxs : x = start
      · rw [hxs]
        rw [hpres (n + start) (by omega)]
        simp [heap1, d]
      · exact hfill x (by omega) (by omega)
    · intro idx hidx
      rw [hpres idx (by omega)]
      have hne : idx ≠ n + start := by omega
      simp [heap1, hne]
    · dsimp only [cosetLeafOracle]
      rw [simulateQ_bind, simulateQ_spec_query]
      have hq : impl (.inr (.inl (code (start + n) ++ code start))) = pure d := hcomp _
      rw [hq]
      exact (LawfulMonad.pure_bind d _).trans hsim

/-- Under any `World` implementation answering compression queries with `compress`,
`cosetIntOracle` fills `heap[u] = combine compress (heap[2*u]) (heap[2*u + 1])` from `top` down to `1`. -/
theorem cosetIntOracle_simulate {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x)) :
    ∀ (top : Nat) (heap0 : Nat → Digest),
      ∃ heap : Nat → Digest,
        (∀ u, 1 ≤ u → u ≤ top → heap u = combine compress (heap (2 * u)) (heap (2 * u + 1))) ∧
        (∀ idx, top < idx → heap idx = heap0 idx) ∧
        simulateQ impl (cosetIntOracle top heap0) = pure heap := by
  intro top
  induction top with
  | zero =>
    intro heap0
    refine ⟨heap0, fun _ h1 h2 => by omega, fun _ _ => rfl, by simp [cosetIntOracle]⟩
  | succ u ih =>
    intro heap0
    let d := combine compress (heap0 (2 * (u + 1))) (heap0 (2 * (u + 1) + 1))
    let heap1 := fun idx => if idx = u + 1 then d else heap0 idx
    rcases ih heap1 with ⟨heap, hfill, hpres, hsim⟩
    refine ⟨heap, ?_, ?_, ?_⟩
    · intro v hv1 hv2
      by_cases hvu : v = u + 1
      · rw [hvu]
        rw [hpres (u + 1) (by omega), hpres (2 * (u + 1)) (by omega), hpres (2 * (u + 1) + 1) (by omega)]
        have hne1 : 2 * (u + 1) ≠ u + 1 := by omega
        have hne2 : 2 * (u + 1) ≠ u := by omega
        simp [heap1, d, hne1, hne2]
      · exact hfill v hv1 (by omega)
    · intro idx hidx
      rw [hpres idx (by omega)]
      have hne : idx ≠ u + 1 := by omega
      simp [heap1, hne]
    · dsimp only [cosetIntOracle]
      rw [simulateQ_bind, simulateQ_spec_query]
      have hq : impl (.inr (.inl (heap0 (2 * (u + 1) + 1) ++ heap0 (2 * (u + 1))))) = pure d := hcomp _
      rw [hq]
      exact (LawfulMonad.pure_bind d _).trans hsim

/-- For any BaseFold level `j < 4` and codeword `c : Fin (bfCodeLen j) → GF256`,
simulating `cosetTreeOracle` against `compress` yields a heap agreeing with
`CanopyVCRSpec.cosetNode compress j hj c` on every slot `1 ≤ u < 2 * bfCodeLen (j + 1)`
(and in particular `heap 1 = cosetTreeRoot compress j hj c`). -/
theorem cosetTreeOracle_eq_cosetNode {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (j : Nat) (hj : j < 4) (c : Fin (bfCodeLen j) → GF256)
    (code : Nat → Digest)
    (hcode : ∀ i (hi : i < bfCodeLen j), code i = gfToDigest (c ⟨i, hi⟩)) :
    let n := bfCodeLen (j + 1)
    ∃ heap : Nat → Digest,
      (∀ u, 1 ≤ u → u < 2 * n → heap u = cosetNode compress j hj c u) ∧
      simulateQ impl (cosetTreeOracle code n) = pure heap := by
  dsimp only
  set n := bfCodeLen (j + 1)
  have h2n : bfCodeLen j = 2 * n := bfCodeLen_succ j hj
  have hnPos : 1 ≤ n := by
    have hp : 1 ≤ 2 ^ (4 - (j + 1)) := Nat.one_le_two_pow
    change 1 ≤ 4 * 2 ^ (4 - (j + 1))
    omega
  rcases cosetLeafOracle_simulate impl compress hcomp code n n 0 (fun _ => 0) with
    ⟨hLeaf, hLeafFill, _, hLeafSim⟩
  rcases cosetIntOracle_simulate impl compress hcomp (n - 1) hLeaf with
    ⟨heap, hIntFill, hIntPres, hIntSim⟩
  refine ⟨heap, ?_, ?_⟩
  · suffices hdesc : ∀ k u, 2 * n - u = k → 1 ≤ u → u < 2 * n →
        heap u = cosetNode compress j hj c u by
      intro u hu1 hu2; exact hdesc (2 * n - u) u rfl hu1 hu2
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro u hk hu1 hu2
      obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
      rw [cosetNode]
      dsimp only
      by_cases hlt : u' + 1 < bfCodeLen (j + 1)
      · simp only [hlt, ↓reduceDIte]
        rw [hIntFill (u' + 1) (by omega) (by omega)]
        rw [ih (2 * n - 2 * (u' + 1)) (by omega) (2 * (u' + 1)) rfl (by omega) (by omega),
            ih (2 * n - (2 * (u' + 1) + 1)) (by omega) (2 * (u' + 1) + 1) rfl (by omega) (by omega)]
      · have hlt2 : u' + 1 < 2 * bfCodeLen (j + 1) := hu2
        simp only [hlt, ↓reduceDIte, hlt2]
        rw [hIntPres (u' + 1) (by omega)]
        have heq : n + (u' + 1 - n) = u' + 1 := by omega
        have hlf := hLeafFill (u' + 1 - n) (by omega) (by omega)
        rw [heq] at hlf
        rw [hlf, hcode (u' + 1 - n) (by omega), hcode (u' + 1 - n + n) (by omega)]
  · simp only [cosetTreeOracle, simulateQ_bind, hLeafSim, pure_bind, hIntSim]

end CommitGolfCandidate.VcrSubCoset
