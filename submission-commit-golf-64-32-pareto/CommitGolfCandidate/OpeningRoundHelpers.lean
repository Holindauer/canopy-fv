import CommitGolfCandidate.OpeningChunks
import CommitGolfCandidate.Rv64Helpers
import CommitGolfCandidate.CanopySumcheck

/-! # Reusable Round / Emit / Fiat–Shamir Helpers for `openingCode` and `checkCode`

Provides opaque-state postcondition wrappers so downstream phase proofs stay short,
fast to elaborate, and well under 4 GB RSS:
- `execute_xorDigest_post`: 16-step `xorDigest` with opaque `s'`
- `execute_zeroDigest_post`: 4-step zeroing of a 32-byte digest at `x3 + off`
- `execute_emitDigest_post`: 9-step emit (`copyDigest src x25 srcOff 0` + `x25 += 32`)
- `execute_fsAbsorb_post`: 30-step Fiat–Shamir absorb `tr := compress(tr, src[srcOff])`
- `scSum0Prefix` / `scSum2Prefix`: prefix sums matching `scCoeff0` / `scCoeff2`. -/

namespace CommitGolfCandidate.OpeningRoundHelpers

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.CanopySumcheck
open CommitGolfCandidate.CanopyVCRSpec CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.Rv64Helpers

/-- Opaque-state wrapper around `execute_xorDigest` (16 steps/cycles, 0 oracle calls). -/
theorem execute_xorDigest_post (image : Image) (baseIdx : Nat)
    (a b out : Reg) (aOff bOff outOff aBase bBase outBase : Nat)
    (s : MachineState)
    (hslice : HasSlice image baseIdx (xorDigestInstrs a b out aOff bOff outOff))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (haReg : s.getReg a = BitVec.ofNat 64 aBase)
    (hbReg : s.getReg b = BitVec.ofNat 64 bBase)
    (hoReg : s.getReg out = BitVec.ofNat 64 outBase)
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
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 16)) ∧
      readDigest s' (outBase + outOff) =
        readDigest s (aBase + aOff) ^^^ readDigest s (bBase + bOff) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < outBase + outOff ∨ outBase + outOff + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute image 16 s false = pure ⟨.unfinished, s', 16, 0⟩ := by
  have h := execute_xorDigest image baseIdx a b out aOff bOff outOff aBase bBase outBase s false
    hslice hpc haReg hbReg hoReg haNe6 haNe7 hbNe6 hbNe7 hoNe6 hoNe7
    haOffLt hbOffLt hoOffLt haA hbA hoA haOffA hbOffA hoOffA haB hbB hoB hsepA hsepB
  set d := readDigest s (aBase + aOff) ^^^ readDigest s (bBase + bOff)
  set s' := MachineState.setPC
    (MachineState.setReg
      (MachineState.setReg (setDigestWords s (outBase + outOff) d) .x6 (digestWord d 3))
      .x7 (digestWord (readDigest s (bBase + bOff)) 3))
    (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 16)))
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  refine ⟨s', ?_, ?_, ?_, ?_, h⟩
  · simp only [s', setPC_pc']
  · have hEq : readDigest s' (outBase + outOff) =
        readDigest (setDigestWords s (outBase + outOff) d) (outBase + outOff) :=
      readDigest_congr _ _ _ (fun _ _ => by simp only [s', getMem_setPC', getMem_setReg'])
    rw [hEq, readDigest_setDigestWords_eq s (outBase + outOff) d (by omega)]
  · intro r h6 h7
    simp only [s', getReg_setPC', getReg_setReg_ne' _ _ h7, getReg_setReg_ne' _ _ h6,
      setDigestWords_getReg]
  · intro w hw
    simp only [s', getMem_setPC', getMem_setReg']
    exact setDigestWords_getMem_out' s (outBase + outOff) d w hw hoB

/-- Instruction list zeroing a 32-byte digest at `x3 + off`. -/
def zeroDigestInstrs (off : Nat) : List Instr :=
  [.SD .x3 .x0 (BitVec.ofNat 12 off),
   .SD .x3 .x0 (BitVec.ofNat 12 (off + 8)),
   .SD .x3 .x0 (BitVec.ofNat 12 (off + 16)),
   .SD .x3 .x0 (BitVec.ofNat 12 (off + 24))]

/-- Execute `zeroDigestInstrs off` at `x3 = scratchState` (4 steps/cycles, 0 oracle calls). -/
theorem execute_zeroDigest_post (image : Image) (baseIdx off : Nat) (s : MachineState)
    (hslice : HasSlice image baseIdx (zeroDigestInstrs off))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hoffLt : off + 24 < 2048) (hoffA : off % 8 = 0) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 4)) ∧
      readDigest s' (scratchState + off) = (0 : GF256).bits ∧
      (∀ r : Reg, s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < scratchState + off ∨ scratchState + off + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute image 4 s false = pure ⟨.unfinished, s', 4, 0⟩ := by
  have h1 := execute_linear_block image baseIdx (zeroDigestInstrs off) s false hslice hpc
    (by intro i hi; simp only [zeroDigestInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [zeroDigestInstrs, List.length_cons, List.length_nil] at hk
        have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, zeroDigestInstrs,
            memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt off (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState off (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            zeroDigestInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setMem', hx3, signExtend12_ofNat_lt (off + 8) (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState (off + 8) (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            zeroDigestInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setMem', hx3, signExtend12_ofNat_lt (off + 16) (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState (off + 16) (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            zeroDigestInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setMem', hx3, signExtend12_ofNat_lt (off + 24) (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState (off + 24) (by unfold scratchState; omega)
            (by unfold scratchState; omega) (by unfold scratchState; omega))
  obtain ⟨s', hs'_def⟩ : ∃ s', s' = (zeroDigestInstrs off).foldl execInstrBr s := ⟨_, rfl⟩
  rw [show (zeroDigestInstrs off).length = 4 from rfl, ← hs'_def] at h1
  have hne_a : ∀ a b : Nat, a ≠ b → a < 2 ^ 64 → b < 2 ^ 64 →
      BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
    intro a b hab ha hb h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact hab this
  refine ⟨s', ?_, ?_, ?_, ?_, h1⟩
  · simp only [hs'_def, zeroDigestInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  · have hw0 : s'.getMem (BitVec.ofNat 64 (scratchState + off)) = 0 := by
      have h03 := hne_a (scratchState + off) (scratchState + (off + 24)) (by omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      have h02 := hne_a (scratchState + off) (scratchState + (off + 16)) (by omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      have h01 := hne_a (scratchState + off) (scratchState + (off + 8)) (by omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      simp only [hs'_def, zeroDigestInstrs, List.foldl, execInstrBr, getMem_setPC',
        getReg_setPC', getReg_setMem', getReg_x0', hx3,
        signExtend12_ofNat_lt off (by omega), signExtend12_ofNat_lt (off + 8) (by omega),
        signExtend12_ofNat_lt (off + 16) (by omega), signExtend12_ofNat_lt (off + 24) (by omega),
        add_ofNat_eq, getMem_setMem_ne' _ _ h03, getMem_setMem_ne' _ _ h02,
        getMem_setMem_ne' _ _ h01, getMem_setMem_eq']; rfl
    have hw8 : s'.getMem (BitVec.ofNat 64 (scratchState + off + 8)) = 0 := by
      have h13 := hne_a (scratchState + (off + 8)) (scratchState + (off + 24)) (by omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      have h12 := hne_a (scratchState + (off + 8)) (scratchState + (off + 16)) (by omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      rw [show scratchState + off + 8 = scratchState + (off + 8) by omega]
      simp only [hs'_def, zeroDigestInstrs, List.foldl, execInstrBr, getMem_setPC',
        getReg_setPC', getReg_setMem', getReg_x0', hx3,
        signExtend12_ofNat_lt (off + 8) (by omega), signExtend12_ofNat_lt (off + 16) (by omega),
        signExtend12_ofNat_lt (off + 24) (by omega), add_ofNat_eq,
        getMem_setMem_ne' _ _ h13, getMem_setMem_ne' _ _ h12, getMem_setMem_eq']; rfl
    have hw16 : s'.getMem (BitVec.ofNat 64 (scratchState + off + 16)) = 0 := by
      have h23 := hne_a (scratchState + (off + 16)) (scratchState + (off + 24)) (by omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
      rw [show scratchState + off + 16 = scratchState + (off + 16) by omega]
      simp only [hs'_def, zeroDigestInstrs, List.foldl, execInstrBr, getMem_setPC',
        getReg_setPC', getReg_setMem', getReg_x0', hx3,
        signExtend12_ofNat_lt (off + 16) (by omega), signExtend12_ofNat_lt (off + 24) (by omega),
        add_ofNat_eq, getMem_setMem_ne' _ _ h23, getMem_setMem_eq']; rfl
    have hw24 : s'.getMem (BitVec.ofNat 64 (scratchState + off + 24)) = 0 := by
      rw [show scratchState + off + 24 = scratchState + (off + 24) by omega]
      simp only [hs'_def, zeroDigestInstrs, List.foldl, execInstrBr, getMem_setPC',
        getReg_setPC', getReg_setMem', getReg_x0', hx3,
        signExtend12_ofNat_lt (off + 24) (by omega), add_ofNat_eq, getMem_setMem_eq']; rfl
    unfold readDigest; rw [hw0, hw8, hw16, hw24, GF256.zero_eq]
    exact wordsToDigest_low64 0 (by omega)
  · intro r
    simp only [hs'_def, zeroDigestInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setMem']
  · intro w hw
    have hne : ∀ k < 4, w ≠ BitVec.ofNat 64 (scratchState + (off + 8 * k)) := by
      intro k hk heq; have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState; omega)] at htn; omega
    simp only [hs'_def, zeroDigestInstrs, List.foldl, execInstrBr, getMem_setPC',
      getReg_setPC', getReg_setMem', hx3,
      signExtend12_ofNat_lt off (by omega), signExtend12_ofNat_lt (off + 8) (by omega),
      signExtend12_ofNat_lt (off + 16) (by omega), signExtend12_ofNat_lt (off + 24) (by omega),
      add_ofNat_eq,
      getMem_setMem_ne' _ _ (hne 3 (by omega)), getMem_setMem_ne' _ _ (hne 2 (by omega)),
      getMem_setMem_ne' _ _ (hne 1 (by omega)),
      getMem_setMem_ne' _ _ (by simpa only [Nat.mul_zero, Nat.add_zero] using hne 0 (by omega))]

/-- Emit one 32-byte digest from `src + srcOff` to `x25` and advance `x25 += 32`
(9 steps/cycles, 0 oracle calls). -/
theorem execute_emitDigest_post (image : Image) (baseIdx : Nat)
    (src : Reg) (srcOff srcBase pPtr : Nat) (s : MachineState)
    (hcp : HasSlice image baseIdx (copyDigestInstrs src .x25 srcOff 0))
    (hinc : fetch image (MachineState.setPC s (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8)))) =
      some (.base (.ADDI .x25 .x25 0x020#12)))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hsrc : s.getReg src = BitVec.ofNat 64 srcBase)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hsrcNe6 : src ≠ .x6)
    (hsrcOffLt : srcOff + 24 < 2048) (hsrcOffA : srcOff % 8 = 0)
    (hsrcA : (srcBase + srcOff) % 8 = 0) (hpA : pPtr % 8 = 0)
    (hsrcB : srcBase + srcOff + 32 ≤ MEMORY_BYTES) (hpB : pPtr + 32 ≤ MEMORY_BYTES)
    (hsep : srcBase + srcOff + 32 ≤ pPtr ∨ pPtr + 32 ≤ srcBase + srcOff) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 9)) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) ∧
      readDigest s' pPtr = readDigest s (srcBase + srcOff) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x25 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < pPtr ∨ pPtr + 32 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      execute image 9 s false = pure ⟨.unfinished, s', 9, 0⟩ := by
  rcases execute_copyDigest_post image baseIdx src .x25 srcOff 0 srcBase pPtr s
    hcp hpc hsrc hx25 hsrcNe6 (by decide) hsrcOffLt (by omega) hsrcA (by omega) hsrcOffA (by omega)
    hsrcB (by omega) (by rcases hsep with h | h; exact Or.inl (by omega); exact Or.inr (Or.inl (by omega))) with
    ⟨s1, hs1_pc, hs1_dig, hs1_reg, hs1_mem, hs1_ex⟩
  simp only [Nat.add_zero] at hs1_dig hs1_mem
  have hf : fetch image s1 = some (.base (.ADDI .x25 .x25 0x020#12)) := by
    have hpc_eq : s1.pc = (MachineState.setPC s (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8)))).pc := by
      rw [hs1_pc, setPC_pc']
    unfold fetch at hinc ⊢; rw [hpc_eq]; exact hinc
  have h2 := execute_step_base image s1 false (.ADDI .x25 .x25 0x020#12) hf rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 (.ADDI .x25 .x25 0x020#12) := ⟨_, rfl⟩
  rw [← hs2_def] at h2
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs2_def]; simp only [execInstrBr, setPC_pc', hs1_pc, pc_add_four]
  · rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hs1_reg .x25 (by decide), hx25, signExtend12_ofNat_lt 0x020 (by omega), add_ofNat_eq]
  · rw [readDigest_congr s2 s1 _ (fun _ _ => by rw [hs2_def]; simp only [execInstrBr, getMem_setPC', getMem_setReg']),
        hs1_dig]
  · intro r h6 h25
    rw [hs2_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h25, hs1_reg r h6]
  · intro w hw
    rw [hs2_def]; simp only [execInstrBr, getMem_setPC', getMem_setReg', hs1_mem w hw]
  · rw [show (9 : Nat) = 8 + 1 from rfl, execute_compose_pure hs1_ex, h2]
    simp only [pure_bind, Execution.charge, instructionCycles, Nat.add_zero]

/-- Simulated Fiat–Shamir absorb wrapper around `VcrMacrosExtra.execute_fsAbsorb`:
`tr := combine compress tr (readDigest s (srcBase + srcOff))`
(30 steps, `29 + COMPRESSION_CYCLES` cycles, 1 compression oracle call). -/
theorem execute_fsAbsorb_sim {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (image : Image) (baseIdx : Nat)
    (src : Reg) (srcOff srcBase : Nat) (tr d : Digest) (s : MachineState)
    (hsl : HasSlice image baseIdx (VcrMacrosExtra.fsAbsorbInstrs src srcOff))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hsrc : s.getReg src = BitVec.ofNat 64 srcBase)
    (hsrcNe6 : src ≠ .x6)
    (hsrcOffLt : srcOff + 24 < 2048) (hsrcOffA : srcOff % 8 = 0)
    (hsrcA : (srcBase + srcOff) % 8 = 0) (hsrcB : srcBase + srcOff + 32 ≤ MEMORY_BYTES)
    (hsrcDisjC : srcBase + srcOff + 32 ≤ scratchCompress ∨ scratchCompress + 64 ≤ srcBase + srcOff)
    (htrM : readDigest s (scratchState + offTR) = tr)
    (hdM : readDigest s (srcBase + srcOff) = d) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 30)) ∧
      readDigest s' (scratchState + offTR) = combine compress tr d ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute image 30 s false) =
        pure ⟨.unfinished, s', 29 + COMPRESSION_CYCLES, 1⟩ := by
  rcases VcrMacrosExtra.execute_fsAbsorb image baseIdx src srcOff srcBase s false
    hsl hpc hx3 hx21 hsrc hsrcNe6 hsrcOffLt hsrcOffA hsrcA hsrcB hsrcDisjC with
    ⟨sOf, hsOf_post, hsOf_ex⟩
  let ans : Digest := combine compress tr d
  have hans : compress (readDigest s (srcBase + srcOff) ++ readDigest s (scratchState + offTR)) = ans := by
    rw [hdM, htrM]; rfl
  rcases hsOf_post ans with ⟨hpc', htr', hreg', hmem'⟩
  refine ⟨sOf ans, hpc', htr', hreg', hmem', ?_⟩
  rw [hsOf_ex, simulateQ_bind, simulateQ_spec_query,
      hcomp (readDigest s (srcBase + srcOff) ++ readDigest s (scratchState + offTR)),
      pure_bind, hans, simulateQ_pure]

/-! ## Prefix sums for Sumcheck Accumulators -/

/-- Prefix sum of `scCoeff0` over `0 ≤ i < k`. -/
noncomputable def scSum0Prefix (j : Nat) (hj : j < 4)
    (y W : Fin (bfMsgLen j) → GF256) (k : Nat) : GF256 :=
  ((List.finRange (bfMsgLen (j + 1))).take k).foldl
    (fun acc i => acc + splitHalfL hj y i * splitHalfL hj W i) 0

/-- Prefix sum of `scCoeff2` over `0 ≤ i < k`. -/
noncomputable def scSum2Prefix (j : Nat) (hj : j < 4)
    (y W : Fin (bfMsgLen j) → GF256) (k : Nat) : GF256 :=
  ((List.finRange (bfMsgLen (j + 1))).take k).foldl
    (fun acc i => acc + (splitHalfL hj y i + splitHalfR hj y i) * (splitHalfL hj W i + splitHalfR hj W i)) 0

theorem scSum0Prefix_zero (j : Nat) (hj : j < 4) (y W : Fin (bfMsgLen j) → GF256) :
    scSum0Prefix j hj y W 0 = 0 := rfl

theorem scSum2Prefix_zero (j : Nat) (hj : j < 4) (y W : Fin (bfMsgLen j) → GF256) :
    scSum2Prefix j hj y W 0 = 0 := rfl

theorem scSum0Prefix_succ (j : Nat) (hj : j < 4) (y W : Fin (bfMsgLen j) → GF256)
    (k : Nat) (hk : k < bfMsgLen (j + 1)) :
    scSum0Prefix j hj y W (k + 1) =
      scSum0Prefix j hj y W k + splitHalfL hj y ⟨k, hk⟩ * splitHalfL hj W ⟨k, hk⟩ := by
  unfold scSum0Prefix
  rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact hk), List.foldl_append]
  simp [List.getElem_finRange]

theorem scSum2Prefix_succ (j : Nat) (hj : j < 4) (y W : Fin (bfMsgLen j) → GF256)
    (k : Nat) (hk : k < bfMsgLen (j + 1)) :
    scSum2Prefix j hj y W (k + 1) =
      scSum2Prefix j hj y W k +
        (splitHalfL hj y ⟨k, hk⟩ + splitHalfR hj y ⟨k, hk⟩) *
        (splitHalfL hj W ⟨k, hk⟩ + splitHalfR hj W ⟨k, hk⟩) := by
  unfold scSum2Prefix
  rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact hk), List.foldl_append]
  simp [List.getElem_finRange]

private theorem foldl_add_eq_sum {α : Type} (l : List α) (f : α → GF256) (init : GF256) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

theorem scSum0Prefix_full (j : Nat) (hj : j < 4) (y W : Fin (bfMsgLen j) → GF256) :
    scSum0Prefix j hj y W (bfMsgLen (j + 1)) = scCoeff0 j hj y W := by
  unfold scSum0Prefix scCoeff0
  rw [List.take_of_length_le (by rw [List.length_finRange]), foldl_add_eq_sum, zero_add, Fin.sum_univ_def]

theorem scSum2Prefix_full (j : Nat) (hj : j < 4) (y W : Fin (bfMsgLen j) → GF256) :
    scSum2Prefix j hj y W (bfMsgLen (j + 1)) = scCoeff2 j hj y W := by
  unfold scSum2Prefix scCoeff2
  rw [List.take_of_length_le (by rw [List.length_finRange]), foldl_add_eq_sum, zero_add, Fin.sum_univ_def]

end CommitGolfCandidate.OpeningRoundHelpers
