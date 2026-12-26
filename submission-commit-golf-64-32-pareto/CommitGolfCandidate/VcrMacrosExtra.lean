import CommitGolfCandidate.VcrSubFull

/-! # Reusable Composite RV64IM Macro Lemmas (`halt`, `fsAbsorb`, `cmpDigestOrReject`, `copySibLoop`)

Shared between `OpeningExec.lean` and `CheckExec.lean` to keep both execution proofs modular
and fast to kernel-check. -/

namespace CommitGolfCandidate.VcrMacrosExtra

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices

private theorem getReg_setPC' (s : MachineState) (p : Word) (r : Reg) :
    (s.setPC p).getReg r = s.getReg r := rfl
private theorem getMem_setPC' (s : MachineState) (p a : Word) :
    (s.setPC p).getMem a = s.getMem a := rfl
private theorem setPC_pc' (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
private theorem getReg_setReg_eq' (s : MachineState) (r : Reg) (v : Word) (h : r ≠ .x0) :
    (s.setReg r v).getReg r = v := by simp [MachineState.getReg, MachineState.setReg, h]
private theorem getReg_setReg_ne' (s : MachineState) {r q : Reg} (v : Word) (h : q ≠ r) :
    (s.setReg r v).getReg q = s.getReg q := by
  by_cases h0 : q = .x0
  · subst h0; simp [MachineState.getReg, MachineState.setReg]
  · by_cases hr : r = .x0
    · subst hr; simp [MachineState.getReg, MachineState.setReg]
    · simp [MachineState.getReg, MachineState.setReg, h0, hr, h]
private theorem getMem_setReg' (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getMem a = s.getMem a := by
  by_cases hr : r = .x0 <;> simp [MachineState.getMem, MachineState.setReg, hr]
private theorem getReg_x0' (s : MachineState) : s.getReg .x0 = 0 := by simp [MachineState.getReg]
private theorem setPC_mem' (s : MachineState) (p : Word) : (s.setPC p).mem = s.mem := rfl
private theorem setReg_mem' (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).mem = s.mem := by
  by_cases hr : r = .x0 <;> simp [MachineState.setReg, hr]

private theorem readDigest_eq_of_words_eq (s : MachineState) (a b : Nat)
    (h : ∀ j < 4, s.getMem (BitVec.ofNat 64 (a + 8 * j)) = s.getMem (BitVec.ofNat 64 (b + 8 * j))) :
    readDigest s a = readDigest s b := by
  unfold readDigest
  have h0 := h 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at h0
  rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega)]

private theorem setDigestWords_getMem_out (s : MachineState) (dst : Nat) (d : Digest)
    (w : Word) (hout : w.toNat < dst ∨ dst + 32 ≤ w.toNat) (hdstB : dst + 32 ≤ MEMORY_BYTES) :
    (setDigestWords s dst d).getMem w = s.getMem w := by
  apply setDigestWords_getMem_outside
  intro j hj heq
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have htn : w.toNat = dst + 8 * j := by
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem execInstrBr_BNE_mem (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 imm)).mem = s.mem := by
  dsimp [execInstrBr]
  by_cases h : (s.getReg r1 != s.getReg r2) = true <;> simp [h, setPC_mem']

private theorem execInstrBr_BNE_getReg (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE r1 r2 imm)).getReg r = s.getReg r := by
  dsimp [execInstrBr]
  by_cases h : (s.getReg r1 != s.getReg r2) = true <;> simp [h, getReg_setPC']

private theorem execInstrBr_BNE_getMem (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (w : Word) :
    (execInstrBr s (.BNE r1 r2 imm)).getMem w = s.getMem w := by
  simp [MachineState.getMem, execInstrBr_BNE_mem]

private theorem execute_halt_fuel (image : Image) (s : MachineState) (allowCoins : Bool)
    (fuel : Nat) (hfetch : fetch image s = some (.base .ECALL)) (hx5 : s.getReg .x5 = 1) :
    execute image (1 + fuel) s allowCoins =
      pure ⟨if s.getReg .x10 = 0 then .success else .failure, s, 1, 0⟩ := by
  rw [show 1 + fuel = fuel + 1 from by omega]
  simp [execute, hfetch, hx5]

/-! ## 1. `halt` (`3` steps, `3` cycles, `0` oracle calls) -/

def haltInstrs (success : Bool) : List Instr :=
  [.ADDI .x5 .x0 1#12, .ADDI .x10 .x0 (if success then 0#12 else 1#12), .ECALL]

theorem execute_halt (image : Image) (baseIdx : Nat) (success : Bool)
    (s : MachineState) (fuel : Nat) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx (haltInstrs success))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx)) :
    ∃ s', s'.mem = s.mem ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x10 → s'.getReg r = s.getReg r) ∧
      execute image (3 + fuel) s allowCoins =
        pure ⟨if success then .success else .failure, s', 3, 0⟩ := by
  let pre : List Instr := [.ADDI .x5 .x0 1#12, .ADDI .x10 .x0 (if success then 0#12 else 1#12)]
  have hpreSlice : HasSlice image baseIdx pre := by
    have h := hasSlice_subslice hslice 0 2 (by simp [haltInstrs])
    simpa [pre, haltInstrs] using h
  have hpreLin : ∀ i ∈ pre, IsLinearOneCycle i = true := by
    intro i hi; simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  have hpreMem : ∀ k (hk : k < pre.length),
      memoryArgumentsValid ((pre.take k).foldl execInstrBr s) pre[k] = true := by
    intro k hk; simp only [pre, List.length_cons, List.length_nil] at hk
    interval_cases k <;> rfl
  have hpre := execute_linear_block image baseIdx pre s allowCoins hpreSlice hpc hpreLin hpreMem
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = pre.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show pre.length = 2 from rfl, ← hs1_def] at hpre
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 2)) := by
    simp only [hs1_def, pre, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, pre, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x5 → r ≠ .x10 → s1.getReg r = s.getReg r := by
    intro r h5 h10
    simp only [hs1_def, pre, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h5, h10, not_false_eq_true]
  have hs1_x5 : s1.getReg .x5 = 1 := by
    simp only [hs1_def, pre, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 1 (by omega), BitVec.zero_add]; rfl
  have hs1_x10 : s1.getReg .x10 = (if success then 0 else 1) := by
    cases success <;>
      simp only [hs1_def, pre, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true,
        signExtend12_ofNat_lt 0 (by omega), signExtend12_ofNat_lt 1 (by omega), BitVec.zero_add] <;> rfl
  have hecall : fetch image s1 = some (.base .ECALL) := by
    have hf := fetch_of_hasSlice hslice s1 2 (by simp [haltInstrs]) hs1_pc
    simpa [haltInstrs] using hf
  have hstep : execute image (1 + fuel) s1 allowCoins =
      pure ⟨if success then .success else .failure, s1, 1, 0⟩ := by
    rw [execute_halt_fuel image s1 allowCoins fuel hecall hs1_x5, hs1_x10]
    cases success <;> simp
  refine ⟨s1, hs1_mem, hs1_reg, ?_⟩
  rw [show 3 + fuel = 2 + (1 + fuel) from by omega, execute_compose_pure hpre, hstep]
  simp only [pure_bind, Execution.charge]

/-! ## 2. `fsAbsorb` (`30` steps, `29 + COMPRESSION_CYCLES` cycles, `1` oracle call) -/

def fsAbsorbInstrs (src : Reg) (srcOff : Nat) : List Instr :=
  copyDigestInstrs .x3 .x21 offTR 0 ++
  copyDigestInstrs src .x21 srcOff 32 ++
  compressScratchInstrs ++
  copyDigestInstrs .x21 .x3 0 offTR

theorem fsAbsorbInstrs_len (src : Reg) (srcOff : Nat) :
    (fsAbsorbInstrs src srcOff).length = 30 := by
  simp [fsAbsorbInstrs, copyDigestInstrs, compressScratchInstrs]

theorem execute_fsAbsorb (image : Image) (baseIdx : Nat)
    (src : Reg) (srcOff srcBase : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx (fsAbsorbInstrs src srcOff))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hsrc : s.getReg src = BitVec.ofNat 64 srcBase)
    (hsrcNe6 : src ≠ .x6)
    (hsrcOffLt : srcOff + 24 < 2048) (hsrcOffA : srcOff % 8 = 0)
    (hsrcA : (srcBase + srcOff) % 8 = 0) (hsrcB : srcBase + srcOff + 32 ≤ MEMORY_BYTES)
    (hsrcDisjComp : srcBase + srcOff + 32 ≤ scratchCompress ∨ scratchCompress + 64 ≤ srcBase + srcOff) :
    ∃ sOf : Digest → MachineState,
      (∀ ans,
        (sOf ans).pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 30)) ∧
        readDigest (sOf ans) (scratchState + offTR) = ans ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
          (sOf ans).getReg r = s.getReg r) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
          (sOf ans).getMem w = s.getMem w)) ∧
      execute image 30 s allowCoins =
        (do
          let ans ← World.query (.inr (.inl
            (readDigest s (srcBase + srcOff) ++ readDigest s (scratchState + offTR))))
          pure ⟨.unfinished, sOf ans, 29 + COMPRESSION_CYCLES, 1⟩) := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have hscC : scratchCompress = 256 := rfl
  have hscS : scratchState = 10240 := rfl
  have hoffTR : offTR = 192 := rfl
  have hsl1 : HasSlice image baseIdx (copyDigestInstrs .x3 .x21 offTR 0) := by
    have h := hasSlice_subslice hslice 0 8 (by rw [fsAbsorbInstrs_len]; omega)
    simpa [fsAbsorbInstrs, copyDigestInstrs] using h
  have hsl2 : HasSlice image (baseIdx + 8) (copyDigestInstrs src .x21 srcOff 32) := by
    have h := hasSlice_subslice hslice 8 8 (by rw [fsAbsorbInstrs_len]; omega)
    simpa [fsAbsorbInstrs, copyDigestInstrs] using h
  have hsl3 : HasSlice image (baseIdx + 16) compressScratchInstrs := by
    have h := hasSlice_subslice hslice 16 6 (by rw [fsAbsorbInstrs_len]; omega)
    simpa [fsAbsorbInstrs, copyDigestInstrs, compressScratchInstrs] using h
  have hsl4 : HasSlice image (baseIdx + 22) (copyDigestInstrs .x21 .x3 0 offTR) := by
    have h := hasSlice_subslice hslice 22 8 (by rw [fsAbsorbInstrs_len])
    simpa [fsAbsorbInstrs, copyDigestInstrs, compressScratchInstrs] using h
  -- Step 1: copy offTR(x3) -> 0(x21)
  have h1 := execute_copyDigest image baseIdx .x3 .x21 offTR 0 scratchState scratchCompress s allowCoins
    hsl1 hpc hx3 hx21 (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 =
      ((setDigestWords s (scratchCompress + 0) (readDigest s (scratchState + offTR))).setReg
        .x6 (digestWord (readDigest s (scratchState + offTR)) 3)).setPC
        (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8))) := ⟨_, rfl⟩
  rw [← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8)) := by rw [hs1_def]; rfl
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → s1.getReg r = s.getReg r := by
    intro r hr; rw [hs1_def, getReg_setPC', getReg_setReg_ne' _ _ hr, setDigestWords_getReg]
  have hs1_mem : ∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 32 ≤ w.toNat) →
      s1.getMem w = s.getMem w := by
    intro w hw; rw [hs1_def, getMem_setPC', getMem_setReg']
    exact setDigestWords_getMem_out s (scratchCompress + 0) _ w (by omega) (by omega)
  have hs1_d0 : readDigest s1 scratchCompress = readDigest s (scratchState + offTR) := by
    rw [hs1_def]
    have hm : ∀ j < 4, (((setDigestWords s (scratchCompress + 0) (readDigest s (scratchState + offTR))).setReg
        .x6 (digestWord (readDigest s (scratchState + offTR)) 3)).setPC
        (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8)))).getMem (BitVec.ofNat 64 (scratchCompress + 8 * j)) =
        (setDigestWords s (scratchCompress + 0) (readDigest s (scratchState + offTR))).getMem
          (BitVec.ofNat 64 (scratchCompress + 8 * j)) := fun j _ => by rw [getMem_setPC', getMem_setReg']
    rw [readDigest_congr _ _ scratchCompress hm]
    simpa [Nat.add_zero] using readDigest_setDigestWords_eq s (scratchCompress + 0)
      (readDigest s (scratchState + offTR)) (by omega)
  have hs1_src : readDigest s1 (srcBase + srcOff) = readDigest s (srcBase + srcOff) := by
    apply readDigest_congr; intro k hk
    apply hs1_mem
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  -- Step 2: copy srcOff(src) -> 32(x21)
  have h2 := execute_copyDigest image (baseIdx + 8) src .x21 srcOff 32 srcBase scratchCompress s1 allowCoins
    hsl2 hs1_pc (by rw [hs1_reg src hsrcNe6, hsrc]) (by rw [hs1_reg .x21 (by decide), hx21])
    hsrcNe6 (by decide) hsrcOffLt (by omega) hsrcA (by omega) hsrcOffA (by omega)
    hsrcB (by omega) (by rcases hsrcDisjComp with h | h; exact Or.inl (by omega); exact Or.inr (Or.inl (by omega)))
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 =
      ((setDigestWords s1 (scratchCompress + 32) (readDigest s1 (srcBase + srcOff))).setReg
        .x6 (digestWord (readDigest s1 (srcBase + srcOff)) 3)).setPC
        (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8 + 8))) := ⟨_, rfl⟩
  rw [← hs2_def] at h2
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 16)) := by
    rw [hs2_def, setPC_pc']
  have hs2_reg : ∀ r : Reg, r ≠ .x6 → s2.getReg r = s.getReg r := by
    intro r hr; rw [hs2_def, getReg_setPC', getReg_setReg_ne' _ _ hr, setDigestWords_getReg, hs1_reg r hr]
  have hs2_mem : ∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
      s2.getMem w = s.getMem w := by
    intro w hw; rw [hs2_def, getMem_setPC', getMem_setReg']
    rw [setDigestWords_getMem_out s1 (scratchCompress + 32) _ w (by omega) (by omega)]
    exact hs1_mem w (by omega)
  have hs2_d0 : readDigest s2 scratchCompress = readDigest s (scratchState + offTR) := by
    rw [← hs1_d0]; apply readDigest_congr; intro k hk
    rw [hs2_def, getMem_setPC', getMem_setReg']
    exact setDigestWords_getMem_out s1 (scratchCompress + 32) _ _
      (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)) (by omega)
  have hs2_d1 : readDigest s2 (scratchCompress + 32) = readDigest s (srcBase + srcOff) := by
    rw [← hs1_src, hs2_def]
    have hm : ∀ j < 4, (((setDigestWords s1 (scratchCompress + 32) (readDigest s1 (srcBase + srcOff))).setReg
        .x6 (digestWord (readDigest s1 (srcBase + srcOff)) 3)).setPC
        (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8 + 8)))).getMem
          (BitVec.ofNat 64 (scratchCompress + 32 + 8 * j)) =
        (setDigestWords s1 (scratchCompress + 32) (readDigest s1 (srcBase + srcOff))).getMem
          (BitVec.ofNat 64 (scratchCompress + 32 + 8 * j)) := fun j _ => by rw [getMem_setPC', getMem_setReg']
    rw [readDigest_congr _ _ (scratchCompress + 32) hm]
    exact readDigest_setDigestWords_eq s1 (scratchCompress + 32) (readDigest s1 (srcBase + srcOff)) (by omega)
  -- Step 3: compressScratch
  have h3 := execute_compressScratch image (baseIdx + 16) scratchCompress s2 allowCoins
    hsl3 hs2_pc (by rw [hs2_reg .x21 (by decide), hx21]) (by omega) (by omega)
  rw [hs2_d0, hs2_d1] at h3
  -- Step 4: for each `ans`, copy 0(x21) -> offTR(x3)
  let s3Of : Digest → MachineState := fun ans => compressScratchNext s2 (baseIdx + 16) scratchCompress ans
  let s4Of : Digest → MachineState := fun ans =>
    ((setDigestWords (s3Of ans) (scratchState + offTR) (readDigest (s3Of ans) (scratchCompress + 0))).setReg
      .x6 (digestWord (readDigest (s3Of ans) (scratchCompress + 0)) 3)).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 22 + 8)))
  have h4 : ∀ ans, execute image 8 (s3Of ans) allowCoins = pure ⟨.unfinished, s4Of ans, 8, 0⟩ := by
    intro ans
    have hs3_pc : (s3Of ans).pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 22)) := by
      dsimp only [s3Of, compressScratchNext]; rw [setPC_pc']
    have hs3_x21 : (s3Of ans).getReg .x21 = BitVec.ofNat 64 scratchCompress := by
      dsimp only [s3Of, compressScratchNext]
      rw [getReg_setPC', getReg_setReg_ne' _ _ (by decide), getReg_setReg_ne' _ _ (by decide),
          getReg_setReg_ne' _ _ (by decide), getReg_setReg_ne' _ _ (by decide),
          getReg_setReg_ne' _ _ (by decide), setDigestWords_getReg, hs2_reg .x21 (by decide), hx21]
    have hs3_x3 : (s3Of ans).getReg .x3 = BitVec.ofNat 64 scratchState := by
      dsimp only [s3Of, compressScratchNext]
      rw [getReg_setPC', getReg_setReg_ne' _ _ (by decide), getReg_setReg_ne' _ _ (by decide),
          getReg_setReg_ne' _ _ (by decide), getReg_setReg_ne' _ _ (by decide),
          getReg_setReg_ne' _ _ (by decide), setDigestWords_getReg, hs2_reg .x3 (by decide), hx3]
    exact execute_copyDigest image (baseIdx + 22) .x21 .x3 0 offTR scratchCompress scratchState
      (s3Of ans) allowCoins hsl4 hs3_pc hs3_x21 hs3_x3 (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega))
  refine ⟨s4Of, fun ans => ?_, ?_⟩
  · have hs3_ans : readDigest (s3Of ans) (scratchCompress + 0) = ans := by
      simp only [Nat.add_zero]
      have hm : ∀ j < 4, (s3Of ans).getMem (BitVec.ofNat 64 (scratchCompress + 8 * j)) =
          (setDigestWords s2 scratchCompress ans).getMem (BitVec.ofNat 64 (scratchCompress + 8 * j)) := by
        intro j _; dsimp only [s3Of, compressScratchNext]
        rw [getMem_setPC', getMem_setReg', getMem_setReg', getMem_setReg', getMem_setReg', getMem_setReg']
      rw [readDigest_congr _ _ scratchCompress hm]
      exact readDigest_setDigestWords_eq s2 scratchCompress ans (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [s4Of]; rw [setPC_pc']
    · have hm : ∀ j < 4, (s4Of ans).getMem (BitVec.ofNat 64 (scratchState + offTR + 8 * j)) =
          (setDigestWords (s3Of ans) (scratchState + offTR)
            (readDigest (s3Of ans) (scratchCompress + 0))).getMem
            (BitVec.ofNat 64 (scratchState + offTR + 8 * j)) := by
        intro j _; dsimp only [s4Of]; rw [getMem_setPC', getMem_setReg']
      rw [readDigest_congr _ _ (scratchState + offTR) hm,
          readDigest_setDigestWords_eq _ _ _ (by omega), hs3_ans]
    · intro r h5 h6 h10 h11 h12 h13
      dsimp only [s4Of, s3Of, compressScratchNext]
      rw [getReg_setPC', getReg_setReg_ne' _ _ h6, setDigestWords_getReg,
          getReg_setPC', getReg_setReg_ne' _ _ h13, getReg_setReg_ne' _ _ h12,
          getReg_setReg_ne' _ _ h11, getReg_setReg_ne' _ _ h10, getReg_setReg_ne' _ _ h5,
          setDigestWords_getReg, hs2_reg r h6]
    · intro w hw1 hw2
      dsimp only [s4Of, s3Of, compressScratchNext]
      rw [getMem_setPC', getMem_setReg',
          setDigestWords_getMem_out _ (scratchState + offTR) _ w hw2 (by omega),
          getMem_setPC', getMem_setReg', getMem_setReg', getMem_setReg', getMem_setReg', getMem_setReg',
          setDigestWords_getMem_out _ scratchCompress _ w (by omega) (by omega)]
      exact hs2_mem w hw1
  · have h30 : (30 : Nat) = 8 + (8 + (6 + 8)) := rfl
    have h3_unf : ∀ r ∈ support (execute image 6 s2 allowCoins), r.exit = .unfinished := by
      intro r hr; rw [h3] at hr
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨_, _, rfl⟩; rfl
    rw [h30, execute_compose_pure h1, execute_compose_pure h2, execute_compose_bind h3_unf, h3]
    simp only [bind_assoc, pure_bind]
    apply congrArg (fun k =>
      (World.query (.inr (.inl (readDigest s (srcBase + srcOff) ++ readDigest s (scratchState + offTR)))) :
        OracleComp World Digest) >>= k)
    funext ans
    rw [h4 ans, pure_bind]
    simp only [Execution.charge]
    have hcy : 8 + (8 + (5 + COMPRESSION_CYCLES + 8)) = 29 + COMPRESSION_CYCLES := by omega
    rw [hcy]

/-! ## 3. `cmpDigestOrReject` (`≤ 12` steps, `≤ 12` cycles, `0` oracle calls) -/

def cmpWordInstrs (a b : Reg) (aOff bOff : Nat) (bneImm : BitVec 13) : List Instr :=
  [.LD .x6 a (BitVec.ofNat 12 aOff), .LD .x7 b (BitVec.ofNat 12 bOff), .BNE .x6 .x7 bneImm]

private theorem execute_cmpWord (image : Image) (baseIdx rejectIdx : Nat)
    (a b : Reg) (aOff bOff aBase bBase : Nat) (bneImm : BitVec 13)
    (s : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx (cmpWordInstrs a b aOff bOff bneImm))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (ha : s.getReg a = BitVec.ofNat 64 aBase)
    (hb : s.getReg b = BitVec.ofNat 64 bBase)
    (haNe6 : a ≠ .x6) (hbNe6 : b ≠ .x6) (hbNe7 : b ≠ .x7)
    (haOffLt : aOff < 2048) (hbOffLt : bOff < 2048)
    (haA : (aBase + aOff) % 8 = 0) (hbA : (bBase + bOff) % 8 = 0)
    (haOffA : aOff % 8 = 0) (hbOffA : bOff % 8 = 0)
    (haB : aBase + aOff + 8 ≤ MEMORY_BYTES) (hbB : bBase + bOff + 8 ≤ MEMORY_BYTES)
    (hbr : BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 2)) + signExtend13 bneImm =
           BitVec.ofNat 64 (0x1000 + 4 * rejectIdx)) :
    ∃ s',
      s'.mem = s.mem ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s'.getReg r = s.getReg r) ∧
      (s'.pc = if s.getMem (BitVec.ofNat 64 (aBase + aOff)) = s.getMem (BitVec.ofNat 64 (bBase + bOff))
               then BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3))
               else BitVec.ofNat 64 (0x1000 + 4 * rejectIdx)) ∧
      execute image 3 s allowCoins = pure ⟨.unfinished, s', 3, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  let pre : List Instr := [.LD .x6 a (BitVec.ofNat 12 aOff), .LD .x7 b (BitVec.ofNat 12 bOff)]
  have hpreSlice : HasSlice image baseIdx pre := by
    have h := hasSlice_subslice hslice 0 2 (by simp [cmpWordInstrs])
    simpa [pre, cmpWordInstrs] using h
  have hpreLin : ∀ i ∈ pre, IsLinearOneCycle i = true := by
    intro i hi; simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  have hpreMem : ∀ k (hk : k < pre.length),
      memoryArgumentsValid ((pre.take k).foldl execInstrBr s) pre[k] = true := by
    intro k hk; simp only [pre, List.length_cons, List.length_nil] at hk
    interval_cases k
    · simp only [List.take, List.foldl, List.getElem_cons_zero, pre, memoryArgumentsValid, memAccess, ha]
      exact ld_sd_memValid aBase aOff (by omega) haOffA haOffLt haB
    · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero, pre,
        memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hbNe6, hb]
      exact ld_sd_memValid bBase bOff (by omega) hbOffA hbOffLt hbB
  have hpre := execute_linear_block image baseIdx pre s allowCoins hpreSlice hpc hpreLin hpreMem
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = pre.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show pre.length = 2 from rfl, ← hs1_def] at hpre
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 2)) := by
    simp only [hs1_def, pre, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, pre, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s1.getReg r = s.getReg r := by
    intro r h6 h7
    simp only [hs1_def, pre, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h6, h7, not_false_eq_true]
  have hs1_x6 : s1.getReg .x6 = s.getMem (BitVec.ofNat 64 (aBase + aOff)) := by
    simp only [hs1_def, pre, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true, ha,
      signExtend12_ofNat_lt aOff haOffLt, add_ofNat_eq]
  have hs1_x7 : s1.getReg .x7 = s.getMem (BitVec.ofNat 64 (bBase + bOff)) := by
    simp only [hs1_def, pre, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hbNe6,
      getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true, getMem_setPC', getMem_setReg',
      hb, signExtend12_ofNat_lt bOff hbOffLt, add_ofNat_eq]
  have hbne : fetch image s1 = some (.base (.BNE .x6 .x7 bneImm)) := by
    have hf := fetch_of_hasSlice hslice s1 2 (by simp [cmpWordInstrs]) hs1_pc
    simpa [cmpWordInstrs] using hf
  have hstep := execute_step_base image s1 allowCoins (.BNE .x6 .x7 bneImm) hbne rfl rfl
  refine ⟨execInstrBr s1 (.BNE .x6 .x7 bneImm), ?_, ?_, ?_, ?_⟩
  · rw [execInstrBr_BNE_mem, hs1_mem]
  · intro r h6 h7; rw [execInstrBr_BNE_getReg, hs1_reg r h6 h7]
  · simp only [execInstrBr, hs1_x6, hs1_x7, hs1_pc, bne_iff_ne, ne_eq]
    by_cases heq : s.getMem (BitVec.ofNat 64 (aBase + aOff)) = s.getMem (BitVec.ofNat 64 (bBase + bOff))
    · simp [heq]
    · simp [heq, hbr]
  · rw [show (3 : Nat) = 2 + 1 from rfl, execute_compose_pure hpre, hstep]
    simp [Execution.charge, instructionCycles]

def cmpDigestInstrs (a b : Reg) (aOff bOff : Nat) (imms : Fin 4 → BitVec 13) : List Instr :=
  cmpWordInstrs a b aOff bOff (imms 0) ++
  cmpWordInstrs a b (aOff + 8) (bOff + 8) (imms 1) ++
  cmpWordInstrs a b (aOff + 16) (bOff + 16) (imms 2) ++
  cmpWordInstrs a b (aOff + 24) (bOff + 24) (imms 3)

theorem cmpDigestInstrs_len (a b : Reg) (aOff bOff : Nat) (imms : Fin 4 → BitVec 13) :
    (cmpDigestInstrs a b aOff bOff imms).length = 12 := by
  simp [cmpDigestInstrs, cmpWordInstrs]

/-- Execute `cmpDigestOrReject` followed by `halt false` at `rejectIdx`:
- If the two digests are equal, advances 12 steps (12 cycles, 0 calls) to `baseIdx + 12`.
- If the two digests differ, halts with `.failure` within `≤ 15` steps (`≤ 15` cycles, 0 calls). -/
theorem execute_cmpDigestOrReject (image : Image) (baseIdx rejectIdx : Nat)
    (a b : Reg) (aOff bOff aBase bBase : Nat) (imms : Fin 4 → BitVec 13)
    (s : MachineState) (fuel : Nat) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx (cmpDigestInstrs a b aOff bOff imms))
    (hrej : HasSlice image rejectIdx (haltInstrs false))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (ha : s.getReg a = BitVec.ofNat 64 aBase) (hb : s.getReg b = BitVec.ofNat 64 bBase)
    (haNe6 : a ≠ .x6) (haNe7 : a ≠ .x7) (hbNe6 : b ≠ .x6) (hbNe7 : b ≠ .x7)
    (haOffLt : aOff + 24 < 2048) (hbOffLt : bOff + 24 < 2048)
    (haA : (aBase + aOff) % 8 = 0) (hbA : (bBase + bOff) % 8 = 0)
    (haOffA : aOff % 8 = 0) (hbOffA : bOff % 8 = 0)
    (haB : aBase + aOff + 32 ≤ MEMORY_BYTES) (hbB : bBase + bOff + 32 ≤ MEMORY_BYTES)
    (hbr : ∀ k : Fin 4,
      BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * k.val + 2)) + signExtend13 (imms k) =
        BitVec.ofNat 64 (0x1000 + 4 * rejectIdx)) :
    (readDigest s (aBase + aOff) = readDigest s (bBase + bOff) →
      ∃ s', s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 12)) ∧
        s'.mem = s.mem ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s'.getReg r = s.getReg r) ∧
        execute image 12 s allowCoins = pure ⟨.unfinished, s', 12, 0⟩) ∧
    (readDigest s (aBase + aOff) ≠ readDigest s (bBase + bOff) →
      ∃ s' cy, cy ≤ 15 ∧
        execute image (15 + fuel) s allowCoins = pure ⟨.failure, s', cy, 0⟩) := by
  have hw : ∀ k : Fin 4, ∀ sk : MachineState,
      sk.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * k.val)) →
      sk.mem = s.mem →
      (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → sk.getReg r = s.getReg r) →
      ∃ sk', sk'.mem = s.mem ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → sk'.getReg r = s.getReg r) ∧
        (sk'.pc = if s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * k.val))) =
                     s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * k.val)))
                  then BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * k.val + 3))
                  else BitVec.ofNat 64 (0x1000 + 4 * rejectIdx)) ∧
        execute image 3 sk allowCoins = pure ⟨.unfinished, sk', 3, 0⟩ := by
    intro k sk hpk hmk hrk
    have hsl : HasSlice image (baseIdx + 3 * k.val)
        (cmpWordInstrs a b (aOff + 8 * k.val) (bOff + 8 * k.val) (imms k)) := by
      have h := hasSlice_subslice hslice (3 * k.val) 3 (by rw [cmpDigestInstrs_len]; omega)
      fin_cases k <;> simpa [cmpDigestInstrs, cmpWordInstrs] using h
    rcases execute_cmpWord image (baseIdx + 3 * k.val) rejectIdx a b (aOff + 8 * k.val) (bOff + 8 * k.val)
      aBase bBase (imms k) sk allowCoins hsl hpk
      (by rw [hrk a haNe6 haNe7, ha]) (by rw [hrk b hbNe6 hbNe7, hb])
      haNe6 hbNe6 hbNe7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (hbr k) with ⟨sk', hm', hr', hpc', hex'⟩
    refine ⟨sk', hm'.trans hmk, fun r h6 h7 => (hr' r h6 h7).trans (hrk r h6 h7), ?_, hex'⟩
    have hgm : ∀ w, sk.getMem w = s.getMem w := fun w => by simp [MachineState.getMem, hmk]
    rw [hgm, hgm] at hpc'
    exact hpc'
  rcases hw 0 s (by simpa using hpc) rfl (fun _ _ _ => rfl) with ⟨s1, hm1, hr1, hpc1, hex1⟩
  change s1.pc = if s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * 0))) =
      s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * 0))) then
    BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * 0 + 3))
    else BitVec.ofNat 64 (0x1000 + 4 * rejectIdx) at hpc1
  have hwd_eq : ∀ (heq : readDigest s (aBase + aOff) = readDigest s (bBase + bOff)) (k : Nat) (hk : k < 4),
      s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * k))) =
      s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * k))) := by
    intro heq k hk
    have h1 := digestWord_readDigest s (aBase + aOff) k hk
    have h2 := digestWord_readDigest s (bBase + bOff) k hk
    rw [show aBase + (aOff + 8 * k) = aBase + aOff + 8 * k by omega,
        show bBase + (bOff + 8 * k) = bBase + bOff + 8 * k by omega, ← h1, ← h2, heq]
  constructor
  · intro heq
    have h0 := hwd_eq heq 0 (by omega)
    have h1w := hwd_eq heq 1 (by omega)
    have h2w := hwd_eq heq 2 (by omega)
    have h3w := hwd_eq heq 3 (by omega)
    simp only [h0, ↓reduceIte] at hpc1
    rcases hw 1 s1 hpc1 hm1 hr1 with ⟨s2, hm2, hr2, hpc2, hex2⟩
    change s2.pc = if s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * 1))) =
        s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * 1))) then
      BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * 1 + 3))
      else BitVec.ofNat 64 (0x1000 + 4 * rejectIdx) at hpc2
    simp only [h1w, ↓reduceIte] at hpc2
    rcases hw 2 s2 hpc2 hm2 hr2 with ⟨s3, hm3, hr3, hpc3, hex3⟩
    change s3.pc = if s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * 2))) =
        s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * 2))) then
      BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * 2 + 3))
      else BitVec.ofNat 64 (0x1000 + 4 * rejectIdx) at hpc3
    simp only [h2w, ↓reduceIte] at hpc3
    rcases hw 3 s3 hpc3 hm3 hr3 with ⟨s4, hm4, hr4, hpc4, hex4⟩
    change s4.pc = if s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * 3))) =
        s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * 3))) then
      BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * 3 + 3))
      else BitVec.ofNat 64 (0x1000 + 4 * rejectIdx) at hpc4
    simp only [h3w, ↓reduceIte] at hpc4
    refine ⟨s4, hpc4, hm4, hr4, ?_⟩
    rw [show (12 : Nat) = 3 + (3 + (3 + 3)) from rfl,
        execute_compose_pure hex1, execute_compose_pure hex2, execute_compose_pure hex3, hex4]
    simp [Execution.charge]
  · intro hne
    by_cases h0 : s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * 0))) =
                  s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * 0)))
    · simp only [h0, ↓reduceIte] at hpc1
      rcases hw 1 s1 hpc1 hm1 hr1 with ⟨s2, hm2, hr2, hpc2, hex2⟩
      change s2.pc = if s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * 1))) =
          s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * 1))) then
        BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * 1 + 3))
        else BitVec.ofNat 64 (0x1000 + 4 * rejectIdx) at hpc2
      by_cases h1w : s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * 1))) =
                     s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * 1)))
      · simp only [h1w, ↓reduceIte] at hpc2
        rcases hw 2 s2 hpc2 hm2 hr2 with ⟨s3, hm3, hr3, hpc3, hex3⟩
        change s3.pc = if s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * 2))) =
            s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * 2))) then
          BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * 2 + 3))
          else BitVec.ofNat 64 (0x1000 + 4 * rejectIdx) at hpc3
        by_cases h2w : s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * 2))) =
                       s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * 2)))
        · simp only [h2w, ↓reduceIte] at hpc3
          rcases hw 3 s3 hpc3 hm3 hr3 with ⟨s4, hm4, hr4, hpc4, hex4⟩
          change s4.pc = if s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * 3))) =
              s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * 3))) then
            BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * 3 + 3))
            else BitVec.ofNat 64 (0x1000 + 4 * rejectIdx) at hpc4
          have h3w : s.getMem (BitVec.ofNat 64 (aBase + (aOff + 8 * 3))) ≠
                     s.getMem (BitVec.ofNat 64 (bBase + (bOff + 8 * 3))) := by
            intro h3eq
            apply hne
            apply readDigest_eq_of_words_eq
            intro j hj
            rw [show aBase + aOff + 8 * j = aBase + (aOff + 8 * j) by omega,
                show bBase + bOff + 8 * j = bBase + (bOff + 8 * j) by omega]
            interval_cases j <;> assumption
          simp only [h3w, ↓reduceIte] at hpc4
          rcases execute_halt image rejectIdx false s4 fuel allowCoins hrej hpc4 with ⟨sf, _, _, hexf⟩
          refine ⟨sf, 15, by omega, ?_⟩
          rw [show 15 + fuel = 3 + (3 + (3 + (3 + (3 + fuel)))) from by omega,
              execute_compose_pure hex1, execute_compose_pure hex2, execute_compose_pure hex3,
              execute_compose_pure hex4, hexf]
          simp [Execution.charge]
        · simp only [h2w, ↓reduceIte] at hpc3
          rcases execute_halt image rejectIdx false s3 (3 + fuel) allowCoins hrej hpc3 with ⟨sf, _, _, hexf⟩
          refine ⟨sf, 12, by omega, ?_⟩
          rw [show 15 + fuel = 3 + (3 + (3 + (3 + (3 + fuel)))) from by omega,
              execute_compose_pure hex1, execute_compose_pure hex2, execute_compose_pure hex3, hexf]
          simp [Execution.charge]
      · simp only [h1w, ↓reduceIte] at hpc2
        rcases execute_halt image rejectIdx false s2 (6 + fuel) allowCoins hrej hpc2 with ⟨sf, _, _, hexf⟩
        refine ⟨sf, 9, by omega, ?_⟩
        rw [show 15 + fuel = 3 + (3 + (3 + (6 + fuel))) from by omega,
            execute_compose_pure hex1, execute_compose_pure hex2, hexf]
        simp [Execution.charge]
    · simp only [h0, ↓reduceIte] at hpc1
      rcases execute_halt image rejectIdx false s1 (9 + fuel) allowCoins hrej hpc1 with ⟨sf, _, _, hexf⟩
      refine ⟨sf, 6, by omega, ?_⟩
      rw [show 15 + fuel = 3 + (3 + (9 + fuel)) from by omega,
          execute_compose_pure hex1, hexf]
      simp [Execution.charge]

/-! ## 4. `copySibLoop` (`15 * count` steps, `15 * count` cycles, `0` oracle calls) -/

/-- Decoded instruction list of the 15-instruction sibling-copy loop used at all 4 BaseFold
query levels (`om1-s0..s3`, with `treeReg=x14, tmpReg=x6, ptrReg=x22`) and at `open-path`
(with `treeReg=x9, tmpReg=x7, ptrReg=x23`). -/
def copySibLoopInstrs (treeReg tmpReg ptrReg : Reg) : List Instr :=
  [.XORI tmpReg .x20 1#12, .SLLI tmpReg tmpReg 5#6, .ADD ptrReg treeReg tmpReg] ++
  copyDigestInstrs ptrReg .x25 0 0 ++
  [.ADDI .x25 .x25 32#12, .SRLI .x20 .x20 1#6, .ADDI .x28 .x28 0xfff#12,
   .BNE .x28 .x0 0x1fc8#13]

theorem copySibLoopInstrs_len (treeReg tmpReg ptrReg : Reg) :
    (copySibLoopInstrs treeReg tmpReg ptrReg).length = 15 := by
  simp [copySibLoopInstrs, copyDigestInstrs]

private theorem se13_sibBack : signExtend13 0x1fc8#13 = -BitVec.ofNat 64 (4 * 14) := by decide
private theorem se12_neg1' : signExtend12 0xfff#12 = -1#64 := by decide

private theorem pc_sub_56 (n : Nat) :
    BitVec.ofNat 64 (0x1000 + 4 * (n + 14)) + (-BitVec.ofNat 64 (4 * 14)) =
      BitVec.ofNat 64 (0x1000 + 4 * n) := by
  have h : BitVec.ofNat 64 (0x1000 + 4 * (n + 14)) =
      BitVec.ofNat 64 (0x1000 + 4 * n) + BitVec.ofNat 64 (4 * 14) := by
    rw [← BitVec.ofNat_add, show 0x1000 + 4 * (n + 14) = 0x1000 + 4 * n + 4 * 14 by omega]
  rw [h, add_neg_cancel_right]

private theorem xor_one_lt (n : Nat) (hn : n < 2 ^ 30) : (n ^^^ 1) < 2 ^ 64 := by
  have h1 : (n ^^^ 1) < 2 ^ 30 := Nat.xor_lt_two_pow hn (by decide)
  omega

private theorem bv_xor_one (n : Nat) (_hn : n < 2 ^ 30) :
    BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_xor]

private theorem bv_shl_5 (n : Nat) :
    BitVec.ofNat 64 n <<< 5 = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_comm 32 n, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem bv_ushr_1 (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem execute_copySibStep (image : Image) (baseIdx : Nat)
    (treeReg tmpReg ptrReg : Reg) (treeBase proofCur node rem : Nat)
    (s : MachineState) (allowCoins : Bool)
    (hslice : HasSlice image baseIdx (copySibLoopInstrs treeReg tmpReg ptrReg))
    (htreeNe : treeReg ≠ .x0 ∧ treeReg ≠ .x6 ∧ treeReg ≠ .x20 ∧ treeReg ≠ .x25 ∧ treeReg ≠ .x28 ∧
               treeReg ≠ tmpReg ∧ treeReg ≠ ptrReg)
    (htmpNe : tmpReg ≠ .x0 ∧ tmpReg ≠ .x20 ∧ tmpReg ≠ .x25 ∧ tmpReg ≠ .x28 ∧ tmpReg ≠ ptrReg)
    (hptrNe : ptrReg ≠ .x0 ∧ ptrReg ≠ .x6 ∧ ptrReg ≠ .x20 ∧ ptrReg ≠ .x25 ∧ ptrReg ≠ .x28)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (htree : s.getReg treeReg = BitVec.ofNat 64 treeBase)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 node)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 proofCur)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (rem + 1))
    (hrem : rem + 1 < 2 ^ 64)
    (hnode : node < 2 ^ 30)
    (htreeA : treeBase % 8 = 0) (hproofA : proofCur % 8 = 0)
    (htreeB : treeBase + 32 * (node ^^^ 1) + 32 ≤ MEMORY_BYTES)
    (hproofB : proofCur + 32 ≤ MEMORY_BYTES)
    (hdisj : treeBase + 32 * (node ^^^ 1) + 32 ≤ proofCur ∨ proofCur + 32 ≤ treeBase + 32 * (node ^^^ 1)) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if rem = 0 then baseIdx + 15 else baseIdx)) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (node / 2) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (proofCur + 32) ∧
      s'.getReg .x28 = BitVec.ofNat 64 rem ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ tmpReg → r ≠ ptrReg → r ≠ .x20 → r ≠ .x25 → r ≠ .x28 →
        s'.getReg r = s.getReg r) ∧
      readDigest s' proofCur = readDigest s (treeBase + 32 * (node ^^^ 1)) ∧
      (∀ w : Word, (w.toNat < proofCur ∨ proofCur + 32 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      execute image 15 s allowCoins = pure ⟨.unfinished, s', 15, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  let pre : List Instr := [.XORI tmpReg .x20 1#12, .SLLI tmpReg tmpReg 5#6, .ADD ptrReg treeReg tmpReg]
  let post : List Instr := [.ADDI .x25 .x25 32#12, .SRLI .x20 .x20 1#6, .ADDI .x28 .x28 0xfff#12]
  have hslPre : HasSlice image baseIdx pre := by
    have h := hasSlice_subslice hslice 0 3 (by rw [copySibLoopInstrs_len]; omega)
    simpa [copySibLoopInstrs, pre] using h
  have hslCopy : HasSlice image (baseIdx + 3) (copyDigestInstrs ptrReg .x25 0 0) := by
    have h := hasSlice_subslice hslice 3 8 (by rw [copySibLoopInstrs_len]; omega)
    simpa [copySibLoopInstrs, copyDigestInstrs] using h
  have hslPost : HasSlice image (baseIdx + 11) post := by
    have h := hasSlice_subslice hslice 11 3 (by rw [copySibLoopInstrs_len]; omega)
    simpa [copySibLoopInstrs, copyDigestInstrs, post] using h
  have hpreLin : ∀ i ∈ pre, IsLinearOneCycle i = true := by
    intro i hi; simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  have hpreMem : ∀ k (hk : k < pre.length),
      memoryArgumentsValid ((pre.take k).foldl execInstrBr s) pre[k] = true := by
    intro k hk; simp only [pre, List.length_cons, List.length_nil] at hk
    interval_cases k <;> rfl
  have h1 := execute_linear_block image baseIdx pre s allowCoins hslPre hpc hpreLin hpreMem
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = pre.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show pre.length = 3 from rfl, ← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3)) := by
    simp only [hs1_def, pre, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, pre, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ tmpReg → r ≠ ptrReg → s1.getReg r = s.getReg r := by
    intro r h1n h2n
    simp only [hs1_def, pre, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h1n, h2n, not_false_eq_true]
  have hs1_ptr : s1.getReg ptrReg = BitVec.ofNat 64 (treeBase + 32 * (node ^^^ 1)) := by
    simp only [hs1_def, pre, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, htmpNe.1, hptrNe.1, htreeNe.2.2.2.2.2.1, not_false_eq_true,
      htree, hx20, signExtend12_ofNat_lt 1 (by omega)]
    rw [show BitVec.ofNat 64 1 = 1#64 from rfl, bv_xor_one node hnode,
        show (5#6 : BitVec 6).toNat = 5 from rfl, bv_shl_5 (node ^^^ 1), add_ofNat_eq]
  have h2 := execute_copyDigest image (baseIdx + 3) ptrReg .x25 0 0
    (treeBase + 32 * (node ^^^ 1)) proofCur s1 allowCoins hslCopy hs1_pc hs1_ptr
    (by rw [hs1_reg .x25 htmpNe.2.2.1.symm hptrNe.2.2.2.1.symm, hx25])
    hptrNe.2.1 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (Or.inl (by omega)))
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 =
      ((setDigestWords s1 (proofCur + 0) (readDigest s1 (treeBase + 32 * (node ^^^ 1) + 0))).setReg
        .x6 (digestWord (readDigest s1 (treeBase + 32 * (node ^^^ 1) + 0)) 3)).setPC
        (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 + 8))) := ⟨_, rfl⟩
  rw [← hs2_def] at h2
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 11)) := by
    rw [hs2_def, setPC_pc']
  have hs2_reg : ∀ r : Reg, r ≠ .x6 → r ≠ tmpReg → r ≠ ptrReg → s2.getReg r = s.getReg r := by
    intro r h6 ht hp
    rw [hs2_def, getReg_setPC', getReg_setReg_ne' _ _ h6, setDigestWords_getReg, hs1_reg r ht hp]
  have hs2_out : readDigest s2 proofCur = readDigest s (treeBase + 32 * (node ^^^ 1)) := by
    have hm : ∀ j < 4, s2.getMem (BitVec.ofNat 64 (proofCur + 8 * j)) =
        (setDigestWords s1 (proofCur + 0) (readDigest s1 (treeBase + 32 * (node ^^^ 1) + 0))).getMem
          (BitVec.ofNat 64 (proofCur + 8 * j)) := by
      intro j _; rw [hs2_def, getMem_setPC', getMem_setReg']
    rw [readDigest_congr _ _ proofCur hm]
    have h1r := readDigest_setDigestWords_eq s1 proofCur
      (readDigest s1 (treeBase + 32 * (node ^^^ 1) + 0)) (by omega)
    have h2r : readDigest s1 (treeBase + 32 * (node ^^^ 1) + 0) = readDigest s (treeBase + 32 * (node ^^^ 1)) := by
      rw [Nat.add_zero]
      exact readDigest_congr s1 s _ (fun k _ => by simp [MachineState.getMem, hs1_mem])
    rw [Nat.add_zero, h1r, h2r]
  have hs2_mem : ∀ w : Word, (w.toNat < proofCur ∨ proofCur + 32 ≤ w.toNat) → s2.getMem w = s.getMem w := by
    intro w hw; rw [hs2_def, getMem_setPC', getMem_setReg']
    rw [setDigestWords_getMem_out s1 (proofCur + 0) _ w (by omega) (by omega)]
    simp [MachineState.getMem, hs1_mem]
  have hpostLin : ∀ i ∈ post, IsLinearOneCycle i = true := by
    intro i hi; simp only [post, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  have hpostMem : ∀ k (hk : k < post.length),
      memoryArgumentsValid ((post.take k).foldl execInstrBr s2) post[k] = true := by
    intro k hk; simp only [post, List.length_cons, List.length_nil] at hk
    interval_cases k <;> rfl
  have h3 := execute_linear_block image (baseIdx + 11) post s2 allowCoins hslPost hs2_pc hpostLin hpostMem
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = post.foldl execInstrBr s2 := ⟨_, rfl⟩
  rw [show post.length = 3 from rfl, ← hs3_def] at h3
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 14)) := by
    simp only [hs3_def, post, List.foldl, execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  have hs3_mem : s3.mem = s2.mem := by
    simp only [hs3_def, post, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs3_x20 : s3.getReg .x20 = BitVec.ofNat 64 (node / 2) := by
    simp only [hs3_def, post, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
      hs2_reg .x20 (by decide) htmpNe.2.1.symm hptrNe.2.2.1.symm, hx20]
    exact bv_ushr_1 node (by omega)
  have hs3_x25 : s3.getReg .x25 = BitVec.ofNat 64 (proofCur + 32) := by
    simp only [hs3_def, post, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
      hs2_reg .x25 (by decide) htmpNe.2.2.1.symm hptrNe.2.2.2.1.symm, hx25,
      signExtend12_ofNat_lt 32 (by omega), add_ofNat_eq]
  have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 rem := by
    have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs2_reg .x28 (by decide) htmpNe.2.2.2.1.symm hptrNe.2.2.2.2.symm, hx28]
    simp only [hs3_def, post, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs2_28, se12_neg1']
    rw [← sub_eq_add_neg, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hbne : fetch image s3 = some (.base (.BNE .x28 .x0 0x1fc8#13)) := by
    have hf := fetch_of_hasSlice hslice s3 14 (by rw [copySibLoopInstrs_len]; omega) hs3_pc
    simpa [copySibLoopInstrs, copyDigestInstrs] using hf
  have h4 := execute_step_base image s3 allowCoins (.BNE .x28 .x0 0x1fc8#13) hbne rfl rfl
  refine ⟨execInstrBr s3 (.BNE .x28 .x0 0x1fc8#13), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [execInstrBr, hs3_x28, getReg_x0', hs3_pc, bne_iff_ne, ne_eq]
    by_cases hr0 : rem = 0
    · subst hr0; simp [pc_add_four]
    · have hne0 : ¬(BitVec.ofNat 64 rem = 0) := by
        intro h; have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (show rem < 2 ^ 64 by omega)] at this; omega
      simp only [hne0, hr0, not_false_eq_true, ↓reduceIte, setPC_pc', se13_sibBack, pc_sub_56]
  · rw [execInstrBr_BNE_getReg, hs3_x20]
  · rw [execInstrBr_BNE_getReg, hs3_x25]
  · rw [execInstrBr_BNE_getReg, hs3_x28]
  · intro r h6 ht hp h20 h25 h28
    rw [execInstrBr_BNE_getReg]
    simp only [hs3_def, post, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h20, h25, h28, not_false_eq_true, hs2_reg r h6 ht hp]
  · rw [← hs2_out]
    exact readDigest_congr _ s2 _ (fun k _ => by
      rw [execInstrBr_BNE_getMem]; simp [MachineState.getMem, hs3_mem])
  · intro w hw
    rw [execInstrBr_BNE_getMem]; simp only [MachineState.getMem, hs3_mem]
    exact hs2_mem w hw
  · rw [show (15 : Nat) = 3 + (8 + (3 + 1)) from rfl,
        execute_compose_pure h1, execute_compose_pure h2, execute_compose_pure h3, h4]
    simp [Execution.charge, instructionCycles]

/-- Execute `count ≥ 1` iterations of `copySibLoop`, emitting `count` Merkle sibling digests
`tree[(node >>> k) ^^^ 1]` at `proofBase + 32 * k` (`15 * count` steps & cycles, `0` calls). -/
theorem execute_copySibLoop (image : Image) (baseIdx : Nat)
    (treeReg tmpReg ptrReg : Reg) (treeBase : Nat)
    (htreeNe : treeReg ≠ .x0 ∧ treeReg ≠ .x6 ∧ treeReg ≠ .x20 ∧ treeReg ≠ .x25 ∧ treeReg ≠ .x28 ∧
               treeReg ≠ tmpReg ∧ treeReg ≠ ptrReg)
    (htmpNe : tmpReg ≠ .x0 ∧ tmpReg ≠ .x20 ∧ tmpReg ≠ .x25 ∧ tmpReg ≠ .x28 ∧ tmpReg ≠ ptrReg)
    (hptrNe : ptrReg ≠ .x0 ∧ ptrReg ≠ .x6 ∧ ptrReg ≠ .x20 ∧ ptrReg ≠ .x25 ∧ ptrReg ≠ .x28)
    (hslice : HasSlice image baseIdx (copySibLoopInstrs treeReg tmpReg ptrReg))
    (htreeA : treeBase % 8 = 0) :
    ∀ (count : Nat) (hpos : 0 < count) (proofCur node : Nat) (s : MachineState) (allowCoins : Bool),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx) →
      s.getReg treeReg = BitVec.ofNat 64 treeBase →
      s.getReg .x20 = BitVec.ofNat 64 node →
      s.getReg .x25 = BitVec.ofNat 64 proofCur →
      s.getReg .x28 = BitVec.ofNat 64 count →
      count < 2 ^ 64 →
      node < 2 ^ 30 →
      proofCur % 8 = 0 →
      proofCur + 32 * count ≤ MEMORY_BYTES →
      (∀ k < count, treeBase + 32 * ((node / 2 ^ k) ^^^ 1) + 32 ≤ MEMORY_BYTES ∧
        (treeBase + 32 * ((node / 2 ^ k) ^^^ 1) + 32 ≤ proofCur ∨
         proofCur + 32 * count ≤ treeBase + 32 * ((node / 2 ^ k) ^^^ 1))) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 15)) ∧
        s'.getReg .x20 = BitVec.ofNat 64 (node / 2 ^ count) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (proofCur + 32 * count) ∧
        s'.getReg .x28 = 0#64 ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ tmpReg → r ≠ ptrReg → r ≠ .x20 → r ≠ .x25 → r ≠ .x28 →
          s'.getReg r = s.getReg r) ∧
        (∀ k < count, readDigest s' (proofCur + 32 * k) =
          readDigest s (treeBase + 32 * ((node / 2 ^ k) ^^^ 1))) ∧
        (∀ w : Word, (w.toNat < proofCur ∨ proofCur + 32 * count ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
        execute image (15 * count) s allowCoins = pure ⟨.unfinished, s', 15 * count, 0⟩ := by
  intro count
  induction count with
  | zero => intro hpos; omega
  | succ c ih =>
    intro _ proofCur node s allowCoins hpc htree hx20 hx25 hx28 hcnt hnode hproofA hproofB htreeD
    have h0 := htreeD 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    rcases execute_copySibStep image baseIdx treeReg tmpReg ptrReg treeBase proofCur node c s allowCoins
      hslice htreeNe htmpNe hptrNe hpc htree hx20 hx25 hx28 hcnt hnode htreeA hproofA h0.1 (by omega)
      (by rcases h0.2 with h | h; exact Or.inl h; exact Or.inr (by omega)) with
      ⟨s1, hs1_pc, hs1_x20, hs1_x25, hs1_x28, hs1_reg, hs1_d0, hs1_mem, hs1_ex⟩
    cases c with
    | zero =>
      simp only [↓reduceIte] at hs1_pc
      refine ⟨s1, hs1_pc, ?_, ?_, hs1_x28, hs1_reg, ?_, ?_, ?_⟩
      · rw [pow_one]; exact hs1_x20
      · rw [Nat.mul_one]; exact hs1_x25
      · intro k hk
        cases k with
        | zero => rw [Nat.mul_zero, Nat.add_zero, pow_zero, Nat.div_one]; exact hs1_d0
        | succ _ => omega
      · rw [Nat.mul_one]; exact hs1_mem
      · rw [Nat.mul_one]; exact hs1_ex
    | succ c' =>
      have hne0 : c' + 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hs1_pc
      rcases ih (by omega) (proofCur + 32) (node / 2) s1 allowCoins hs1_pc
        (by rw [hs1_reg treeReg htreeNe.2.1 htreeNe.2.2.2.2.2.1 htreeNe.2.2.2.2.2.2
                htreeNe.2.2.1 htreeNe.2.2.2.1 htreeNe.2.2.2.2.1, htree])
        hs1_x20 hs1_x25 hs1_x28 (by omega) (by omega) (by omega) (by omega)
        (fun k hk => by
          have hk' := htreeD (k + 1) (by omega)
          have hdiv : node / 2 / 2 ^ k = node / 2 ^ (k + 1) := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ']
          rw [hdiv]
          refine ⟨hk'.1, ?_⟩
          rcases hk'.2 with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)) with
        ⟨s2, hs2_pc, hs2_x20, hs2_x25, hs2_x28, hs2_reg, hs2_ds, hs2_mem, hs2_ex⟩
      refine ⟨s2, hs2_pc, ?_, ?_, hs2_x28, ?_, ?_, ?_, ?_⟩
      · rw [hs2_x20, Nat.div_div_eq_div_mul, ← pow_succ']
      · rw [hs2_x25]; congr 1; omega
      · intro r h6 ht hp h20 h25 h28
        rw [hs2_reg r h6 ht hp h20 h25 h28, hs1_reg r h6 ht hp h20 h25 h28]
      · intro k hk
        cases k with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero, pow_zero, Nat.div_one]
          rw [readDigest_congr s2 s1 proofCur (fun j hj => hs2_mem _ (Or.inl (by
                have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))), hs1_d0]
        | succ k' =>
          have hk' := hs2_ds k' (by omega)
          have hdiv : node / 2 / 2 ^ k' = node / 2 ^ (k' + 1) := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ']
          rw [show proofCur + 32 * (k' + 1) = proofCur + 32 + 32 * k' by omega, hk', hdiv]
          have hd := htreeD (k' + 1) (by omega)
          exact readDigest_congr s1 s _ (fun j hj => hs1_mem _ (by
            have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rcases hd.2 with h | h <;> omega))
      · intro w hw
        rw [hs2_mem w (by omega), hs1_mem w (by omega)]
      · rw [show 15 * (c' + 1 + 1) = 15 + 15 * (c' + 1) from by omega,
            execute_compose_pure hs1_ex, hs2_ex]
        simp only [pure_bind, Execution.charge, Nat.add_zero]

end CommitGolfCandidate.VcrMacrosExtra
