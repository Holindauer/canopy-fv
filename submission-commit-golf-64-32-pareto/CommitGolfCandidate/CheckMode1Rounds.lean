import CommitGolfCandidate.CheckChunks
import CommitGolfCandidate.CheckSlices
import CommitGolfCandidate.OpeningRoundHelpers
import CommitGolfCandidate.CanopyVCRSpec
import CommitGolfCandidate.CanopySumcheck
import CommitGolfCandidate.CanopyProximity
import CommitGolfCandidate.VcrSubFull

/-! # RV64IM Execution Refinement for `checkCode` Mode 1 Sumcheck Rounds & Final Check (`263..488`)

Verifies instructions `263..488` of `submission.image .check`:
1. `execute_cm1Round_iter` (`263..471`): one round `j ∈ {0, 1, 2, 3}` of the Mode 1 sumcheck +
   BaseFold folding verifier:
   - Reads `c_{j,0}` from `x25` (`x25 += 32`), absorbs into `offTR` (1 oracle call).
   - Reads `c_{j,2}` from `x25` (`x25 += 32`), absorbs into `offTR` → `r_{j+1}` (1 oracle call),
     saves `r_{j+1}` at `scratchState + offR1 + 32*j`.
   - Evaluates `claim_{j+1} = scEval claim_j c_{j,0} c_{j,2} r_{j+1}` into `offClaim` using two
     `gfMulSub` calls and three `xorDigest`s.
   - Calls `foldVecSub` on `scratchW0` (`half = 2^(3-j)`) with `r_{j+1}` to fold `W_j` into `W_{j+1}`.
   - Reads `rt_{j+1}` (or `zeta'` at `j = 3`) from `x25` (`x25 += 32`) into
     `scratchState + offRT1 + 32*j`, absorbs into `offTR` (1 oracle call).
   - Halves `offSavedHalfMsg`, increments `offSavedRound`, branches back to `263` if `j < 3` or
     falls through to `472` if `j = 3`.
2. `execute_check_m1_rounds` (`263..488`): runs all 4 rounds (`j = 0, 1, 2, 3`, 12 oracle calls),
   computes `zeta' * bfFold4Msg W0 r1 r2 r3 r4` via `gfMulSub`, and compares against `claim4`:
   - If equal: sets `x20 := 0` and reaches `pc = 489` (`x25 = pfBase + 384`, 12 oracle calls).
   - If unequal: branches to `pc = 907` and halts with `.failure` (12 oracle calls). -/

namespace CommitGolfCandidate.CheckMode1Rounds

set_option maxRecDepth 2048

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.CheckSlices
open CommitGolfCandidate.CheckChunks CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.VcrSubBasic CommitGolfCandidate.VcrSubGfMul
open CommitGolfCandidate.VcrSubFull CommitGolfCandidate.OpeningRoundHelpers
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.CanopyProximity
open CommitGolfCandidate.CanopySumcheck CommitGolfCandidate.CanopyVCRSpec

/-! ## 0. Composition & Generic Block Helpers -/

private theorem word_ne_of_nat_ne (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    (BitVec.ofNat 64 a : Word) ≠ BitVec.ofNat 64 b := fun h => by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at ht
  exact hne ht

private theorem setMem_mem_eq (st : MachineState) (a v w : Word) :
    (MachineState.setMem st a v).mem w = if w = a then v else st.mem w := by
  show (MachineState.setMem st a v).getMem w = _
  by_cases h : w = a
  · subst h; rw [if_pos rfl, getMem_setMem_eq']
  · rw [if_neg h, getMem_setMem_ne' _ _ h]; rfl

private theorem hasSlice_append {img : Image} {base : Nat} {a b : List Instr}
    (ha : HasSlice img base a) (hb : HasSlice img (base + a.length) b) :
    HasSlice img base (a ++ b) := by
  refine ⟨by rw [List.length_append]; have := hb.1; omega, ha.2.1, fun k hk => ?_⟩
  rw [List.length_append] at hk
  by_cases hka : k < a.length
  · rw [List.getElem?_append_left hka]; exact ha.2.2 k hka
  · have hkb : k - a.length < b.length := by omega
    rw [List.getElem?_append_right (by omega),
        show base + k = (base + a.length) + (k - a.length) by omega]
    exact hb.2.2 (k - a.length) hkb

private theorem exec_comp_pure (prog : Image) (n1 n2 N c1 c2 C : Nat) (s0 s1 s2 : MachineState)
    (ex : Exit)
    (h1 : execute prog n1 s0 false = pure ⟨.unfinished, s1, c1, 0⟩)
    (h2 : execute prog n2 s1 false = pure ⟨ex, s2, c2, 0⟩)
    (hN : n1 + n2 = N) (hC : c1 + c2 = C) :
    execute prog N s0 false = pure ⟨ex, s2, C, 0⟩ := by
  subst hN; subst hC
  rw [execute_add, h1, pure_bind]
  change (execute prog n2 s1 false >>= fun e => pure (e.charge c1 0)) = _
  rw [h2, pure_bind]; rfl

private theorem sim_comp_sp {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (prog : Image) (n1 n2 N c1 c2 C q1 : Nat)
    (s0 s1 s2 : MachineState) (ex : Exit)
    (h1 : simulateQ impl (execute prog n1 s0 false) = pure ⟨.unfinished, s1, c1, q1⟩)
    (h2 : execute prog n2 s1 false = pure ⟨ex, s2, c2, 0⟩)
    (hN : n1 + n2 = N) (hC : c1 + c2 = C) :
    simulateQ impl (execute prog N s0 false) = pure ⟨ex, s2, C, q1⟩ := by
  subst hN; subst hC
  rw [sim_execute_compose impl prog n1 n2 s0 s1 c1 q1 h1, h2]
  simp only [simulateQ_pure, map_pure, Execution.charge, Nat.add_zero]

private theorem sim_comp_ps {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (prog : Image) (n1 n2 N c1 c2 C q2 : Nat)
    (s0 s1 s2 : MachineState) (ex : Exit)
    (h1 : execute prog n1 s0 false = pure ⟨.unfinished, s1, c1, 0⟩)
    (h2 : simulateQ impl (execute prog n2 s1 false) = pure ⟨ex, s2, c2, q2⟩)
    (hN : n1 + n2 = N) (hC : c1 + c2 = C) :
    simulateQ impl (execute prog N s0 false) = pure ⟨ex, s2, C, q2⟩ := by
  subst hN; subst hC
  have h1s : simulateQ impl (execute prog n1 s0 false) = pure ⟨.unfinished, s1, c1, 0⟩ := by
    rw [h1, simulateQ_pure]
  rw [sim_execute_compose impl prog n1 n2 s0 s1 c1 0 h1s, h2]
  simp only [map_pure, Execution.charge, Nat.zero_add]

private theorem sim_comp_ss {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (prog : Image) (n1 n2 N c1 c2 C q1 q2 Q : Nat)
    (s0 s1 s2 : MachineState) (ex : Exit)
    (h1 : simulateQ impl (execute prog n1 s0 false) = pure ⟨.unfinished, s1, c1, q1⟩)
    (h2 : simulateQ impl (execute prog n2 s1 false) = pure ⟨ex, s2, c2, q2⟩)
    (hN : n1 + n2 = N) (hC : c1 + c2 = C) (hQ : q1 + q2 = Q) :
    simulateQ impl (execute prog N s0 false) = pure ⟨ex, s2, C, Q⟩ := by
  subst hN; subst hC; subst hQ
  rw [sim_execute_compose impl prog n1 n2 s0 s1 c1 q1 h1, h2]
  simp only [map_pure, Execution.charge]

private theorem word_toNat_ofNat_lt (a : Nat) (h : a < 2 ^ 64) :
    (BitVec.ofNat 64 a : Word).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem scEval_horner (claim c0 c2 r : GF256) :
    c0 + ((claim + c2) + c2 * r) * r = scEval claim c0 c2 r := by
  unfold scEval; ring

/-- Read one 32-byte digest from `x25` into `dst + dstOff` and advance `x25 += 32`
(9 steps/cycles, 0 oracle calls). -/
private theorem execute_readDigest_post (baseIdx : Nat)
    (dst : Reg) (dstOff dstBase pPtr : Nat) (s : MachineState)
    (hcp : HasSlice (submission.image .check) baseIdx (copyDigestInstrs .x25 dst 0 dstOff))
    (hinc : fetch (submission.image .check)
      (MachineState.setPC s (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8)))) =
      some (.base (.ADDI .x25 .x25 0x020#12)))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hdst : s.getReg dst = BitVec.ofNat 64 dstBase)
    (hdstNe6 : dst ≠ .x6)
    (hdstOffLt : dstOff + 24 < 2048) (hdstOffA : dstOff % 8 = 0)
    (hpA : pPtr % 8 = 0) (hdstA : (dstBase + dstOff) % 8 = 0)
    (hpB : pPtr + 32 ≤ MEMORY_BYTES) (hdstB : dstBase + dstOff + 32 ≤ MEMORY_BYTES)
    (hsep : pPtr + 32 ≤ dstBase + dstOff ∨ dstBase + dstOff + 32 ≤ pPtr) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 9)) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) ∧
      readDigest s' (dstBase + dstOff) = readDigest s pPtr ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x25 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < dstBase + dstOff ∨ dstBase + dstOff + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .check) 9 s false = pure ⟨.unfinished, s', 9, 0⟩ := by
  rcases execute_copyDigest_post (submission.image .check) baseIdx .x25 dst 0 dstOff pPtr dstBase s
    hcp hpc hx25 hdst (by decide) hdstNe6 (by omega) hdstOffLt (by omega) hdstA (by omega) hdstOffA
    (by omega) hdstB (by rcases hsep with h | h; exact Or.inl (by omega); exact Or.inr (Or.inl (by omega))) with
    ⟨s1, hs1_pc, hs1_dig, hs1_reg, hs1_mem, hs1_ex⟩
  simp only [Nat.add_zero] at hs1_dig
  have hf : fetch (submission.image .check) s1 = some (.base (.ADDI .x25 .x25 0x020#12)) := by
    have hpc_eq : s1.pc = (MachineState.setPC s (BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 8)))).pc := by
      rw [hs1_pc, setPC_pc']
    unfold fetch at hinc ⊢; rw [hpc_eq]; exact hinc
  have h2 := execute_step_base (submission.image .check) s1 false (.ADDI .x25 .x25 0x020#12) hf rfl rfl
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
  · exact exec_comp_pure (submission.image .check) 8 1 9 8 1 9 s s1 s2 .unfinished hs1_ex h2 rfl rfl

/-- Instruction list computing `x22 := scratchState + baseOff + 32 * [scratchState + offSavedRound]`. -/
private def loadRoundAddrInstrs (baseOff : Nat) : List Instr :=
  [.LD .x6 .x3 0x320#12, .SLLI .x6 .x6 0x5#6,
   .ADDI .x6 .x6 (BitVec.ofNat 12 baseOff), .ADD .x22 .x3 .x6]

private theorem execute_loadRoundAddr (baseIdx baseOff j : Nat) (s : MachineState)
    (hsl : HasSlice (submission.image .check) baseIdx (loadRoundAddrInstrs baseOff))
    (hj : j < 4) (hbo : baseOff < 2048)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 4)) ∧
      s'.getReg .x22 = BitVec.ofNat 64 (scratchState + baseOff + 32 * j) ∧
      s'.mem = s.mem ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x22 → s'.getReg r = s.getReg r) ∧
      execute (submission.image .check) 4 s false = pure ⟨.unfinished, s', 4, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  have h4 := execute_linear_block (submission.image .check) baseIdx (loadRoundAddrInstrs baseOff) s false
    hsl hpc
    (by intro i hi; simp only [loadRoundAddrInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [loadRoundAddrInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, loadRoundAddrInstrs,
            memoryArgumentsValid, memAccess, hx3, signExtend12_ofNat_lt 0x320 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x320
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · rfl
        · rfl)
  obtain ⟨s', hs'_def⟩ : ∃ s', s' = (loadRoundAddrInstrs baseOff).foldl execInstrBr s := ⟨_, rfl⟩
  rw [show (loadRoundAddrInstrs baseOff).length = 4 from rfl, ← hs'_def] at h4
  refine ⟨s', ?_, ?_, ?_, ?_, h4⟩
  · simp only [hs'_def, loadRoundAddrInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  · have hld : s.getMem (BitVec.ofNat 64 (scratchState + 0x320)) = BitVec.ofNat 64 j := hround
    simp only [hs'_def, loadRoundAddrInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, signExtend12_ofNat_lt 0x320 (by omega), add_ofNat_eq, hld,
      bv_shl_k j 5 (by omega), show 2 ^ 5 = 32 from rfl,
      signExtend12_ofNat_lt baseOff hbo]
    rw [show scratchState + (j * 32 + baseOff) = scratchState + baseOff + 32 * j by omega]
  · simp only [hs'_def, loadRoundAddrInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  · intro r h6 h22
    simp only [hs'_def, loadRoundAddrInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h6, h22, not_false_eq_true]

/-- Execute a `JAL .x1 imm` at `jalIdx` targeting `gfMulSub` (`931`) and returning to `jalIdx + 1`
(`1 + gfMulStepCount` steps/cycles, 0 oracle calls). -/
private theorem execute_jal_check_gfMul (jalIdx aAddr bAddr outAddr : Nat) (imm : BitVec 21)
    (s : MachineState)
    (hf : fetch (submission.image .check) s = some (.base (.JAL .x1 imm)))
    (htgt : BitVec.ofNat 64 (0x1000 + 4 * jalIdx) + signExtend21 imm =
      BitVec.ofNat 64 (0x1000 + 4 * 931))
    (hjalLt : jalIdx < 1000)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * jalIdx))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 aAddr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 bAddr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outAddr)
    (haA : aAddr % 8 = 0) (haB : aAddr + 32 ≤ MEMORY_BYTES)
    (hbA : bAddr % 8 = 0) (hbB : bAddr + 32 ≤ MEMORY_BYTES)
    (hoA : outAddr % 8 = 0) (hoB : outAddr + 32 ≤ MEMORY_BYTES) :
    let a : GF256 := ⟨readDigest s aAddr⟩
    let b : GF256 := ⟨readDigest s bAddr⟩
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (jalIdx + 1)) ∧
      readDigest s' outAddr = (a * b).bits ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        r ≠ .x16 → r ≠ .x17 → r ≠ .x22 →
        r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < outAddr ∨ outAddr + 32 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      execute (submission.image .check) (1 + gfMulStepCount) s false =
        pure ⟨.unfinished, s', 1 + gfMulStepCount, 0⟩ := by
  intro a b
  have h1 := execute_step_base (submission.image .check) s false (.JAL .x1 imm) hf rfl rfl
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = execInstrBr s (.JAL .x1 imm) := ⟨_, rfl⟩
  rw [← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 931) := by
    rw [hs1_def]; simp only [execInstrBr, setPC_pc', hpc, htgt]
  have hs1_x1 : s1.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * (jalIdx + 1)) := by
    rw [hs1_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    rw [hs1_def]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x1 → s1.getReg r = s.getReg r := fun r h1 => by
    rw [hs1_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h1]
  rcases execute_gfMulSub (submission.image .check) 931 aAddr bAddr outAddr (jalIdx + 1) s1 false
    check_hasVcrLibFull.toBasic hs1_pc hs1_x1 (by omega)
    (by rw [hs1_reg .x10 (by decide), hx10])
    (by rw [hs1_reg .x11 (by decide), hx11])
    (by rw [hs1_reg .x12 (by decide), hx12]) haA haB hbA hbB hoA hoB with ⟨s2, hpost, hs2_ex⟩
  have ha_eq : (⟨readDigest s1 aAddr⟩ : GF256) = a :=
    congrArg GF256.mk (readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem]))
  have hb_eq : (⟨readDigest s1 bAddr⟩ : GF256) = b :=
    congrArg GF256.mk (readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem]))
  refine ⟨s2, hpost.pc_eq, ?_, ?_, ?_, ?_⟩
  · rw [hpost.digest_eq, ha_eq, hb_eq]
  · intro r h1 h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31
    rw [hpost.reg_pres r h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31, hs1_reg r h1]
  · intro w hw
    rw [hpost.mem_pres w hw]; simp only [MachineState.getMem, hs1_mem]
  · exact exec_comp_pure (submission.image .check) 1 gfMulStepCount (1 + gfMulStepCount)
      1 gfMulStepCount (1 + gfMulStepCount) s s1 s2 .unfinished h1 hs2_ex rfl rfl

/-! ## 1. Round Part 1 (`263..356`): Read `c0, c2`, Absorb → `r`, Save `r`, Compute `c2 * r` -/

private def cm1Mul1ArgsInstrs : List Instr :=
  [.ADDI .x10 .x3 0x460#12, .ADDI .x11 .x22 0x0#12, .ADDI .x12 .x3 0x1c0#12]

private theorem execute_cm1Round_part1 {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (j pPtr : Nat) (hj : j < 4)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 1152 ≤ pPtr) (hpHi : pPtr + 96 ≤ MEMORY_BYTES)
    (tr c0 c2 : Digest) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 263))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j)
    (htrM : readDigest s (scratchState + offTR) = tr)
    (hc0M : readDigest s pPtr = c0)
    (hc2M : readDigest s (pPtr + 32) = c2) :
    let r := combine compress (combine compress tr c0) c2
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 357) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 64) ∧
      readDigest s' (scratchState + offTR) = r ∧
      readDigest s' (scratchState + offR1 + 32 * j) = r ∧
      readDigest s' (scratchState + offTmpD) = c0 ∧
      readDigest s' (scratchState + offTmpE) = c2 ∧
      readDigest s' (scratchState + offTmpC) = (digestToGF c2 * digestToGF r).bits ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
        r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x22 → r ≠ .x25 →
        r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offR1 + 32 * j ∨ scratchState + offR1 + 32 * j + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpC ∨ scratchState + offTmpC + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpE ∨ scratchState + offTmpE + 32 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .check) (94 + gfMulStepCount) s false) =
        pure ⟨.unfinished, s', 92 + 2 * COMPRESSION_CYCLES + gfMulStepCount, 2⟩ := by
  intro r
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 263..271: read c0 -> scratchState + 0x1e0 (offTmpD), x25 += 32
  rcases execute_readDigest_post 263 .x3 0x1e0 scratchState pPtr s
    (check_slice_of_chunk hasSlice_chunkM1RoundA 0 (by decide) (by decide))
    (check_fetch_of_chunk hasSlice_chunkM1RoundA 8 _ _ (by decide) (by decide) (by simp [setPC_pc']))
    hpc hx25 hx3 (by decide) (by omega) (by omega) hpA (by unfold scratchState; omega)
    (by omega) (by rw [hMB]; unfold scratchState; omega) (Or.inr (by omega)) with
    ⟨s1, hs1_pc, hs1_x25, hs1_c0, hs1_reg, hs1_mem, hs1_ex⟩
  rw [hc0M] at hs1_c0
  -- 272..301: fsAbsorb offTR with offTmpD (c0)
  rcases execute_fsAbsorb_sim impl compress hcomp (submission.image .check) 272 .x3 0x1e0 scratchState
    tr c0 s1
    (check_slice_of_chunk hasSlice_chunkM1RoundA 9 (by decide) (by decide)) hs1_pc
    (by rw [hs1_reg .x3 (by decide) (by decide), hx3])
    (by rw [hs1_reg .x21 (by decide) (by decide), hx21])
    (by rw [hs1_reg .x3 (by decide) (by decide), hx3])
    (by decide) (by omega) (by omega) (by unfold scratchState; omega)
    (by rw [hMB]; unfold scratchState; omega) (Or.inr (by unfold scratchCompress scratchState; omega))
    (by rw [readDigest_congr s1 s _ (fun k hk => hs1_mem _ (by
          left; rw [word_toNat_ofNat_lt _ (by unfold scratchState offTR; omega)]; unfold offTR; omega)), htrM])
    hs1_c0 with
    ⟨s2, hs2_pc, hs2_tr, hs2_reg, hs2_mem, hs2_sim⟩
  -- 302..310: read c2 -> scratchState + 0x460 (offTmpE), x25 += 32
  rcases execute_readDigest_post 302 .x3 0x460 scratchState (pPtr + 32) s2
    (check_slice_of_chunk hasSlice_chunkM1RoundA 39 (by decide) (by decide))
    (check_fetch_of_chunk hasSlice_chunkM1RoundA 47 _ _ (by decide) (by decide) (by simp [setPC_pc']))
    hs2_pc
    (by rw [hs2_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_x25])
    (by rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x3 (by decide) (by decide), hx3])
    (by decide) (by omega) (by omega) (by omega) (by unfold scratchState; omega)
    (by omega) (by rw [hMB]; unfold scratchState; omega) (Or.inr (by omega)) with
    ⟨s3, hs3_pc, hs3_x25, hs3_c2, hs3_reg, hs3_mem, hs3_ex⟩
  have hs3_c2' : readDigest s3 (scratchState + 0x460) = c2 := by
    rw [hs3_c2, readDigest_congr s2 s _ (fun k hk => by
      have htn : (BitVec.ofNat 64 (pPtr + 32 + 8 * k) : Word).toNat = pPtr + 32 + 8 * k :=
        word_toNat_ofNat_lt _ (by rw [hMB] at hpHi; omega)
      rw [hs2_mem _ (by right; rw [htn]; unfold scratchCompress scratchState at *; omega)
                    (by right; rw [htn]; unfold offTR at *; omega),
          hs1_mem _ (by right; rw [htn]; omega)]), hc2M]
  -- 311..340: fsAbsorb offTR with offTmpE (c2) -> r
  rcases execute_fsAbsorb_sim impl compress hcomp (submission.image .check) 311 .x3 0x460 scratchState
    (combine compress tr c0) c2 s3
    (check_slice_of_chunk hasSlice_chunkM1RoundA 48 (by decide) (by decide)) hs3_pc
    (by rw [hs3_reg .x3 (by decide) (by decide),
            hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x3 (by decide) (by decide), hx3])
    (by rw [hs3_reg .x21 (by decide) (by decide),
            hs2_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x21 (by decide) (by decide), hx21])
    (by rw [hs3_reg .x3 (by decide) (by decide),
            hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x3 (by decide) (by decide), hx3])
    (by decide) (by omega) (by omega) (by unfold scratchState; omega)
    (by rw [hMB]; unfold scratchState; omega) (Or.inr (by unfold scratchCompress scratchState; omega))
    (by rw [readDigest_congr s3 s2 _ (fun k hk => hs3_mem _ (by
          left; rw [word_toNat_ofNat_lt _ (by unfold scratchState offTR; omega)]; unfold offTR; omega)), hs2_tr])
    hs3_c2' with
    ⟨s4, hs4_pc, hs4_tr, hs4_reg, hs4_mem, hs4_sim⟩
  -- 341..344: x22 := scratchState + 0x40 + 32*j
  have hs4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs4_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs3_reg .x3 (by decide) (by decide),
        hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x3 (by decide) (by decide), hx3]
  have hs4_round : s4.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j := by
    have htn : (BitVec.ofNat 64 (scratchState + offSavedRound) : Word).toNat = scratchState + offSavedRound :=
      word_toNat_ofNat_lt _ (by unfold scratchState offSavedRound; omega)
    rw [hs4_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offSavedRound; omega)
                  (by right; rw [htn]; unfold offTR offSavedRound; omega),
        hs3_mem _ (by left; rw [htn]; unfold offSavedRound; omega),
        hs2_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offSavedRound; omega)
                  (by right; rw [htn]; unfold offTR offSavedRound; omega),
        hs1_mem _ (by right; rw [htn]; unfold offSavedRound; omega), hround]
  rcases execute_loadRoundAddr 341 0x40 j s4
    (check_slice_of_chunk hasSlice_chunkM1RoundA 78 (by decide) (by decide)) hj (by omega)
    hs4_pc hs4_x3 hs4_round with ⟨s5, hs5_pc, hs5_x22, hs5_mem, hs5_reg, hs5_ex⟩
  -- 345..352: copyDigest x3 x22 0xc0 0 (offTR -> offR1 + 32*j)
  rcases execute_copyDigest_post (submission.image .check) 345 .x3 .x22 0xc0 0
    scratchState (scratchState + 0x40 + 32 * j) s5
    (check_slice_of_chunk hasSlice_chunkM1RoundA 82 (by decide) (by decide)) hs5_pc
    (by rw [hs5_reg .x3 (by decide) (by decide), hs4_x3]) hs5_x22 (by decide) (by decide)
    (by omega) (by omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
    (by omega) (by omega) (by rw [hMB]; unfold scratchState; omega)
    (by rw [hMB]; unfold scratchState; omega) (by right; left; unfold scratchState; omega) with
    ⟨s6, hs6_pc, hs6_r, hs6_reg, hs6_mem, hs6_ex⟩
  simp only [Nat.add_zero] at hs6_r hs6_mem
  have hs6_r' : readDigest s6 (scratchState + 0x40 + 32 * j) = r := by
    rw [hs6_r, readDigest_congr s5 s4 _ (fun _ _ => by simp only [MachineState.getMem, hs5_mem])]; exact hs4_tr
  -- 353..355: cm1Mul1ArgsInstrs (x10 := offTmpE, x11 := x22, x12 := offTmpC)
  have hs6_x3 : s6.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs6_reg .x3 (by decide), hs5_reg .x3 (by decide) (by decide), hs4_x3]
  have hs6_x22 : s6.getReg .x22 = BitVec.ofNat 64 (scratchState + 0x40 + 32 * j) := by
    rw [hs6_reg .x22 (by decide), hs5_x22]
  have h353 := execute_linear_block (submission.image .check) 353 cm1Mul1ArgsInstrs s6 false
    (check_slice_of_chunk hasSlice_chunkM1RoundA 90 (by decide) (by decide)) hs6_pc
    (by intro i hi; simp only [cm1Mul1ArgsInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1Mul1ArgsInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cm1Mul1ArgsInstrs.foldl execInstrBr s6 := ⟨_, rfl⟩
  rw [show cm1Mul1ArgsInstrs.length = 3 from rfl, ← hs7_def] at h353
  have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * 356) := by
    simp only [hs7_def, cm1Mul1ArgsInstrs, List.foldl, execInstrBr, setPC_pc', hs6_pc, pc_add_four]
  have hs7_mem : s7.mem = s6.mem := by
    simp only [hs7_def, cm1Mul1ArgsInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs7_reg : ∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → s7.getReg r = s6.getReg r :=
    fun r h10 h11 h12 => by
      simp only [hs7_def, cm1Mul1ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h10, h11, h12, not_false_eq_true]
  have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 (scratchState + 0x460) := by
    simp only [hs7_def, cm1Mul1ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hs6_x3, signExtend12_ofNat_lt 0x460 (by omega), add_ofNat_eq]
  have hs7_x11 : s7.getReg .x11 = BitVec.ofNat 64 (scratchState + 0x40 + 32 * j) := by
    simp only [hs7_def, cm1Mul1ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hs6_x22, signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq, Nat.add_zero]
  have hs7_x12 : s7.getReg .x12 = BitVec.ofNat 64 (scratchState + 0x1c0) := by
    simp only [hs7_def, cm1Mul1ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hs6_x3, signExtend12_ofNat_lt 0x1c0 (by omega), add_ofNat_eq]
  -- 356: JAL x1 0x8fc#21 -> gfMulSub (931), ret 357
  rcases execute_jal_check_gfMul 356 (scratchState + 0x460) (scratchState + 0x40 + 32 * j)
    (scratchState + 0x1c0) 0x8fc#21 s7
    (check_fetch_of_chunk hasSlice_chunkM1RoundA 93 _ _ (by decide) (by decide) hs7_pc)
    (by decide) (by omega) hs7_pc hs7_x10 hs7_x11 hs7_x12
    (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
    (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
    (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) with
    ⟨s8, hs8_pc, hs8_mul, hs8_reg, hs8_mem, hs8_ex⟩
  have hs7_c2 : readDigest s7 (scratchState + 0x460) = c2 := by
    rw [readDigest_congr s7 s3 _ (fun k hk => by
      have htn : (BitVec.ofNat 64 (scratchState + 0x460 + 8 * k) : Word).toNat = scratchState + 0x460 + 8 * k :=
        word_toNat_ofNat_lt _ (by unfold scratchState; omega)
      change s7.mem _ = s3.getMem _
      rw [hs7_mem, show s6.mem _ = s6.getMem _ from rfl, hs6_mem _ (by right; rw [htn]; omega)]
      change s5.mem _ = s3.getMem _
      rw [hs5_mem, show s4.mem _ = s4.getMem _ from rfl,
          hs4_mem _ (by right; rw [htn]; unfold scratchCompress scratchState; omega)
                    (by right; rw [htn]; unfold offTR; omega)]), hs3_c2']
  have hs7_r : readDigest s7 (scratchState + 0x40 + 32 * j) = r := by
    rw [readDigest_congr s7 s6 _ (fun _ _ => by simp only [MachineState.getMem, hs7_mem]), hs6_r']
  refine ⟨s8, hs8_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs8_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide),
        hs7_reg .x25 (by decide) (by decide) (by decide),
        hs6_reg .x25 (by decide), hs5_reg .x25 (by decide) (by decide),
        hs4_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x25]
  · rw [readDigest_congr s8 s4 _ (fun k hk => by
      have htn : (BitVec.ofNat 64 (scratchState + offTR + 8 * k) : Word).toNat = scratchState + offTR + 8 * k :=
        word_toNat_ofNat_lt _ (by unfold scratchState offTR; omega)
      rw [hs8_mem _ (by left; rw [htn]; unfold offTR; omega)]
      change s7.mem _ = s4.getMem _
      rw [hs7_mem, show s6.mem _ = s6.getMem _ from rfl,
          hs6_mem _ (by right; rw [htn]; unfold offTR; omega)]
      change s5.mem _ = s4.mem _; rw [hs5_mem]), hs4_tr]
  · change readDigest s8 (scratchState + 0x40 + 32 * j) = r
    rw [readDigest_congr s8 s7 _ (fun k hk => hs8_mem _ (by
      left; rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)), hs7_r]
  · rw [readDigest_congr s8 s1 _ (fun k hk => by
      have htn : (BitVec.ofNat 64 (scratchState + offTmpD + 8 * k) : Word).toNat = scratchState + offTmpD + 8 * k :=
        word_toNat_ofNat_lt _ (by unfold scratchState offTmpD; omega)
      rw [hs8_mem _ (by right; rw [htn]; unfold offTmpD; omega)]
      change s7.mem _ = s1.getMem _
      rw [hs7_mem, show s6.mem _ = s6.getMem _ from rfl,
          hs6_mem _ (by right; rw [htn]; unfold offTmpD; omega)]
      change s5.mem _ = s1.getMem _
      rw [hs5_mem, show s4.mem _ = s4.getMem _ from rfl,
          hs4_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offTmpD; omega)
                    (by right; rw [htn]; unfold offTR offTmpD; omega),
          hs3_mem _ (by left; rw [htn]; unfold offTmpD; omega),
          hs2_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offTmpD; omega)
                    (by right; rw [htn]; unfold offTR offTmpD; omega)])]
    exact hs1_c0
  · change readDigest s8 (scratchState + 0x460) = c2
    rw [readDigest_congr s8 s7 _ (fun k hk => hs8_mem _ (by
      right; rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega)), hs7_c2]
  · change readDigest s8 (scratchState + 0x1c0) = (digestToGF c2 * digestToGF r).bits
    rw [hs8_mul, hs7_c2, hs7_r]; rfl
  · intro rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h25 h28 h29 h30 h31
    rw [hs8_reg rg h1 h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
        hs7_reg rg h10 h11 h12, hs6_reg rg h6, hs5_reg rg h6 h22,
        hs4_reg rg h5 h6 h10 h11 h12 h13, hs3_reg rg h6 h25,
        hs2_reg rg h5 h6 h10 h11 h12 h13, hs1_reg rg h6 h25]
  · intro w hwC hwR hwT hwCD hwE
    rw [hs8_mem w (by unfold offTmpC at hwCD; omega)]
    change s7.mem w = s.getMem w
    rw [hs7_mem, show s6.mem w = s6.getMem w from rfl,
        hs6_mem w (by unfold offR1 at hwR; exact hwR)]
    change s5.mem w = s.getMem w
    rw [hs5_mem, show s4.mem w = s4.getMem w from rfl,
        hs4_mem w hwC hwT,
        hs3_mem w (by unfold offTmpE at hwE; exact hwE),
        hs2_mem w hwC hwT,
        hs1_mem w (by unfold offTmpC at hwCD; omega)]
  · have h12 := sim_comp_ps impl (submission.image .check) 9 30 39 9 (29 + COMPRESSION_CYCLES)
      (38 + COMPRESSION_CYCLES) 1 s s1 s2 .unfinished hs1_ex hs2_sim rfl (by omega)
    have h13 := sim_comp_sp impl (submission.image .check) 39 9 48 (38 + COMPRESSION_CYCLES) 9
      (47 + COMPRESSION_CYCLES) 1 s s2 s3 .unfinished h12 hs3_ex rfl (by omega)
    have h14 := sim_comp_ss impl (submission.image .check) 48 30 78 (47 + COMPRESSION_CYCLES)
      (29 + COMPRESSION_CYCLES) (76 + 2 * COMPRESSION_CYCLES) 1 1 2 s s3 s4 .unfinished
      h13 hs4_sim rfl (by omega) rfl
    have h56 := exec_comp_pure (submission.image .check) 4 8 12 4 8 12 s4 s5 s6 .unfinished
      hs5_ex hs6_ex rfl rfl
    have h57 := exec_comp_pure (submission.image .check) 12 3 15 12 3 15 s4 s6 s7 .unfinished
      h56 h353 rfl rfl
    have h58 := exec_comp_pure (submission.image .check) 15 (1 + gfMulStepCount) (16 + gfMulStepCount)
      15 (1 + gfMulStepCount) (16 + gfMulStepCount) s4 s7 s8 .unfinished h57 hs8_ex
      (by generalize gfMulStepCount = G; omega) (by generalize gfMulStepCount = G; omega)
    exact sim_comp_sp impl (submission.image .check) 78 (16 + gfMulStepCount) (94 + gfMulStepCount)
      (76 + 2 * COMPRESSION_CYCLES) (16 + gfMulStepCount)
      (92 + 2 * COMPRESSION_CYCLES + gfMulStepCount) 2 s s4 s8 .unfinished h14 h58
      (by generalize gfMulStepCount = G; omega)
      (by generalize gfMulStepCount = G; generalize COMPRESSION_CYCLES = CC; omega)

/-! ## 2. Round Part 2 (`357..420`): `scEval` + `foldVecSub` -/

private theorem hasSlice_xor373 :
    HasSlice (submission.image .check) 373 (xorDigestInstrs .x3 .x3 .x3 0x180 0x1c0 0x180) := by
  have ha : HasSlice (submission.image .check) 373
      ((xorDigestInstrs .x3 .x3 .x3 0x180 0x1c0 0x180).take 3) :=
    check_slice_of_chunk hasSlice_chunkM1RoundA 110 (by decide) (by decide)
  have hb : HasSlice (submission.image .check) 376
      ((xorDigestInstrs .x3 .x3 .x3 0x180 0x1c0 0x180).drop 3) :=
    check_slice_of_chunk hasSlice_chunkM1RoundB 0 (by decide) (by decide)
  have hab := hasSlice_append ha
    (by rw [show 373 + ((xorDigestInstrs .x3 .x3 .x3 0x180 0x1c0 0x180).take 3).length = 376 from rfl]; exact hb)
  rwa [List.take_append_drop] at hab

private def cm1Mul2ArgsInstrs : List Instr :=
  [.ADDI .x10 .x3 0x180#12, .ADDI .x11 .x22 0x0#12, .ADDI .x12 .x3 0x1c0#12]

private def cm1FoldArgsInstrs : List Instr :=
  [.ADDI .x14 .x0 0x400#12, .LD .x15 .x3 0x358#12, .ADDI .x16 .x22 0x0#12]

private theorem execute_cm1Round_part2
    (j half : Nat) (hj : j < 4) (hpos : 0 < half) (hhalf : half ≤ 8)
    (claim c0 c2 r : GF256) (wVec : Nat → GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 357))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j)
    (hhalfM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 half)
    (hclmM : readDigest s (scratchState + offClaim) = claim.bits)
    (hc0M : readDigest s (scratchState + offTmpD) = c0.bits)
    (hc2M : readDigest s (scratchState + offTmpE) = c2.bits)
    (hrM : readDigest s (scratchState + offR1 + 32 * j) = r.bits)
    (hc2rM : readDigest s (scratchState + offTmpC) = (c2 * r).bits)
    (hwM : ∀ i < 2 * half, readDigest s (scratchW0 + 32 * i) = (wVec i).bits) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 421) ∧
      readDigest s' (scratchState + offClaim) = (scEval claim c0 c2 r).bits ∧
      (∀ t < half, readDigest s' (scratchW0 + 32 * t) = (wVec t + r * (wVec t + wVec (t + half))).bits) ∧
      (∀ rg : Reg, rg ≠ .x1 → rg ≠ .x5 → rg ≠ .x6 → rg ≠ .x7 → rg ≠ .x10 → rg ≠ .x11 → rg ≠ .x12 →
        rg ≠ .x13 → rg ≠ .x14 → rg ≠ .x15 → rg ≠ .x16 → rg ≠ .x17 → rg ≠ .x20 → rg ≠ .x22 →
        rg ≠ .x28 → rg ≠ .x29 → rg ≠ .x30 → rg ≠ .x31 → s'.getReg rg = s.getReg rg) ∧
      (∀ w : Word,
        (w.toNat < scratchW0 ∨ scratchW0 + 512 ≤ w.toNat) →
        (w.toNat < scratchState + offClaim ∨ scratchState + offClaim + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpC + 32 ≤ w.toNat) →
        ¬ FoldVecScratch w →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .check) (64 + gfMulStepCount + foldVecStepCount half) s false =
        pure ⟨.unfinished, s', 64 + gfMulStepCount + foldVecStepCount half, 0⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 357..372: xorDigest offClaim offTmpE -> offTmpA (claim + c2)
  rcases execute_xorDigest_post (submission.image .check) 357 .x3 .x3 .x3 0xe0 0x460 0x180
    scratchState scratchState scratchState s
    (check_slice_of_chunk hasSlice_chunkM1RoundA 94 (by decide) (by decide)) hpc hx3 hx3 hx3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
    (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
    (by omega) (by omega) (by omega)
    (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
    (by rw [hMB]; unfold scratchState; omega) (Or.inl (by omega)) (Or.inr (Or.inl (by omega))) with
    ⟨s1, hs1_pc, hs1_xor, hs1_reg, hs1_mem, hs1_ex⟩
  have hs1_tmpA : readDigest s1 (scratchState + 0x180) = (claim + c2).bits := by
    rw [hs1_xor]; change readDigest s (scratchState + offClaim) ^^^ readDigest s (scratchState + offTmpE) = _
    rw [hclmM, hc2M, ← GF256.add_bits]
  -- 373..388: xorDigest offTmpA offTmpC -> offTmpA ((claim + c2) + c2 * r)
  have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs1_reg .x3 (by decide) (by decide), hx3]
  rcases execute_xorDigest_post (submission.image .check) 373 .x3 .x3 .x3 0x180 0x1c0 0x180
    scratchState scratchState scratchState s1 hasSlice_xor373 hs1_pc hs1_x3 hs1_x3 hs1_x3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
    (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
    (by omega) (by omega) (by omega)
    (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
    (by rw [hMB]; unfold scratchState; omega) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl (by omega))) with
    ⟨s2, hs2_pc, hs2_xor, hs2_reg, hs2_mem, hs2_ex⟩
  have hs2_tmpA : readDigest s2 (scratchState + 0x180) = ((claim + c2) + c2 * r).bits := by
    rw [hs2_xor, hs1_tmpA, readDigest_congr s1 s _ (fun k hk => hs1_mem _ (by
      right; rw [word_toNat_ofNat_lt _ (by unfold scratchState; omega)]; omega))]
    change _ ^^^ readDigest s (scratchState + offTmpC) = _
    rw [hc2rM, ← GF256.add_bits]
  -- 389..392: x22 := scratchState + 0x40 + 32*j
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs2_reg .x3 (by decide) (by decide), hs1_x3]
  have hs2_round : s2.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j := by
    have htn : (BitVec.ofNat 64 (scratchState + offSavedRound) : Word).toNat = scratchState + offSavedRound :=
      word_toNat_ofNat_lt _ (by unfold scratchState offSavedRound; omega)
    rw [hs2_mem _ (by right; rw [htn]; unfold offSavedRound; omega),
        hs1_mem _ (by right; rw [htn]; unfold offSavedRound; omega), hround]
  rcases execute_loadRoundAddr 389 0x40 j s2
    (check_slice_of_chunk hasSlice_chunkM1RoundB 13 (by decide) (by decide)) hj (by omega)
    hs2_pc hs2_x3 hs2_round with ⟨s3, hs3_pc, hs3_x22, hs3_mem, hs3_reg, hs3_ex⟩
  -- 393..395: cm1Mul2ArgsInstrs (x10 := offTmpA, x11 := x22, x12 := offTmpC)
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs3_reg .x3 (by decide) (by decide), hs2_x3]
  have h393 := execute_linear_block (submission.image .check) 393 cm1Mul2ArgsInstrs s3 false
    (check_slice_of_chunk hasSlice_chunkM1RoundB 17 (by decide) (by decide)) hs3_pc
    (by intro i hi; simp only [cm1Mul2ArgsInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1Mul2ArgsInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cm1Mul2ArgsInstrs.foldl execInstrBr s3 := ⟨_, rfl⟩
  rw [show cm1Mul2ArgsInstrs.length = 3 from rfl, ← hs4_def] at h393
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 396) := by
    simp only [hs4_def, cm1Mul2ArgsInstrs, List.foldl, execInstrBr, setPC_pc', hs3_pc, pc_add_four]
  have hs4_mem : s4.mem = s3.mem := by
    simp only [hs4_def, cm1Mul2ArgsInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs4_reg : ∀ rg : Reg, rg ≠ .x10 → rg ≠ .x11 → rg ≠ .x12 → s4.getReg rg = s3.getReg rg :=
    fun rg h10 h11 h12 => by
      simp only [hs4_def, cm1Mul2ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h10, h11, h12, not_false_eq_true]
  have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 (scratchState + 0x180) := by
    simp only [hs4_def, cm1Mul2ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hs3_x3, signExtend12_ofNat_lt 0x180 (by omega), add_ofNat_eq]
  have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 (scratchState + 0x40 + 32 * j) := by
    simp only [hs4_def, cm1Mul2ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hs3_x22, signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq, Nat.add_zero]
  have hs4_x12 : s4.getReg .x12 = BitVec.ofNat 64 (scratchState + 0x1c0) := by
    simp only [hs4_def, cm1Mul2ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hs3_x3, signExtend12_ofNat_lt 0x1c0 (by omega), add_ofNat_eq]
  -- 396: JAL x1 0x85c#21 -> gfMulSub (931), ret 397
  rcases execute_jal_check_gfMul 396 (scratchState + 0x180) (scratchState + 0x40 + 32 * j)
    (scratchState + 0x1c0) 0x85c#21 s4
    (check_fetch_of_chunk hasSlice_chunkM1RoundB 20 _ _ (by decide) (by decide) hs4_pc)
    (by decide) (by omega) hs4_pc hs4_x10 hs4_x11 hs4_x12
    (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
    (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
    (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) with
    ⟨s5, hs5_pc, hs5_mul, hs5_reg, hs5_mem, hs5_ex⟩
  have hs4_tmpA : readDigest s4 (scratchState + 0x180) = ((claim + c2) + c2 * r).bits := by
    rw [readDigest_congr s4 s2 _ (fun _ _ => by simp only [MachineState.getMem, hs4_mem, hs3_mem]), hs2_tmpA]
  have hs4_r : readDigest s4 (scratchState + 0x40 + 32 * j) = r.bits := by
    rw [readDigest_congr s4 s _ (fun k hk => by
      have htn : (BitVec.ofNat 64 (scratchState + 0x40 + 32 * j + 8 * k) : Word).toNat =
          scratchState + 0x40 + 32 * j + 8 * k := word_toNat_ofNat_lt _ (by unfold scratchState; omega)
      change s4.mem _ = s.getMem _
      rw [hs4_mem, hs3_mem, show s2.mem _ = s2.getMem _ from rfl,
          hs2_mem _ (by left; rw [htn]; omega),
          hs1_mem _ (by left; rw [htn]; omega)])]; exact hrM
  have hs5_tmpC : readDigest s5 (scratchState + 0x1c0) = (((claim + c2) + c2 * r) * r).bits := by
    rw [hs5_mul, hs4_tmpA, hs4_r]
  -- 397..412: xorDigest offTmpD offTmpC -> offClaim (c0 + ((claim + c2) + c2 * r) * r = scEval)
  have hs5_x3 : s5.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs5_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide),
        hs4_reg .x3 (by decide) (by decide) (by decide), hs3_x3]
  rcases execute_xorDigest_post (submission.image .check) 397 .x3 .x3 .x3 0x1e0 0x1c0 0xe0
    scratchState scratchState scratchState s5
    (check_slice_of_chunk hasSlice_chunkM1RoundB 21 (by decide) (by decide)) hs5_pc hs5_x3 hs5_x3 hs5_x3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
    (by unfold scratchState; omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
    (by omega) (by omega) (by omega)
    (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
    (by rw [hMB]; unfold scratchState; omega) (Or.inr (Or.inl (by omega))) (Or.inr (Or.inl (by omega))) with
    ⟨s6, hs6_pc, hs6_xor, hs6_reg, hs6_mem, hs6_ex⟩
  have hs6_clm : readDigest s6 (scratchState + offClaim) = (scEval claim c0 c2 r).bits := by
    change readDigest s6 (scratchState + 0xe0) = _
    rw [hs6_xor, hs5_tmpC, readDigest_congr s5 s _ (fun k hk => by
      have htn : (BitVec.ofNat 64 (scratchState + 0x1e0 + 8 * k) : Word).toNat = scratchState + 0x1e0 + 8 * k :=
        word_toNat_ofNat_lt _ (by unfold scratchState; omega)
      rw [hs5_mem _ (by right; rw [htn]; omega)]
      change s4.mem _ = s.getMem _
      rw [hs4_mem, hs3_mem, show s2.mem _ = s2.getMem _ from rfl,
          hs2_mem _ (by right; rw [htn]; omega),
          hs1_mem _ (by right; rw [htn]; omega)])]
    change readDigest s (scratchState + offTmpD) ^^^ _ = _
    rw [hc0M, ← GF256.add_bits, scEval_horner]
  -- 413..416: x22 := scratchState + 0x40 + 32*j
  have hs6_x3 : s6.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs6_reg .x3 (by decide) (by decide), hs5_x3]
  have hs6_round : s6.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j := by
    have htn : (BitVec.ofNat 64 (scratchState + offSavedRound) : Word).toNat = scratchState + offSavedRound :=
      word_toNat_ofNat_lt _ (by unfold scratchState offSavedRound; omega)
    rw [hs6_mem _ (by right; rw [htn]; unfold offSavedRound; omega),
        hs5_mem _ (by right; rw [htn]; unfold offSavedRound; omega)]
    simp only [MachineState.getMem, hs4_mem, hs3_mem]; exact hs2_round
  rcases execute_loadRoundAddr 413 0x40 j s6
    (check_slice_of_chunk hasSlice_chunkM1RoundB 37 (by decide) (by decide)) hj (by omega)
    hs6_pc hs6_x3 hs6_round with ⟨s7, hs7_pc, hs7_x22, hs7_mem, hs7_reg, hs7_ex⟩
  -- 417..419: cm1FoldArgsInstrs (x14 := scratchW0, x15 := half, x16 := x22)
  have hs7_x3 : s7.getReg .x3 = BitVec.ofNat 64 scratchState := by rw [hs7_reg .x3 (by decide) (by decide), hs6_x3]
  have hs7_half : s7.getMem (BitVec.ofNat 64 (scratchState + 0x358)) = BitVec.ofNat 64 half := by
    have htn : (BitVec.ofNat 64 (scratchState + 0x358) : Word).toNat = scratchState + 0x358 :=
      word_toNat_ofNat_lt _ (by unfold scratchState; omega)
    change s7.mem _ = _
    rw [hs7_mem, show s6.mem _ = s6.getMem _ from rfl,
        hs6_mem _ (by right; rw [htn]; omega),
        hs5_mem _ (by right; rw [htn]; omega)]
    change s4.mem _ = _
    rw [hs4_mem, hs3_mem, show s2.mem _ = s2.getMem _ from rfl,
        hs2_mem _ (by right; rw [htn]; omega),
        hs1_mem _ (by right; rw [htn]; omega)]
    exact hhalfM
  have h417 := execute_linear_block (submission.image .check) 417 cm1FoldArgsInstrs s7 false
    (check_slice_of_chunk hasSlice_chunkM1RoundB 41 (by decide) (by decide)) hs7_pc
    (by intro i hi; simp only [cm1FoldArgsInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1FoldArgsInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1FoldArgsInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs7_x3,
            signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x358
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl)
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cm1FoldArgsInstrs.foldl execInstrBr s7 := ⟨_, rfl⟩
  rw [show cm1FoldArgsInstrs.length = 3 from rfl, ← hs8_def] at h417
  have hs8_pc : s8.pc = BitVec.ofNat 64 (0x1000 + 4 * 420) := by
    simp only [hs8_def, cm1FoldArgsInstrs, List.foldl, execInstrBr, setPC_pc', hs7_pc, pc_add_four]
  have hs8_mem : s8.mem = s7.mem := by
    simp only [hs8_def, cm1FoldArgsInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs8_reg : ∀ rg : Reg, rg ≠ .x14 → rg ≠ .x15 → rg ≠ .x16 → s8.getReg rg = s7.getReg rg :=
    fun rg h14 h15 h16 => by
      simp only [hs8_def, cm1FoldArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h14, h15, h16, not_false_eq_true]
  have hs8_x14 : s8.getReg .x14 = BitVec.ofNat 64 scratchW0 := by
    simp only [hs8_def, cm1FoldArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0x400 (by omega), BitVec.zero_add]; rfl
  have hs8_x15 : s8.getReg .x15 = BitVec.ofNat 64 half := by
    have h7m : s7.mem (BitVec.ofNat 64 (scratchState + 0x358)) = BitVec.ofNat 64 half := hs7_half
    simp only [hs8_def, cm1FoldArgsInstrs, List.foldl, execInstrBr, MachineState.getMem,
      setPC_mem', setReg_mem', getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hs7_x3, signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq, h7m]
  have hs8_x16 : s8.getReg .x16 = BitVec.ofNat 64 (scratchState + 0x40 + 32 * j) := by
    simp only [hs8_def, cm1FoldArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hs7_x22, signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq, Nat.add_zero]
  -- 420: JAL x1 0xc9c#21 -> foldVecSub (931 + 296 = 1227), ret 421
  have hf420 := check_fetch_of_chunk hasSlice_chunkM1RoundB 44 (.JAL .x1 0xc9c#21) s8
    (by decide) (by decide) hs8_pc
  have h420 := execute_step_base (submission.image .check) s8 false (.JAL .x1 0xc9c#21) hf420 rfl rfl
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = execInstrBr s8 (.JAL .x1 0xc9c#21) := ⟨_, rfl⟩
  rw [← hs9_def] at h420
  have hs9_pc : s9.pc = BitVec.ofNat 64 (0x1000 + 4 * (931 + 296)) := by
    rw [hs9_def]; simp only [execInstrBr, setPC_pc', hs8_pc]; decide
  have hs9_x1 : s9.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 421) := by
    rw [hs9_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq,
      not_false_eq_true, hs8_pc, pc_add_four]
  have hs9_mem : s9.mem = s8.mem := by
    rw [hs9_def]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have hs9_reg : ∀ rg : Reg, rg ≠ .x1 → s9.getReg rg = s8.getReg rg := fun rg h1 => by
    rw [hs9_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h1]
  have hvecDisj : ∀ k < 8 * half, ¬ FoldVecScratch (BitVec.ofNat 64 (scratchW0 + 8 * k)) := by
    intro k hk hfv
    have htn : (BitVec.ofNat 64 (scratchW0 + 8 * k) : Word).toNat = scratchW0 + 8 * k :=
      word_toNat_ofNat_lt _ (by unfold scratchW0; omega)
    rcases hfv with ⟨h1, _⟩ | h1 | h1 | h1 | h1
    · rw [htn] at h1; unfold scratchW0 scratchState offTmpA at h1; omega
    · have ht := congrArg BitVec.toNat h1
      rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA; omega)] at ht
      unfold scratchW0 scratchState offSavedRA at ht; omega
    · have ht := congrArg BitVec.toNat h1
      rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA2; omega)] at ht
      unfold scratchW0 scratchState offSavedRA2 at ht; omega
    · have ht := congrArg BitVec.toNat h1
      rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedL; omega)] at ht
      unfold scratchW0 scratchState offSavedL at ht; omega
    · have ht := congrArg BitVec.toNat h1
      rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedR; omega)] at ht
      unfold scratchW0 scratchState offSavedR at ht; omega
  have hrDisj : ∀ k < 4, ¬ FoldVecScratch (BitVec.ofNat 64 (scratchState + 0x40 + 32 * j + 8 * k)) := by
    intro k hk hfv
    have htn : (BitVec.ofNat 64 (scratchState + 0x40 + 32 * j + 8 * k) : Word).toNat =
        scratchState + 0x40 + 32 * j + 8 * k := word_toNat_ofNat_lt _ (by unfold scratchState; omega)
    rcases hfv with ⟨h1, _⟩ | h1 | h1 | h1 | h1
    · rw [htn] at h1; unfold scratchState offTmpA at h1; omega
    · have ht := congrArg BitVec.toNat h1
      rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA; omega)] at ht
      unfold offSavedRA at ht; omega
    · have ht := congrArg BitVec.toNat h1
      rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA2; omega)] at ht
      unfold offSavedRA2 at ht; omega
    · have ht := congrArg BitVec.toNat h1
      rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedL; omega)] at ht
      unfold offSavedL at ht; omega
    · have ht := congrArg BitVec.toNat h1
      rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedR; omega)] at ht
      unfold offSavedR at ht; omega
  rcases execute_foldVecSub (submission.image .check) 931 scratchW0 half
    (scratchState + 0x40 + 32 * j) 421 s9 false check_hasVcrLibFull hpos
    (by unfold scratchW0; omega) (by rw [hMB]; unfold scratchW0; omega) hvecDisj
    (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) hrDisj
    (Or.inr (by unfold scratchW0 scratchState; omega))
    hs9_pc hs9_x1 (by omega)
    (by rw [hs9_reg .x3 (by decide), hs8_reg .x3 (by decide) (by decide) (by decide), hs7_x3])
    (by rw [hs9_reg .x14 (by decide), hs8_x14])
    (by rw [hs9_reg .x15 (by decide), hs8_x15])
    (by rw [hs9_reg .x16 (by decide), hs8_x16]) with
    ⟨s10, hs10_pc, hs10_fv, hs10_reg, hs10_mem, hs10_ex⟩
  have hs9_r : readDigest s9 (scratchState + 0x40 + 32 * j) = r.bits := by
    rw [readDigest_congr s9 s4 _ (fun k hk => by
      have htn : (BitVec.ofNat 64 (scratchState + 0x40 + 32 * j + 8 * k) : Word).toNat =
          scratchState + 0x40 + 32 * j + 8 * k := word_toNat_ofNat_lt _ (by unfold scratchState; omega)
      change s9.mem _ = s4.getMem _
      rw [hs9_mem, hs8_mem, hs7_mem, show s6.mem _ = s6.getMem _ from rfl,
          hs6_mem _ (by left; rw [htn]; omega),
          hs5_mem _ (by left; rw [htn]; omega)]), hs4_r]
  have hs9_w : ∀ i < 2 * half, readDigest s9 (scratchW0 + 32 * i) = (wVec i).bits := fun i hi => by
    rw [readDigest_congr s9 s _ (fun k hk => by
      have htn : (BitVec.ofNat 64 (scratchW0 + 32 * i + 8 * k) : Word).toNat =
          scratchW0 + 32 * i + 8 * k := word_toNat_ofNat_lt _ (by unfold scratchW0; omega)
      change s9.mem _ = s.getMem _
      rw [hs9_mem, hs8_mem, hs7_mem, show s6.mem _ = s6.getMem _ from rfl,
          hs6_mem _ (by left; rw [htn]; unfold scratchW0 scratchState; omega),
          hs5_mem _ (by left; rw [htn]; unfold scratchW0 scratchState; omega)]
      change s4.mem _ = s.getMem _
      rw [hs4_mem, hs3_mem, show s2.mem _ = s2.getMem _ from rfl,
          hs2_mem _ (by left; rw [htn]; unfold scratchW0 scratchState; omega),
          hs1_mem _ (by left; rw [htn]; unfold scratchW0 scratchState; omega)]), hwM i hi]
  refine ⟨s10, hs10_pc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readDigest_congr s10 s6 _ (fun k hk => by
      have htn : (BitVec.ofNat 64 (scratchState + offClaim + 8 * k) : Word).toNat =
          scratchState + offClaim + 8 * k := word_toNat_ofNat_lt _ (by unfold scratchState offClaim; omega)
      rw [hs10_mem _ (by right; rw [htn]; unfold scratchW0 scratchState offClaim; omega) (by
        intro hfv; rcases hfv with ⟨h1, _⟩ | h1 | h1 | h1 | h1
        · rw [htn] at h1; unfold offClaim offTmpA at h1; omega
        · have ht := congrArg BitVec.toNat h1
          rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA; omega)] at ht
          unfold offClaim offSavedRA at ht; omega
        · have ht := congrArg BitVec.toNat h1
          rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA2; omega)] at ht
          unfold offClaim offSavedRA2 at ht; omega
        · have ht := congrArg BitVec.toNat h1
          rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedL; omega)] at ht
          unfold offClaim offSavedL at ht; omega
        · have ht := congrArg BitVec.toNat h1
          rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedR; omega)] at ht
          unfold offClaim offSavedR at ht; omega)]
      simp only [MachineState.getMem, hs9_mem, hs8_mem, hs7_mem]), hs6_clm]
  · intro t ht
    rw [hs10_fv t ht]
    dsimp only
    have h1 : (⟨readDigest s9 (scratchW0 + 32 * t)⟩ : GF256) = wVec t := by
      rw [hs9_w t (by omega)]
    have h2 : (⟨readDigest s9 (scratchW0 + 32 * (t + half))⟩ : GF256) = wVec (t + half) := by
      rw [hs9_w (t + half) (by omega)]
    have h3 : (⟨readDigest s9 (scratchState + 0x40 + 32 * j)⟩ : GF256) = r := by
      rw [hs9_r]
    rw [h1, h2, h3]
  · intro rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31
    rw [hs10_reg rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31,
        hs9_reg rg h1, hs8_reg rg h14 h15 h16, hs7_reg rg h6 h22, hs6_reg rg h6 h7,
        hs5_reg rg h1 h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
        hs4_reg rg h10 h11 h12, hs3_reg rg h6 h22, hs2_reg rg h6 h7, hs1_reg rg h6 h7]
  · intro w hwW hwCl hwAC hwFV
    rw [hs10_mem w (by omega) hwFV]
    change s9.mem w = s.getMem w
    rw [hs9_mem, hs8_mem, hs7_mem, show s6.mem w = s6.getMem w from rfl,
        hs6_mem w (by unfold offClaim at hwCl; exact hwCl),
        hs5_mem w (by unfold offTmpA offTmpC at hwAC; omega)]
    change s4.mem w = s.getMem w
    rw [hs4_mem, hs3_mem, show s2.mem w = s2.getMem w from rfl,
        hs2_mem w (by unfold offTmpA offTmpC at hwAC; omega),
        hs1_mem w (by unfold offTmpA offTmpC at hwAC; omega)]
  · have h12 := exec_comp_pure (submission.image .check) 16 16 32 16 16 32 s s1 s2 .unfinished
      hs1_ex hs2_ex rfl rfl
    have h13 := exec_comp_pure (submission.image .check) 32 4 36 32 4 36 s s2 s3 .unfinished
      h12 hs3_ex rfl rfl
    have h14 := exec_comp_pure (submission.image .check) 36 3 39 36 3 39 s s3 s4 .unfinished
      h13 h393 rfl rfl
    have h15 := exec_comp_pure (submission.image .check) 39 (1 + gfMulStepCount) (40 + gfMulStepCount)
      39 (1 + gfMulStepCount) (40 + gfMulStepCount) s s4 s5 .unfinished h14 hs5_ex
      (by generalize gfMulStepCount = G; omega) (by generalize gfMulStepCount = G; omega)
    have h56 := exec_comp_pure (submission.image .check) 16 4 20 16 4 20 s5 s6 s7 .unfinished
      hs6_ex hs7_ex rfl rfl
    have h58 := exec_comp_pure (submission.image .check) 20 3 23 20 3 23 s5 s7 s8 .unfinished
      h56 h417 rfl rfl
    have h59 := exec_comp_pure (submission.image .check) 23 1 24 23 1 24 s5 s8 s9 .unfinished
      h58 h420 rfl rfl
    have h510 := exec_comp_pure (submission.image .check) 24 (foldVecStepCount half)
      (24 + foldVecStepCount half) 24 (foldVecStepCount half) (24 + foldVecStepCount half)
      s5 s9 s10 .unfinished h59 hs10_ex rfl rfl
    exact exec_comp_pure (submission.image .check) (40 + gfMulStepCount) (24 + foldVecStepCount half)
      (64 + gfMulStepCount + foldVecStepCount half)
      (40 + gfMulStepCount) (24 + foldVecStepCount half)
      (64 + gfMulStepCount + foldVecStepCount half) s s5 s10 .unfinished h15 h510
      (by generalize gfMulStepCount = G; generalize foldVecStepCount half = F; omega)
      (by generalize gfMulStepCount = G; generalize foldVecStepCount half = F; omega)

/-! ## 3. Round Part 3 (`421..471`): Read `rtNext`, Absorb, Halve `halfMsg`, Inc `round`, Loop Branch -/

private def cm1RoundTailInstrs : List Instr :=
  [.LD .x6 .x3 0x358#12, .SRLI .x6 .x6 0x1#6, .SD .x3 .x6 0x358#12,
   .LD .x6 .x3 0x320#12, .ADDI .x6 .x6 0x1#12, .SD .x3 .x6 0x320#12,
   .ADDI .x7 .x0 0x4#12]

private theorem execute_cm1Round_part3 {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (j half pPtr : Nat) (hj : j < 4) (hhalf : half ≤ 8)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 1152 ≤ pPtr) (hpHi : pPtr + 32 ≤ MEMORY_BYTES)
    (tr rtNext : Digest) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 421))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j)
    (hhalfM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 half)
    (htrM : readDigest s (scratchState + offTR) = tr)
    (hrtM : readDigest s pPtr = rtNext) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if j + 1 < 4 then 263 else 472)) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 32) ∧
      readDigest s' (scratchState + offRT1 + 32 * j) = rtNext ∧
      readDigest s' (scratchState + offTR) = combine compress tr rtNext ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 (j + 1) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (half / 2) ∧
      (∀ rg : Reg, rg ≠ .x5 → rg ≠ .x6 → rg ≠ .x7 → rg ≠ .x10 → rg ≠ .x11 → rg ≠ .x12 →
        rg ≠ .x13 → rg ≠ .x22 → rg ≠ .x25 → s'.getReg rg = s.getReg rg) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchState + offTR ∨ scratchState + offTR + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offRT1 + 32 * j ∨ scratchState + offRT1 + 32 * j + 32 ≤ w.toNat) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedRound) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedHalfMsg) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .check) 51 s false) =
        pure ⟨.unfinished, s', 50 + COMPRESSION_CYCLES, 1⟩ := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 421..424: x22 := scratchState + 0x100 + 32*j
  rcases execute_loadRoundAddr 421 0x100 j s
    (check_slice_of_chunk hasSlice_chunkM1RoundB 45 (by decide) (by decide)) hj (by omega)
    hpc hx3 hround with ⟨s1, hs1_pc, hs1_x22, hs1_mem, hs1_reg, hs1_ex⟩
  -- 425..433: read rtNext -> x22 + 0, x25 += 32
  rcases execute_readDigest_post 425 .x22 0 (scratchState + 0x100 + 32 * j) pPtr s1
    (check_slice_of_chunk hasSlice_chunkM1RoundB 49 (by decide) (by decide))
    (check_fetch_of_chunk hasSlice_chunkM1RoundB 57 _ _ (by decide) (by decide) (by simp [setPC_pc']))
    hs1_pc (by rw [hs1_reg .x25 (by decide) (by decide), hx25]) hs1_x22 (by decide)
    (by omega) (by omega) hpA (by unfold scratchState; omega)
    (by omega) (by rw [hMB]; unfold scratchState; omega) (Or.inr (by omega)) with
    ⟨s2, hs2_pc, hs2_x25, hs2_rt, hs2_reg, hs2_mem, hs2_ex⟩
  simp only [Nat.add_zero] at hs2_rt hs2_mem
  have hs2_rt' : readDigest s2 (scratchState + 0x100 + 32 * j) = rtNext := by
    rw [hs2_rt, readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem]), hrtM]
  -- 434..463: fsAbsorb offTR with x22 + 0 (rtNext)
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide), hs1_reg .x3 (by decide) (by decide), hx3]
  have hs2_x22 : s2.getReg .x22 = BitVec.ofNat 64 (scratchState + 0x100 + 32 * j) := by
    rw [hs2_reg .x22 (by decide) (by decide), hs1_x22]
  rcases execute_fsAbsorb_sim impl compress hcomp (submission.image .check) 434 .x22 0
    (scratchState + 0x100 + 32 * j) tr rtNext s2
    (check_slice_of_chunk hasSlice_chunkM1RoundB 58 (by decide) (by decide)) hs2_pc hs2_x3
    (by rw [hs2_reg .x21 (by decide) (by decide), hs1_reg .x21 (by decide) (by decide), hx21])
    hs2_x22 (by decide) (by omega) (by omega) (by unfold scratchState; omega)
    (by rw [hMB]; unfold scratchState; omega) (Or.inr (by unfold scratchCompress scratchState; omega))
    (by rw [readDigest_congr s2 s _ (fun k hk => by
          have htn : (BitVec.ofNat 64 (scratchState + offTR + 8 * k) : Word).toNat = scratchState + offTR + 8 * k :=
            word_toNat_ofNat_lt _ (by unfold scratchState offTR; omega)
          rw [hs2_mem _ (by left; rw [htn]; unfold offTR; omega)]
          simp only [MachineState.getMem, hs1_mem]), htrM])
    (by simpa only [Nat.add_zero] using hs2_rt') with
    ⟨s3, hs3_pc, hs3_tr, hs3_reg, hs3_mem, hs3_sim⟩
  -- 464..470: cm1RoundTailInstrs (halve offSavedHalfMsg, inc offSavedRound, x7 := 4)
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs3_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_x3]
  have hs3_half : s3.getMem (BitVec.ofNat 64 (scratchState + 0x358)) = BitVec.ofNat 64 half := by
    have htn : (BitVec.ofNat 64 (scratchState + 0x358) : Word).toNat = scratchState + 0x358 :=
      word_toNat_ofNat_lt _ (by unfold scratchState; omega)
    rw [hs3_mem _ (by right; rw [htn]; unfold scratchCompress scratchState; omega)
                  (by right; rw [htn]; unfold offTR; omega),
        hs2_mem _ (by right; rw [htn]; omega)]
    simp only [MachineState.getMem, hs1_mem]; exact hhalfM
  have hs3_round : s3.getMem (BitVec.ofNat 64 (scratchState + 0x320)) = BitVec.ofNat 64 j := by
    have htn : (BitVec.ofNat 64 (scratchState + 0x320) : Word).toNat = scratchState + 0x320 :=
      word_toNat_ofNat_lt _ (by unfold scratchState; omega)
    rw [hs3_mem _ (by right; rw [htn]; unfold scratchCompress scratchState; omega)
                  (by right; rw [htn]; unfold offTR; omega),
        hs2_mem _ (by right; rw [htn]; omega)]
    simp only [MachineState.getMem, hs1_mem]; exact hround
  have h464 := execute_linear_block (submission.image .check) 464 cm1RoundTailInstrs s3 false
    (check_slice_of_chunk hasSlice_chunkM1RoundB 88 (by decide) (by decide)) hs3_pc
    (by intro i hi; simp only [cm1RoundTailInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1RoundTailInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take, List.foldl, List.getElem_cons_zero, cm1RoundTailInstrs,
            memoryArgumentsValid, memAccess, hs3_x3, signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x358
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1RoundTailInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs3_x3,
            signExtend12_ofNat_lt 0x358 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x358
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1RoundTailInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs3_x3,
            signExtend12_ofNat_lt 0x320 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x320
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl
        · simp only [List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
            cm1RoundTailInstrs, memoryArgumentsValid, memAccess, execInstrBr, getReg_setPC',
            getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs3_x3,
            signExtend12_ofNat_lt 0x320 (by omega), add_ofNat_eq]
          exact memValid_ld_sd scratchState 0x320
            (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) (by unfold scratchState; omega)
        · rfl)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cm1RoundTailInstrs.foldl execInstrBr s3 := ⟨_, rfl⟩
  rw [show cm1RoundTailInstrs.length = 7 from rfl, ← hs4_def] at h464
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 471) := by
    simp only [hs4_def, cm1RoundTailInstrs, List.foldl, execInstrBr, setPC_pc', hs3_pc, pc_add_four]
  have hs4_reg : ∀ rg : Reg, rg ≠ .x6 → rg ≠ .x7 → s4.getReg rg = s3.getReg rg := fun rg h6 h7 => by
    simp only [hs4_def, cm1RoundTailInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', getReg_setMem', ne_eq, h6, h7, not_false_eq_true]
  have hne_hr : (BitVec.ofNat 64 (scratchState + 0x320) : Word) ≠ BitVec.ofNat 64 (scratchState + 0x358) :=
    word_ne_of_nat_ne _ _ (by unfold scratchState; omega) (by unfold scratchState; omega) (by omega)
  have hne_hr' : (BitVec.ofNat 64 (scratchState + offSavedRound) : Word) ≠
      BitVec.ofNat 64 (scratchState + offSavedHalfMsg) := hne_hr
  have hs3_half_m : s3.mem (BitVec.ofNat 64 (scratchState + 0x358)) = BitVec.ofNat 64 half := hs3_half
  have hs3_round_m : s3.mem (BitVec.ofNat 64 (scratchState + 0x320)) = BitVec.ofNat 64 j := hs3_round
  have hsrli : (BitVec.ofNat 64 half : Word) >>> (0x1#6).toNat = BitVec.ofNat 64 (half / 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : half < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : half / 2 < 2 ^ 64)]
    change half >>> 1 = half / 2; rw [Nat.shiftRight_eq_div_pow]
  have hs4_mem_eq : ∀ w : Word,
      s4.getMem w =
        if w = BitVec.ofNat 64 (scratchState + offSavedRound) then BitVec.ofNat 64 (j + 1)
        else if w = BitVec.ofNat 64 (scratchState + offSavedHalfMsg) then BitVec.ofNat 64 (half / 2)
        else s3.getMem w := fun w => by
    change s4.mem w =
      if w = BitVec.ofNat 64 (scratchState + 0x320) then BitVec.ofNat 64 (j + 1)
      else if w = BitVec.ofNat 64 (scratchState + 0x358) then BitVec.ofNat 64 (half / 2)
      else s3.mem w
    simp only [hs4_def, cm1RoundTailInstrs, List.foldl, execInstrBr, MachineState.getMem,
      setPC_mem', setReg_mem', getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true, hs3_x3,
      signExtend12_ofNat_lt 0x358 (by omega), signExtend12_ofNat_lt 0x320 (by omega),
      signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq, setMem_mem_eq,
      hs3_half_m, hsrli, hne_hr, ↓reduceIte, hs3_round_m]
  have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 (j + 1) := by
    simp only [hs4_def, cm1RoundTailInstrs, List.foldl, execInstrBr, MachineState.getMem,
      setPC_mem', setReg_mem', getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_setMem', ne_eq, reduceCtorEq, not_false_eq_true,
      hs3_x3, signExtend12_ofNat_lt 0x358 (by omega), signExtend12_ofNat_lt 0x320 (by omega),
      signExtend12_ofNat_lt 1 (by omega), add_ofNat_eq, setMem_mem_eq,
      hne_hr, ↓reduceIte, hs3_round_m]
  have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 4 := by
    simp only [hs4_def, cm1RoundTailInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 4 (by omega), BitVec.zero_add]
  -- 471: BNE x6 x7 0x1cc0#13 (taken -> 263 if j + 1 < 4; not taken -> 472 if j = 3)
  have hf471 := check_fetch_of_chunk hasSlice_chunkM1RoundB 95 (.BNE .x6 .x7 0x1cc0#13) s4
    (by decide) (by decide) hs4_pc
  have h471 := execute_step_base (submission.image .check) s4 false (.BNE .x6 .x7 0x1cc0#13) hf471 rfl rfl
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = execInstrBr s4 (.BNE .x6 .x7 0x1cc0#13) := ⟨_, rfl⟩
  rw [← hs5_def] at h471
  have hs5_mem : s5.mem = s4.mem := by
    rw [hs5_def]; dsimp only [execInstrBr]; split <;> exact setPC_mem' _ _
  have hs5_reg : ∀ rg : Reg, s5.getReg rg = s4.getReg rg := fun rg => by
    rw [hs5_def]; dsimp only [execInstrBr]; split <;> exact getReg_setPC' _ _ _
  have hbr471 : BitVec.ofNat 64 (0x1000 + 4 * 471) + signExtend13 0x1cc0#13 =
      BitVec.ofNat 64 (0x1000 + 4 * 263) := by decide
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * (if j + 1 < 4 then 263 else 472)) := by
    rw [hs5_def]; simp only [execInstrBr, hs4_x6, hs4_x7, hs4_pc]
    by_cases hlt : j + 1 < 4
    · have hne : (BitVec.ofNat 64 (j + 1) != BitVec.ofNat 64 4) = true := by
        simp only [bne_iff_ne, ne_eq]
        exact word_ne_of_nat_ne _ _ (by omega) (by omega) (by omega)
      rw [if_pos hne, if_pos hlt]; simp only [setPC_pc', hbr471]
    · have hj3 : j + 1 = 4 := by omega
      rw [if_neg hlt, hj3]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc', pc_add_four]
  refine ⟨s5, hs5_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs5_reg, hs4_reg .x25 (by decide) (by decide),
        hs3_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_x25]
  · change readDigest s5 (scratchState + 0x100 + 32 * j) = rtNext
    rw [readDigest_congr s5 s2 _ (fun k hk => by
      have htn : (BitVec.ofNat 64 (scratchState + 0x100 + 32 * j + 8 * k) : Word).toNat =
          scratchState + 0x100 + 32 * j + 8 * k := word_toNat_ofNat_lt _ (by unfold scratchState; omega)
      change s5.mem _ = s2.getMem _
      rw [hs5_mem, show s4.mem _ = s4.getMem _ from rfl, hs4_mem_eq,
          if_neg (word_ne_of_nat_ne _ _ (by unfold scratchState; omega) (by unfold scratchState offSavedRound; omega) (by unfold offSavedRound; omega)),
          if_neg (word_ne_of_nat_ne _ _ (by unfold scratchState; omega) (by unfold scratchState offSavedHalfMsg; omega) (by unfold offSavedHalfMsg; omega)),
          hs3_mem _ (by right; rw [htn]; unfold scratchCompress scratchState; omega)
                    (by right; rw [htn]; unfold offTR; omega)]), hs2_rt']
  · rw [readDigest_congr s5 s3 _ (fun k hk => by
      change s5.mem _ = s3.getMem _
      rw [hs5_mem, show s4.mem _ = s4.getMem _ from rfl, hs4_mem_eq,
          if_neg (word_ne_of_nat_ne _ _ (by unfold scratchState offTR; omega) (by unfold scratchState offSavedRound; omega) (by unfold offTR offSavedRound; omega)),
          if_neg (word_ne_of_nat_ne _ _ (by unfold scratchState offTR; omega) (by unfold scratchState offSavedHalfMsg; omega) (by unfold offTR offSavedHalfMsg; omega))]), hs3_tr]
  · change s5.mem _ = _
    rw [hs5_mem, show s4.mem _ = s4.getMem _ from rfl, hs4_mem_eq]; simp only [↓reduceIte]
  · change s5.mem _ = _
    rw [hs5_mem, show s4.mem _ = s4.getMem _ from rfl, hs4_mem_eq]
    rw [if_neg (Ne.symm hne_hr')]; simp only [↓reduceIte]
  · intro rg h5 h6 h7 h10 h11 h12 h13 h22 h25
    rw [hs5_reg, hs4_reg rg h6 h7, hs3_reg rg h5 h6 h10 h11 h12 h13,
        hs2_reg rg h6 h25, hs1_reg rg h6 h22]
  · intro w hwC hwT hwRT hwR hwH
    change s5.mem w = s.getMem w
    rw [hs5_mem, show s4.mem w = s4.getMem w from rfl, hs4_mem_eq, if_neg hwR, if_neg hwH,
        hs3_mem w hwC hwT, hs2_mem w (by unfold offRT1 at hwRT; exact hwRT)]
    change s1.mem w = s.mem w; rw [hs1_mem]
  · have h02 := exec_comp_pure (submission.image .check) 4 9 13 4 9 13 s s1 s2 .unfinished
      hs1_ex hs2_ex rfl rfl
    have h03 := sim_comp_ps impl (submission.image .check) 13 30 43 13 (29 + COMPRESSION_CYCLES)
      (42 + COMPRESSION_CYCLES) 1 s s2 s3 .unfinished h02 hs3_sim rfl (by omega)
    have h35 := exec_comp_pure (submission.image .check) 7 1 8 7 1 8 s3 s4 s5 .unfinished
      h464 h471 rfl rfl
    exact sim_comp_sp impl (submission.image .check) 43 8 51 (42 + COMPRESSION_CYCLES) 8
      (50 + COMPRESSION_CYCLES) 1 s s3 s5 .unfinished h03 h35 rfl (by omega)

/-! ## 4. Full Single Round `execute_cm1Round_iter` (`263..471`) -/

def checkM1RoundSteps (half : Nat) : Nat :=
  209 + 2 * gfMulStepCount + foldVecStepCount half

def checkM1RoundCycles (half : Nat) : Nat :=
  206 + 3 * COMPRESSION_CYCLES + 2 * gfMulStepCount + foldVecStepCount half

private theorem foldVecScratch_range (w : Word) (h : FoldVecScratch w) :
    scratchState + 64 ≤ w.toNat ∧ w.toNat < scratchState + 1152 := by
  rcases h with ⟨h1, h2⟩ | rfl | rfl | rfl | rfl
  · unfold offTmpA at h1; unfold offTmpB at h2; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA; omega)]; unfold offSavedRA; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA2; omega)]; unfold offSavedRA2; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedL; omega)]; unfold offSavedL; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedR; omega)]; unfold offSavedR; omega

private theorem not_foldVecScratch_of_lt (w : Word) (h : w.toNat < scratchState + 384) :
    ¬ FoldVecScratch w := by
  intro hfv
  rcases hfv with ⟨h1, _⟩ | rfl | rfl | rfl | rfl
  · unfold offTmpA at h1; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA; omega)] at h; unfold offSavedRA at h; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA2; omega)] at h; unfold offSavedRA2 at h; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedL; omega)] at h; unfold offSavedL at h; omega
  · rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedR; omega)] at h; unfold offSavedR at h; omega

private theorem not_foldVecScratch_of_ge (w : Word) (h : scratchState + 1152 ≤ w.toNat) :
    ¬ FoldVecScratch w := fun hfv => by
  have := (foldVecScratch_range w hfv).2; omega

private theorem not_foldVecScratch_saved (off : Nat) (h1 : off ≠ offSavedRA) (h2 : off ≠ offSavedRA2)
    (h3 : off ≠ offSavedL) (h4 : off ≠ offSavedR) (hlo : offTmpB + 32 ≤ off) (hhi : off < 1152) :
    ¬ FoldVecScratch (BitVec.ofNat 64 (scratchState + off)) := by
  intro hfv
  have htn : (BitVec.ofNat 64 (scratchState + off) : Word).toNat = scratchState + off :=
    word_toNat_ofNat_lt _ (by unfold scratchState; omega)
  rcases hfv with ⟨_, hb⟩ | he | he | he | he
  · rw [htn] at hb; omega
  · have ht := congrArg BitVec.toNat he
    rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA; omega)] at ht; omega
  · have ht := congrArg BitVec.toNat he
    rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedRA2; omega)] at ht; omega
  · have ht := congrArg BitVec.toNat he
    rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedL; omega)] at ht; omega
  · have ht := congrArg BitVec.toNat he
    rw [htn, word_toNat_ofNat_lt _ (by unfold scratchState offSavedR; omega)] at ht; omega

theorem execute_cm1Round_iter {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (j half pPtr : Nat) (hj : j < 4) (hpos : 0 < half) (hhalf : half ≤ 8)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 1152 ≤ pPtr) (hpHi : pPtr + 96 ≤ MEMORY_BYTES)
    (tr : Digest) (claim : GF256) (c0 c2 rtNext : Digest) (wVec : Nat → GF256)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 263))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j)
    (hhalfM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 half)
    (htrM : readDigest s (scratchState + offTR) = tr)
    (hclmM : readDigest s (scratchState + offClaim) = claim.bits)
    (hc0M : readDigest s pPtr = c0)
    (hc2M : readDigest s (pPtr + 32) = c2)
    (hrtM : readDigest s (pPtr + 64) = rtNext)
    (hwM : ∀ i < 2 * half, readDigest s (scratchW0 + 32 * i) = (wVec i).bits) :
    let r := combine compress (combine compress tr c0) c2
    let rGF := digestToGF r
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if j + 1 < 4 then 263 else 472)) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + 96) ∧
      readDigest s' (scratchState + offR1 + 32 * j) = r ∧
      readDigest s' (scratchState + offRT1 + 32 * j) = rtNext ∧
      readDigest s' (scratchState + offTR) = combine compress r rtNext ∧
      readDigest s' (scratchState + offClaim) = (scEval claim (digestToGF c0) (digestToGF c2) rGF).bits ∧
      (∀ t < half, readDigest s' (scratchW0 + 32 * t) = (wVec t + rGF * (wVec t + wVec (t + half))).bits) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 (j + 1) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 (half / 2) ∧
      (∀ k < j, readDigest s' (scratchState + offR1 + 32 * k) = readDigest s (scratchState + offR1 + 32 * k)) ∧
      (∀ k < j, readDigest s' (scratchState + offRT1 + 32 * k) = readDigest s (scratchState + offRT1 + 32 * k)) ∧
      (∀ rg : Reg, rg ≠ .x1 → rg ≠ .x5 → rg ≠ .x6 → rg ≠ .x7 → rg ≠ .x10 → rg ≠ .x11 → rg ≠ .x12 →
        rg ≠ .x13 → rg ≠ .x14 → rg ≠ .x15 → rg ≠ .x16 → rg ≠ .x17 → rg ≠ .x20 → rg ≠ .x22 →
        rg ≠ .x25 → rg ≠ .x28 → rg ≠ .x29 → rg ≠ .x30 → rg ≠ .x31 → s'.getReg rg = s.getReg rg) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchW0 ∨ scratchW0 + 512 ≤ w.toNat) →
        (w.toNat < scratchState + 64 ∨ scratchState + 1152 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .check) (checkM1RoundSteps half) s false) =
        pure ⟨.unfinished, s', checkM1RoundCycles half, 3⟩ := by
  intro r rGF
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- Part 1 (263..356)
  rcases execute_cm1Round_part1 impl compress hcomp j pPtr hj hpA hpLo hpHi tr c0 c2 s
    hpc hx3 hx21 hx25 hround htrM hc0M hc2M with
    ⟨s1, hs1_pc, hs1_x25, hs1_tr, hs1_r, hs1_c0, hs1_c2, hs1_c2r, hs1_reg, hs1_mem, hs1_sim⟩
  have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
  have hs1_round : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j := by
    have htn := word_toNat_ofNat_lt (scratchState + offSavedRound) (by unfold scratchState offSavedRound; omega)
    rw [hs1_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offSavedRound; omega)
                  (by right; rw [htn]; unfold offR1 offSavedRound; omega)
                  (by right; rw [htn]; unfold offTR offSavedRound; omega)
                  (by right; rw [htn]; unfold offTmpC offSavedRound; omega)
                  (by left; rw [htn]; unfold offTmpE offSavedRound; omega), hround]
  have hs1_half : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 half := by
    have htn := word_toNat_ofNat_lt (scratchState + offSavedHalfMsg) (by unfold scratchState offSavedHalfMsg; omega)
    rw [hs1_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offSavedHalfMsg; omega)
                  (by right; rw [htn]; unfold offR1 offSavedHalfMsg; omega)
                  (by right; rw [htn]; unfold offTR offSavedHalfMsg; omega)
                  (by right; rw [htn]; unfold offTmpC offSavedHalfMsg; omega)
                  (by left; rw [htn]; unfold offTmpE offSavedHalfMsg; omega), hhalfM]
  have hs1_clm : readDigest s1 (scratchState + offClaim) = claim.bits := by
    rw [readDigest_congr s1 s _ (fun k hk => by
      have htn := word_toNat_ofNat_lt (scratchState + offClaim + 8 * k) (by unfold scratchState offClaim; omega)
      exact hs1_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offClaim; omega)
                      (by right; rw [htn]; unfold offR1 offClaim; omega)
                      (by right; rw [htn]; unfold offTR offClaim; omega)
                      (by left; rw [htn]; unfold offTmpC offClaim; omega)
                      (by left; rw [htn]; unfold offTmpE offClaim; omega)), hclmM]
  have hs1_w : ∀ i < 2 * half, readDigest s1 (scratchW0 + 32 * i) = (wVec i).bits := fun i hi => by
    rw [readDigest_congr s1 s _ (fun k hk => by
      have htn := word_toNat_ofNat_lt (scratchW0 + 32 * i + 8 * k) (by unfold scratchW0; omega)
      exact hs1_mem _ (by right; rw [htn]; unfold scratchCompress scratchW0; omega)
                      (by left; rw [htn]; unfold scratchW0 scratchState offR1; omega)
                      (by left; rw [htn]; unfold scratchW0 scratchState offTR; omega)
                      (by left; rw [htn]; unfold scratchW0 scratchState offTmpC; omega)
                      (by left; rw [htn]; unfold scratchW0 scratchState offTmpE; omega)), hwM i hi]
  -- Part 2 (357..420)
  rcases execute_cm1Round_part2 j half hj hpos hhalf claim (digestToGF c0) (digestToGF c2) rGF wVec s1
    hs1_pc hs1_x3 hs1_round hs1_half hs1_clm hs1_c0 hs1_c2 hs1_r hs1_c2r hs1_w with
    ⟨s2, hs2_pc, hs2_clm, hs2_w, hs2_reg, hs2_mem, hs2_ex⟩
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hs1_x3]
  have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs2_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        hs1_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hx21]
  have hs2_x25 : s2.getReg .x25 = BitVec.ofNat 64 (pPtr + 64) := by
    rw [hs2_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hs1_x25]
  have hs2_round : s2.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 j := by
    have htn := word_toNat_ofNat_lt (scratchState + offSavedRound) (by unfold scratchState offSavedRound; omega)
    rw [hs2_mem _ (by right; rw [htn]; unfold scratchW0 scratchState offSavedRound; omega)
                  (by right; rw [htn]; unfold offClaim offSavedRound; omega)
                  (by right; rw [htn]; unfold offTmpC offSavedRound; omega)
                  (not_foldVecScratch_saved offSavedRound (by decide) (by decide) (by decide) (by decide)
                    (by unfold offTmpB offSavedRound; omega) (by unfold offSavedRound; omega)), hs1_round]
  have hs2_half : s2.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 half := by
    have htn := word_toNat_ofNat_lt (scratchState + offSavedHalfMsg) (by unfold scratchState offSavedHalfMsg; omega)
    rw [hs2_mem _ (by right; rw [htn]; unfold scratchW0 scratchState offSavedHalfMsg; omega)
                  (by right; rw [htn]; unfold offClaim offSavedHalfMsg; omega)
                  (by right; rw [htn]; unfold offTmpC offSavedHalfMsg; omega)
                  (not_foldVecScratch_saved offSavedHalfMsg (by decide) (by decide) (by decide) (by decide)
                    (by unfold offTmpB offSavedHalfMsg; omega) (by unfold offSavedHalfMsg; omega)), hs1_half]
  have hs2_tr : readDigest s2 (scratchState + offTR) = r := by
    rw [readDigest_congr s2 s1 _ (fun k hk => by
      have htn := word_toNat_ofNat_lt (scratchState + offTR + 8 * k) (by unfold scratchState offTR; omega)
      exact hs2_mem _ (by right; rw [htn]; unfold scratchW0 scratchState offTR; omega)
                      (by left; rw [htn]; unfold offTR offClaim; omega)
                      (by left; rw [htn]; unfold offTR offTmpA; omega)
                      (not_foldVecScratch_of_lt _ (by rw [htn]; unfold offTR; omega))), hs1_tr]
  have hs2_rt : readDigest s2 (pPtr + 64) = rtNext := by
    rw [readDigest_congr s2 s _ (fun k hk => by
      have htn := word_toNat_ofNat_lt (pPtr + 64 + 8 * k) (by rw [hMB] at hpHi; omega)
      rw [hs2_mem _ (by right; rw [htn]; unfold scratchW0 scratchState at *; omega)
                    (by right; rw [htn]; unfold offClaim at *; omega)
                    (by right; rw [htn]; unfold offTmpC at *; omega)
                    (not_foldVecScratch_of_ge _ (by rw [htn]; omega)),
          hs1_mem _ (by right; rw [htn]; unfold scratchCompress scratchState at *; omega)
                    (by right; rw [htn]; unfold offR1 at *; omega)
                    (by right; rw [htn]; unfold offTR at *; omega)
                    (by right; rw [htn]; unfold offTmpC at *; omega)
                    (by right; rw [htn]; unfold offTmpE at *; omega)]), hrtM]
  -- Part 3 (421..471)
  rcases execute_cm1Round_part3 impl compress hcomp j half (pPtr + 64) hj hhalf
    (by omega) (by omega) (by omega) r rtNext s2
    hs2_pc hs2_x3 hs2_x21 hs2_x25 hs2_round hs2_half hs2_tr hs2_rt with
    ⟨s3, hs3_pc, hs3_x25, hs3_rt, hs3_tr, hs3_round, hs3_half, hs3_reg, hs3_mem, hs3_sim⟩
  refine ⟨s3, hs3_pc, ?_, ?_, hs3_rt, hs3_tr, ?_, ?_, hs3_round, hs3_half, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs3_x25, show pPtr + 64 + 32 = pPtr + 96 by omega]
  · rw [readDigest_congr s3 s1 _ (fun k hk => by
      have htn := word_toNat_ofNat_lt (scratchState + offR1 + 32 * j + 8 * k) (by unfold scratchState offR1; omega)
      rw [hs3_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offR1; omega)
                    (by left; rw [htn]; unfold offR1 offTR; omega)
                    (by left; rw [htn]; unfold offR1 offRT1; omega)
                    (word_ne_of_nat_ne _ _ (by unfold scratchState offR1; omega) (by unfold scratchState offSavedRound; omega) (by unfold offR1 offSavedRound; omega))
                    (word_ne_of_nat_ne _ _ (by unfold scratchState offR1; omega) (by unfold scratchState offSavedHalfMsg; omega) (by unfold offR1 offSavedHalfMsg; omega)),
          hs2_mem _ (by right; rw [htn]; unfold scratchW0 scratchState offR1; omega)
                    (by left; rw [htn]; unfold offR1 offClaim; omega)
                    (by left; rw [htn]; unfold offR1 offTmpA; omega)
                    (not_foldVecScratch_of_lt _ (by rw [htn]; unfold offR1; omega))]), hs1_r]
  · rw [readDigest_congr s3 s2 _ (fun k hk => by
      have htn := word_toNat_ofNat_lt (scratchState + offClaim + 8 * k) (by unfold scratchState offClaim; omega)
      exact hs3_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offClaim; omega)
                      (by right; rw [htn]; unfold offTR offClaim; omega)
                      (by left; rw [htn]; unfold offClaim offRT1; omega)
                      (word_ne_of_nat_ne _ _ (by unfold scratchState offClaim; omega) (by unfold scratchState offSavedRound; omega) (by unfold offClaim offSavedRound; omega))
                      (word_ne_of_nat_ne _ _ (by unfold scratchState offClaim; omega) (by unfold scratchState offSavedHalfMsg; omega) (by unfold offClaim offSavedHalfMsg; omega))), hs2_clm]
  · intro t ht
    rw [readDigest_congr s3 s2 _ (fun k hk => by
      have htn := word_toNat_ofNat_lt (scratchW0 + 32 * t + 8 * k) (by unfold scratchW0; omega)
      exact hs3_mem _ (by right; rw [htn]; unfold scratchCompress scratchW0; omega)
                      (by left; rw [htn]; unfold scratchW0 scratchState offTR; omega)
                      (by left; rw [htn]; unfold scratchW0 scratchState offRT1; omega)
                      (word_ne_of_nat_ne _ _ (by unfold scratchW0; omega) (by unfold scratchState offSavedRound; omega) (by unfold scratchW0 scratchState offSavedRound; omega))
                      (word_ne_of_nat_ne _ _ (by unfold scratchW0; omega) (by unfold scratchState offSavedHalfMsg; omega) (by unfold scratchW0 scratchState offSavedHalfMsg; omega))), hs2_w t ht]
  · intro k hk
    exact readDigest_congr s3 s _ (fun i hi => by
      have htn := word_toNat_ofNat_lt (scratchState + offR1 + 32 * k + 8 * i) (by unfold scratchState offR1; omega)
      rw [hs3_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offR1; omega)
                    (by left; rw [htn]; unfold offR1 offTR; omega)
                    (by left; rw [htn]; unfold offR1 offRT1; omega)
                    (word_ne_of_nat_ne _ _ (by unfold scratchState offR1; omega) (by unfold scratchState offSavedRound; omega) (by unfold offR1 offSavedRound; omega))
                    (word_ne_of_nat_ne _ _ (by unfold scratchState offR1; omega) (by unfold scratchState offSavedHalfMsg; omega) (by unfold offR1 offSavedHalfMsg; omega)),
          hs2_mem _ (by right; rw [htn]; unfold scratchW0 scratchState offR1; omega)
                    (by left; rw [htn]; unfold offR1 offClaim; omega)
                    (by left; rw [htn]; unfold offR1 offTmpA; omega)
                    (not_foldVecScratch_of_lt _ (by rw [htn]; unfold offR1; omega)),
          hs1_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offR1; omega)
                    (by left; rw [htn]; omega)
                    (by left; rw [htn]; unfold offR1 offTR; omega)
                    (by left; rw [htn]; unfold offR1 offTmpC; omega)
                    (by left; rw [htn]; unfold offR1 offTmpE; omega)])
  · intro k hk
    exact readDigest_congr s3 s _ (fun i hi => by
      have htn := word_toNat_ofNat_lt (scratchState + offRT1 + 32 * k + 8 * i) (by unfold scratchState offRT1; omega)
      rw [hs3_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offRT1; omega)
                    (by right; rw [htn]; unfold offTR offRT1; omega)
                    (by left; rw [htn]; omega)
                    (word_ne_of_nat_ne _ _ (by unfold scratchState offRT1; omega) (by unfold scratchState offSavedRound; omega) (by unfold offRT1 offSavedRound; omega))
                    (word_ne_of_nat_ne _ _ (by unfold scratchState offRT1; omega) (by unfold scratchState offSavedHalfMsg; omega) (by unfold offRT1 offSavedHalfMsg; omega)),
          hs2_mem _ (by right; rw [htn]; unfold scratchW0 scratchState offRT1; omega)
                    (by right; rw [htn]; unfold offClaim offRT1; omega)
                    (by left; rw [htn]; unfold offRT1 offTmpA; omega)
                    (not_foldVecScratch_of_lt _ (by rw [htn]; unfold offRT1; omega)),
          hs1_mem _ (by right; rw [htn]; unfold scratchCompress scratchState offRT1; omega)
                    (by right; rw [htn]; unfold offR1 offRT1; omega)
                    (by right; rw [htn]; unfold offTR offRT1; omega)
                    (by left; rw [htn]; unfold offRT1 offTmpC; omega)
                    (by left; rw [htn]; unfold offRT1 offTmpE; omega)])
  · intro rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h25 h28 h29 h30 h31
    rw [hs3_reg rg h5 h6 h7 h10 h11 h12 h13 h22 h25,
        hs2_reg rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31,
        hs1_reg rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h22 h25 h28 h29 h30 h31]
  · intro w hwC hwW hwS
    have hneR : w ≠ BitVec.ofNat 64 (scratchState + offSavedRound) := fun he => by
      have ht := congrArg BitVec.toNat he
      rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedRound; omega)] at ht
      unfold offSavedRound at ht; omega
    have hneH : w ≠ BitVec.ofNat 64 (scratchState + offSavedHalfMsg) := fun he => by
      have ht := congrArg BitVec.toNat he
      rw [word_toNat_ofNat_lt _ (by unfold scratchState offSavedHalfMsg; omega)] at ht
      unfold offSavedHalfMsg at ht; omega
    have hnfv : ¬ FoldVecScratch w := fun hfv => by
      have hr := foldVecScratch_range w hfv; omega
    have hwE : w.toNat < scratchState + offTmpE ∨ scratchState + offTmpE + 32 ≤ w.toNat := by
      rcases hwS with h | h
      · exact Or.inl (Nat.lt_of_lt_of_le h (by unfold scratchState offTmpE; decide))
      · exact Or.inr (Nat.le_trans (by unfold scratchState offTmpE; decide) h)
    rw [hs3_mem w hwC (by unfold offTR; omega) (by unfold offRT1; omega) hneR hneH,
        hs2_mem w hwW (by unfold offClaim; omega) (by unfold offTmpA offTmpC; omega) hnfv,
        hs1_mem w hwC (by unfold offR1; omega) (by unfold offTR; omega) (by unfold offTmpC; omega) hwE]
  · have h02 := sim_comp_sp impl (submission.image .check) (94 + gfMulStepCount)
      (64 + gfMulStepCount + foldVecStepCount half)
      (158 + 2 * gfMulStepCount + foldVecStepCount half)
      (92 + 2 * COMPRESSION_CYCLES + gfMulStepCount)
      (64 + gfMulStepCount + foldVecStepCount half)
      (156 + 2 * COMPRESSION_CYCLES + 2 * gfMulStepCount + foldVecStepCount half) 2
      s s1 s2 .unfinished hs1_sim hs2_ex
      (by generalize gfMulStepCount = G; generalize foldVecStepCount half = F; omega)
      (by generalize gfMulStepCount = G; generalize foldVecStepCount half = F;
          generalize COMPRESSION_CYCLES = CC; omega)
    unfold checkM1RoundSteps checkM1RoundCycles
    exact sim_comp_ss impl (submission.image .check)
      (158 + 2 * gfMulStepCount + foldVecStepCount half) 51
      (209 + 2 * gfMulStepCount + foldVecStepCount half)
      (156 + 2 * COMPRESSION_CYCLES + 2 * gfMulStepCount + foldVecStepCount half)
      (50 + COMPRESSION_CYCLES)
      (206 + 3 * COMPRESSION_CYCLES + 2 * gfMulStepCount + foldVecStepCount half)
      2 1 3 s s2 s3 .unfinished h02 hs3_sim
      (by generalize gfMulStepCount = G; generalize foldVecStepCount half = F; omega)
      (by generalize gfMulStepCount = G; generalize foldVecStepCount half = F;
          generalize COMPRESSION_CYCLES = CC; omega) rfl

/-! ## 5. Final Check (`472..488`): `zeta' * w4 == claim4` and `x20 := 0` -/

private def cm1FinalMulArgsInstrs : List Instr :=
  [.ADDI .x10 .x3 0x160#12, .ADDI .x11 .x0 0x400#12, .ADDI .x12 .x3 0x1c0#12]

private def cm1FinalCmpImms : Fin 4 → BitVec 13 :=
  ![0x6b4#13, 0x6a8#13, 0x69c#13, 0x690#13]

private theorem execute_check_m1_final (zeta' w4 claim4 : GF256) (fuel : Nat) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 472))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hzeta : readDigest s (scratchState + offZeta) = zeta'.bits)
    (hw4 : readDigest s scratchW0 = w4.bits)
    (hclm : readDigest s (scratchState + offClaim) = claim4.bits) :
    (zeta' * w4 = claim4 →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 489) ∧
        s'.getReg .x20 = BitVec.ofNat 64 0 ∧
        (∀ rg : Reg, rg ≠ .x1 → rg ≠ .x5 → rg ≠ .x6 → rg ≠ .x7 → rg ≠ .x10 → rg ≠ .x11 → rg ≠ .x12 →
          rg ≠ .x13 → rg ≠ .x14 → rg ≠ .x15 → rg ≠ .x16 → rg ≠ .x17 → rg ≠ .x20 → rg ≠ .x22 →
          rg ≠ .x28 → rg ≠ .x29 → rg ≠ .x30 → rg ≠ .x31 → s'.getReg rg = s.getReg rg) ∧
        (∀ w : Word, (w.toNat < scratchState + offTmpC ∨ scratchState + offTmpC + 32 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        execute (submission.image .check) (17 + gfMulStepCount) s false =
          pure ⟨.unfinished, s', 17 + gfMulStepCount, 0⟩) ∧
    (zeta' * w4 ≠ claim4 →
      ∃ s' cy, cy ≤ 19 + gfMulStepCount ∧
        execute (submission.image .check) (19 + gfMulStepCount + fuel) s false =
          pure ⟨.failure, s', cy, 0⟩) := by
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- 472..474: cm1FinalMulArgsInstrs
  have h472 := execute_linear_block (submission.image .check) 472 cm1FinalMulArgsInstrs s false
    (check_slice_of_chunk hasSlice_chunkM1RoundB 96 (by decide) (by decide)) hpc
    (by intro i hi; simp only [cm1FinalMulArgsInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [cm1FinalMulArgsInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cm1FinalMulArgsInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [show cm1FinalMulArgsInstrs.length = 3 from rfl, ← hs1_def] at h472
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 475) := by
    simp only [hs1_def, cm1FinalMulArgsInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, cm1FinalMulArgsInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ rg : Reg, rg ≠ .x10 → rg ≠ .x11 → rg ≠ .x12 → s1.getReg rg = s.getReg rg :=
    fun rg h10 h11 h12 => by
      simp only [hs1_def, cm1FinalMulArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_setReg_ne', ne_eq, h10, h11, h12, not_false_eq_true]
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 (scratchState + 0x160) := by
    simp only [hs1_def, cm1FinalMulArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, signExtend12_ofNat_lt 0x160 (by omega), add_ofNat_eq]
  have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 scratchW0 := by
    simp only [hs1_def, cm1FinalMulArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0x400 (by omega), BitVec.zero_add]; rfl
  have hs1_x12 : s1.getReg .x12 = BitVec.ofNat 64 (scratchState + 0x1c0) := by
    simp only [hs1_def, cm1FinalMulArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
      hx3, signExtend12_ofNat_lt 0x1c0 (by omega), add_ofNat_eq]
  -- 475: JAL x1 0x720#21 -> gfMulSub (931), ret 476
  rcases execute_jal_check_gfMul 475 (scratchState + 0x160) scratchW0 (scratchState + 0x1c0)
    0x720#21 s1
    (check_fetch_of_chunk hasSlice_chunkM1RoundB 99 _ _ (by decide) (by decide) hs1_pc)
    (by decide) (by omega) hs1_pc hs1_x10 hs1_x11 hs1_x12
    (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
    (by unfold scratchW0; omega) (by rw [hMB]; unfold scratchW0; omega)
    (by unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega) with
    ⟨s2, hs2_pc, hs2_mul, hs2_reg, hs2_mem, hs2_ex⟩
  have hs2_tmpC : readDigest s2 (scratchState + 0x1c0) = (zeta' * w4).bits := by
    rw [hs2_mul]
    have ha : readDigest s1 (scratchState + 0x160) = zeta'.bits := by
      rw [readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem])]; exact hzeta
    have hb : readDigest s1 scratchW0 = w4.bits := by
      rw [readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem]), hw4]
    rw [ha, hb]
  have hs2_clm : readDigest s2 (scratchState + 0xe0) = claim4.bits := by
    rw [readDigest_congr s2 s _ (fun k hk => by
      have htn := word_toNat_ofNat_lt (scratchState + 0xe0 + 8 * k) (by unfold scratchState; omega)
      rw [hs2_mem _ (by left; rw [htn]; omega)]
      simp only [MachineState.getMem, hs1_mem])]; exact hclm
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide),
        hs1_reg .x3 (by decide) (by decide) (by decide), hx3]
  have h02 := exec_comp_pure (submission.image .check) 3 (1 + gfMulStepCount) (4 + gfMulStepCount)
    3 (1 + gfMulStepCount) (4 + gfMulStepCount) s s1 s2 .unfinished h472 hs2_ex
    (by generalize gfMulStepCount = G; omega) (by generalize gfMulStepCount = G; omega)
  -- 476..487: cmpDigestOrReject offTmpC vs offClaim
  rcases execute_check_cmpDigest 476 .x3 .x3 0x1c0 0xe0 scratchState scratchState cm1FinalCmpImms s2 fuel
    (check_slice_of_chunk hasSlice_chunkM1RoundB 100 (by decide) (by decide))
    hs2_pc hs2_x3 hs2_x3 (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by unfold scratchState; omega) (by unfold scratchState; omega)
    (by omega) (by omega) (by rw [hMB]; unfold scratchState; omega) (by rw [hMB]; unfold scratchState; omega)
    (fun k => by fin_cases k <;> decide) with ⟨hcmp_eq, hcmp_ne⟩
  constructor
  · intro heq
    rcases hcmp_eq (by rw [hs2_tmpC, hs2_clm, heq]) with ⟨s3, hs3_pc, hs3_mem, hs3_reg, hs3_ex⟩
    -- 488: ADDI x20 x0 0
    have hf488 := check_fetch_of_chunk hasSlice_chunkM1RoundB 112 (.ADDI .x20 .x0 0x0#12) s3
      (by decide) (by decide) hs3_pc
    have h488 := execute_step_base (submission.image .check) s3 false (.ADDI .x20 .x0 0x0#12) hf488 rfl rfl
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = execInstrBr s3 (.ADDI .x20 .x0 0x0#12) := ⟨_, rfl⟩
    rw [← hs4_def] at h488
    refine ⟨s4, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs4_def]; simp only [execInstrBr, setPC_pc', hs3_pc, pc_add_four]
    · rw [hs4_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0', ne_eq,
        reduceCtorEq, not_false_eq_true, signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]
    · intro rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31
      rw [hs4_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ h20]
      rw [hs3_reg rg h6 h7,
          hs2_reg rg h1 h5 h6 h7 h13 h14 h15 h16 h17 h22 h28 h29 h30 h31,
          hs1_reg rg h10 h11 h12]
    · intro w hw
      rw [hs4_def]; change (execInstrBr s3 (.ADDI .x20 .x0 0x0#12)).mem w = s.getMem w
      simp only [execInstrBr, setPC_mem', setReg_mem', hs3_mem]
      rw [show s2.mem w = s2.getMem w from rfl, hs2_mem w (by unfold offTmpC at hw; exact hw)]
      change s1.mem w = s.mem w; rw [hs1_mem]
    · have h24 := exec_comp_pure (submission.image .check) 12 1 13 12 1 13 s2 s3 s4 .unfinished
        hs3_ex h488 rfl rfl
      exact exec_comp_pure (submission.image .check) (4 + gfMulStepCount) 13 (17 + gfMulStepCount)
        (4 + gfMulStepCount) 13 (17 + gfMulStepCount) s s2 s4 .unfinished h02 h24
        (by generalize gfMulStepCount = G; omega) (by generalize gfMulStepCount = G; omega)
  · intro hne
    have hbits : readDigest s2 (scratchState + 0x1c0) ≠ readDigest s2 (scratchState + 0xe0) := by
      rw [hs2_tmpC, hs2_clm]; intro he
      cases h1 : zeta' * w4 with | mk b1 =>
      cases h2 : claim4 with | mk b2 =>
      rw [h1, h2] at he; exact hne (by rw [h1, h2]; exact congrArg GF256.mk he)
    rcases hcmp_ne hbits with ⟨s3, cy, hcy, hs3_ex⟩
    refine ⟨s3, (4 + gfMulStepCount) + cy, by generalize gfMulStepCount = G; omega, ?_⟩
    exact exec_comp_pure (submission.image .check) (4 + gfMulStepCount) (15 + fuel)
      (19 + gfMulStepCount + fuel) (4 + gfMulStepCount) cy (4 + gfMulStepCount + cy)
      s s2 s3 .failure h02 hs3_ex (by generalize gfMulStepCount = G; omega) rfl

/-! ## 6. Top-Level `execute_check_m1_rounds` (`263..488`) -/

def checkM1AllRoundsSteps : Nat :=
  checkM1RoundSteps 8 + checkM1RoundSteps 4 + checkM1RoundSteps 2 + checkM1RoundSteps 1

def checkM1AllRoundsCycles : Nat :=
  checkM1RoundCycles 8 + checkM1RoundCycles 4 + checkM1RoundCycles 2 + checkM1RoundCycles 1

def checkM1RoundsPassSteps : Nat := checkM1AllRoundsSteps + (17 + gfMulStepCount)
def checkM1RoundsPassCycles : Nat := checkM1AllRoundsCycles + (17 + gfMulStepCount)
def checkM1RoundsFailMaxCycles : Nat := checkM1AllRoundsCycles + (19 + gfMulStepCount)

/-- Helper connecting `foldVecSub`'s update rule to `bfFoldMsg`. -/
private theorem bfFoldMsg_apply (j : Nat) (hj : j < 4) (m : Fin (bfMsgLen j) → GF256) (r : GF256)
    (t : Nat) (ht : t < bfMsgLen (j + 1)) :
    bfFoldMsg j hj m r ⟨t, ht⟩ =
      m ⟨t, by have h2 : bfMsgLen j = 2 * bfMsgLen (j + 1) := bfRadius_succ_double j hj; omega⟩ +
        r * (m ⟨t, by have h2 : bfMsgLen j = 2 * bfMsgLen (j + 1) := bfRadius_succ_double j hj; omega⟩ +
             m ⟨t + bfMsgLen (j + 1), by have h2 : bfMsgLen j = 2 * bfMsgLen (j + 1) := bfRadius_succ_double j hj; omega⟩) :=
  rfl

/-- Top-level execution spec for Mode 1 sumcheck rounds + final check (`263..488`):
reads the 12 round digests (`c00, c02, rt1, c10, c12, rt2, c20, c22, rt3, c30, c32, zeta'`)
starting at `pfBase`, runs all 4 sumcheck rounds (12 oracle calls), folds `W0` to
`bfFold4Msg W0 r1 r2 r3 r4`, and checks `zeta' * w4 = claim4`. -/
theorem execute_check_m1_rounds {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (pfBase fuel : Nat)
    (hpA : pfBase % 8 = 0) (hpLo : scratchState + 1152 ≤ pfBase) (hpHi : pfBase + 384 ≤ MEMORY_BYTES)
    (gammaD : Digest) (claim0 : GF256) (W0 : Fin 16 → GF256)
    (c00 c02 rt1 c10 c12 rt2 c20 c22 rt3 c30 c32 zeta' : Digest)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 263))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pfBase)
    (hround : s.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 0)
    (hhalf : s.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 8)
    (htrM : readDigest s (scratchState + offTR) = gammaD)
    (hclmM : readDigest s (scratchState + offClaim) = claim0.bits)
    (hw0M : ∀ b : Fin 16, readDigest s (scratchW0 + 32 * b.val) = (W0 b).bits)
    (hc00 : readDigest s pfBase = c00)
    (hc02 : readDigest s (pfBase + 32) = c02)
    (hrt1 : readDigest s (pfBase + 64) = rt1)
    (hc10 : readDigest s (pfBase + 96) = c10)
    (hc12 : readDigest s (pfBase + 128) = c12)
    (hrt2 : readDigest s (pfBase + 160) = rt2)
    (hc20 : readDigest s (pfBase + 192) = c20)
    (hc22 : readDigest s (pfBase + 224) = c22)
    (hrt3 : readDigest s (pfBase + 256) = rt3)
    (hc30 : readDigest s (pfBase + 288) = c30)
    (hc32 : readDigest s (pfBase + 320) = c32)
    (hzeta : readDigest s (pfBase + 352) = zeta') :
    let r1 := combine compress (combine compress gammaD c00) c02
    let st1 := combine compress r1 rt1
    let r2 := combine compress (combine compress st1 c10) c12
    let st2 := combine compress r2 rt2
    let r3 := combine compress (combine compress st2 c20) c22
    let st3 := combine compress r3 rt3
    let r4 := combine compress (combine compress st3 c30) c32
    let trFinal := combine compress r4 zeta'
    let claim1 := scEval claim0 (digestToGF c00) (digestToGF c02) (digestToGF r1)
    let claim2 := scEval claim1 (digestToGF c10) (digestToGF c12) (digestToGF r2)
    let claim3 := scEval claim2 (digestToGF c20) (digestToGF c22) (digestToGF r3)
    let claim4 := scEval claim3 (digestToGF c30) (digestToGF c32) (digestToGF r4)
    let w4 := bfFold4Msg W0 (digestToGF r1) (digestToGF r2) (digestToGF r3) (digestToGF r4)
    (digestToGF zeta' * w4 = claim4 →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 489) ∧
        s'.getReg .x20 = BitVec.ofNat 64 0 ∧
        s'.getReg .x25 = BitVec.ofNat 64 (pfBase + 384) ∧
        readDigest s' (scratchState + offR1) = r1 ∧
        readDigest s' (scratchState + offR2) = r2 ∧
        readDigest s' (scratchState + offR3) = r3 ∧
        readDigest s' (scratchState + offR4) = r4 ∧
        readDigest s' (scratchState + offRT1) = rt1 ∧
        readDigest s' (scratchState + offRT2) = rt2 ∧
        readDigest s' (scratchState + offRT3) = rt3 ∧
        readDigest s' (scratchState + offZeta) = zeta' ∧
        readDigest s' (scratchState + offTR) = trFinal ∧
        (∀ rg : Reg, rg ≠ .x1 → rg ≠ .x5 → rg ≠ .x6 → rg ≠ .x7 → rg ≠ .x10 → rg ≠ .x11 → rg ≠ .x12 →
          rg ≠ .x13 → rg ≠ .x14 → rg ≠ .x15 → rg ≠ .x16 → rg ≠ .x17 → rg ≠ .x20 → rg ≠ .x22 →
          rg ≠ .x25 → rg ≠ .x28 → rg ≠ .x29 → rg ≠ .x30 → rg ≠ .x31 → s'.getReg rg = s.getReg rg) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (w.toNat < scratchW0 ∨ scratchW0 + 512 ≤ w.toNat) →
          (w.toNat < scratchState + 64 ∨ scratchState + 1152 ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .check) checkM1RoundsPassSteps s false) =
          pure ⟨.unfinished, s', checkM1RoundsPassCycles, 12⟩) ∧
    (digestToGF zeta' * w4 ≠ claim4 →
      ∃ s' cy, cy ≤ checkM1RoundsFailMaxCycles ∧
        simulateQ impl (execute (submission.image .check)
            (checkM1AllRoundsSteps + (19 + gfMulStepCount + fuel)) s false) =
          pure ⟨.failure, s', cy, 12⟩) := by
  intro r1 st1 r2 st2 r3 st3 r4 trFinal claim1 claim2 claim3 claim4 w4
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  let W1 := bfFoldMsg 0 (by omega) W0 (digestToGF r1)
  let W2 := bfFoldMsg 1 (by omega) W1 (digestToGF r2)
  let W3 := bfFoldMsg 2 (by omega) W2 (digestToGF r3)
  let W4 := bfFoldMsg 3 (by omega) W3 (digestToGF r4)
  -- Helper: memory at pfBase + off is preserved by any round
  have hpf_pres : ∀ (sa sb : MachineState) (off : Nat), off + 32 ≤ 384 →
      (∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchW0 ∨ scratchW0 + 512 ≤ w.toNat) →
        (w.toNat < scratchState + 64 ∨ scratchState + 1152 ≤ w.toNat) →
        sb.getMem w = sa.getMem w) →
      readDigest sb (pfBase + off) = readDigest sa (pfBase + off) := fun sa sb off hoff hmem =>
    readDigest_congr sb sa _ (fun k hk => by
      have htn := word_toNat_ofNat_lt (pfBase + off + 8 * k) (by rw [hMB] at hpHi; omega)
      exact hmem _ (by right; rw [htn]; unfold scratchCompress scratchState at *; omega)
                   (by right; rw [htn]; unfold scratchW0 scratchState at *; omega)
                   (by right; rw [htn]; omega))
  -- Round 0 (j = 0, half = 8)
  let wVec0 : Nat → GF256 := fun i => if hi : i < 16 then W0 ⟨i, hi⟩ else 0
  rcases execute_cm1Round_iter impl compress hcomp 0 8 pfBase (by omega) (by omega) (by omega)
    hpA hpLo (by omega) gammaD claim0 c00 c02 rt1 wVec0 s hpc hx3 hx21 hx25 hround hhalf htrM hclmM
    hc00 hc02 hrt1 (fun i hi => by simp only [wVec0, dif_pos hi]; exact hw0M ⟨i, hi⟩) with
    ⟨s1, hs1_pc, hs1_x25, hs1_r1, hs1_rt1, hs1_tr, hs1_clm, hs1_w, hs1_rnd, hs1_hf, _, _,
      hs1_reg, hs1_mem, hs1_sim⟩
  rw [if_pos (by omega : 0 + 1 < 4)] at hs1_pc
  simp only [Nat.add_zero, Nat.mul_zero] at hs1_r1 hs1_rt1
  have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
  have hs1_x21 : s1.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs1_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx21]
  -- Round 1 (j = 1, half = 4)
  let wVec1 : Nat → GF256 := fun i => if hi : i < 8 then W1 ⟨i, hi⟩ else 0
  have hs1_w1 : ∀ i < 2 * 4, readDigest s1 (scratchW0 + 32 * i) = (wVec1 i).bits := fun i hi => by
    rw [hs1_w i (by omega)]
    simp only [wVec1, dif_pos hi, W1, bfFoldMsg_apply 0 (by omega) W0 (digestToGF r1) i hi]
    simp only [wVec0, dif_pos (by omega : i < 16), dif_pos (by omega : i + 8 < 16)]; rfl
  rcases execute_cm1Round_iter impl compress hcomp 1 4 (pfBase + 96) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) st1 claim1 c10 c12 rt2 wVec1 s1 hs1_pc hs1_x3 hs1_x21 hs1_x25
    hs1_rnd hs1_hf hs1_tr hs1_clm
    (by rw [hpf_pres s s1 96 (by omega) hs1_mem, hc10])
    (by rw [show pfBase + 96 + 32 = pfBase + 128 by omega, hpf_pres s s1 128 (by omega) hs1_mem, hc12])
    (by rw [show pfBase + 96 + 64 = pfBase + 160 by omega, hpf_pres s s1 160 (by omega) hs1_mem, hrt2])
    hs1_w1 with
    ⟨s2, hs2_pc, hs2_x25, hs2_r2, hs2_rt2, hs2_tr, hs2_clm, hs2_w, hs2_rnd, hs2_hf, hs2_prevR, hs2_prevRT,
      hs2_reg, hs2_mem, hs2_sim⟩
  rw [if_pos (by omega : 1 + 1 < 4)] at hs2_pc
  have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_x3]
  have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs2_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_x21]
  -- Round 2 (j = 2, half = 2)
  let wVec2 : Nat → GF256 := fun i => if hi : i < 4 then W2 ⟨i, hi⟩ else 0
  have hs2_w2 : ∀ i < 2 * 2, readDigest s2 (scratchW0 + 32 * i) = (wVec2 i).bits := fun i hi => by
    rw [hs2_w i (by omega)]
    simp only [wVec2, dif_pos hi, W2, bfFoldMsg_apply 1 (by omega) W1 (digestToGF r2) i hi]
    simp only [wVec1, dif_pos (by omega : i < 8), dif_pos (by omega : i + 4 < 8)]; rfl
  rcases execute_cm1Round_iter impl compress hcomp 2 2 (pfBase + 192) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) st2 claim2 c20 c22 rt3 wVec2 s2 hs2_pc hs2_x3 hs2_x21
    (by rw [hs2_x25, show pfBase + 96 + 96 = pfBase + 192 by omega])
    hs2_rnd hs2_hf hs2_tr hs2_clm
    (by rw [hpf_pres s1 s2 192 (by omega) hs2_mem, hpf_pres s s1 192 (by omega) hs1_mem, hc20])
    (by rw [show pfBase + 192 + 32 = pfBase + 224 by omega,
            hpf_pres s1 s2 224 (by omega) hs2_mem, hpf_pres s s1 224 (by omega) hs1_mem, hc22])
    (by rw [show pfBase + 192 + 64 = pfBase + 256 by omega,
            hpf_pres s1 s2 256 (by omega) hs2_mem, hpf_pres s s1 256 (by omega) hs1_mem, hrt3])
    hs2_w2 with
    ⟨s3, hs3_pc, hs3_x25, hs3_r3, hs3_rt3, hs3_tr, hs3_clm, hs3_w, hs3_rnd, hs3_hf, hs3_prevR, hs3_prevRT,
      hs3_reg, hs3_mem, hs3_sim⟩
  rw [if_pos (by omega : 2 + 1 < 4)] at hs3_pc
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs3_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_x3]
  have hs3_x21 : s3.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs3_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_x21]
  -- Round 3 (j = 3, half = 1)
  let wVec3 : Nat → GF256 := fun i => if hi : i < 2 then W3 ⟨i, hi⟩ else 0
  have hs3_w3 : ∀ i < 2 * 1, readDigest s3 (scratchW0 + 32 * i) = (wVec3 i).bits := fun i hi => by
    rw [hs3_w i (by omega)]
    simp only [wVec3, dif_pos hi, W3, bfFoldMsg_apply 2 (by omega) W2 (digestToGF r3) i hi]
    simp only [wVec2, dif_pos (by omega : i < 4), dif_pos (by omega : i + 2 < 4)]; rfl
  rcases execute_cm1Round_iter impl compress hcomp 3 1 (pfBase + 288) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) st3 claim3 c30 c32 zeta' wVec3 s3 hs3_pc hs3_x3 hs3_x21
    (by rw [hs3_x25, show pfBase + 192 + 96 = pfBase + 288 by omega])
    hs3_rnd hs3_hf hs3_tr hs3_clm
    (by rw [hpf_pres s2 s3 288 (by omega) hs3_mem, hpf_pres s1 s2 288 (by omega) hs2_mem,
            hpf_pres s s1 288 (by omega) hs1_mem, hc30])
    (by rw [show pfBase + 288 + 32 = pfBase + 320 by omega,
            hpf_pres s2 s3 320 (by omega) hs3_mem, hpf_pres s1 s2 320 (by omega) hs2_mem,
            hpf_pres s s1 320 (by omega) hs1_mem, hc32])
    (by rw [show pfBase + 288 + 64 = pfBase + 352 by omega,
            hpf_pres s2 s3 352 (by omega) hs3_mem, hpf_pres s1 s2 352 (by omega) hs2_mem,
            hpf_pres s s1 352 (by omega) hs1_mem, hzeta])
    hs3_w3 with
    ⟨s4, hs4_pc, hs4_x25, hs4_r4, hs4_zeta, hs4_tr, hs4_clm, hs4_w, _, _, hs4_prevR, hs4_prevRT,
      hs4_reg, hs4_mem, hs4_sim⟩
  rw [if_neg (by omega : ¬ 3 + 1 < 4)] at hs4_pc
  have hs4_x3 : s4.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [hs4_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_x3]
  have hs4_w4 : readDigest s4 scratchW0 = w4.bits := by
    have h0 := hs4_w 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [h0]
    have hw4_eq : w4 = W4 ⟨0, by unfold bfMsgLen; decide⟩ := rfl
    rw [hw4_eq]
    simp only [W4, bfFoldMsg_apply 3 (by omega) W3 (digestToGF r4) 0 (by unfold bfMsgLen; decide)]
    simp only [wVec3, dif_pos (by omega : 0 < 2), dif_pos (by omega : 0 + 1 < 2)]; rfl
  have hs4_zeta' : readDigest s4 (scratchState + offZeta) = zeta' := by
    rw [show scratchState + offZeta = scratchState + offRT1 + 32 * 3 by unfold offZeta offRT1; omega]
    exact hs4_zeta
  -- Compose 4 rounds (12 oracle calls)
  have h02 := sim_comp_ss impl (submission.image .check)
    (checkM1RoundSteps 8) (checkM1RoundSteps 4) (checkM1RoundSteps 8 + checkM1RoundSteps 4)
    (checkM1RoundCycles 8) (checkM1RoundCycles 4) (checkM1RoundCycles 8 + checkM1RoundCycles 4)
    3 3 6 s s1 s2 .unfinished hs1_sim hs2_sim rfl rfl rfl
  have h03 := sim_comp_ss impl (submission.image .check)
    (checkM1RoundSteps 8 + checkM1RoundSteps 4) (checkM1RoundSteps 2)
    (checkM1RoundSteps 8 + checkM1RoundSteps 4 + checkM1RoundSteps 2)
    (checkM1RoundCycles 8 + checkM1RoundCycles 4) (checkM1RoundCycles 2)
    (checkM1RoundCycles 8 + checkM1RoundCycles 4 + checkM1RoundCycles 2)
    6 3 9 s s2 s3 .unfinished h02 hs3_sim rfl rfl rfl
  have h04 : simulateQ impl (execute (submission.image .check) checkM1AllRoundsSteps s false) =
      pure ⟨.unfinished, s4, checkM1AllRoundsCycles, 12⟩ :=
    sim_comp_ss impl (submission.image .check)
      (checkM1RoundSteps 8 + checkM1RoundSteps 4 + checkM1RoundSteps 2) (checkM1RoundSteps 1)
      checkM1AllRoundsSteps
      (checkM1RoundCycles 8 + checkM1RoundCycles 4 + checkM1RoundCycles 2) (checkM1RoundCycles 1)
      checkM1AllRoundsCycles
      9 3 12 s s3 s4 .unfinished h03 hs4_sim rfl rfl rfl
  -- Final check (472..488)
  rcases execute_check_m1_final (digestToGF zeta') w4 claim4 fuel s4 hs4_pc hs4_x3
    hs4_zeta' hs4_w4 hs4_clm with ⟨hfin_ok, hfin_fail⟩
  -- Collect r1..r4 and rt1..rt3 at s4
  have hs4_r1 : readDigest s4 (scratchState + offR1) = r1 := by
    have h4 := hs4_prevR 0 (by omega); have h3 := hs3_prevR 0 (by omega); have h2 := hs2_prevR 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h4 h3 h2; rw [h4, h3, h2, hs1_r1]
  have hs4_r2 : readDigest s4 (scratchState + offR2) = r2 := by
    rw [show scratchState + offR2 = scratchState + offR1 + 32 * 1 by unfold offR2 offR1; omega]
    rw [hs4_prevR 1 (by omega), hs3_prevR 1 (by omega), hs2_r2]
  have hs4_r3 : readDigest s4 (scratchState + offR3) = r3 := by
    rw [show scratchState + offR3 = scratchState + offR1 + 32 * 2 by unfold offR3 offR1; omega]
    rw [hs4_prevR 2 (by omega), hs3_r3]
  have hs4_r4' : readDigest s4 (scratchState + offR4) = r4 := by
    rw [show scratchState + offR4 = scratchState + offR1 + 32 * 3 by unfold offR4 offR1; omega]; exact hs4_r4
  have hs4_rt1 : readDigest s4 (scratchState + offRT1) = rt1 := by
    have h4 := hs4_prevRT 0 (by omega); have h3 := hs3_prevRT 0 (by omega); have h2 := hs2_prevRT 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h4 h3 h2; rw [h4, h3, h2, hs1_rt1]
  have hs4_rt2 : readDigest s4 (scratchState + offRT2) = rt2 := by
    rw [show scratchState + offRT2 = scratchState + offRT1 + 32 * 1 by unfold offRT2 offRT1; omega]
    rw [hs4_prevRT 1 (by omega), hs3_prevRT 1 (by omega), hs2_rt2]
  have hs4_rt3 : readDigest s4 (scratchState + offRT3) = rt3 := by
    rw [show scratchState + offRT3 = scratchState + offRT1 + 32 * 2 by unfold offRT3 offRT1; omega]
    rw [hs4_prevRT 2 (by omega), hs3_rt3]
  constructor
  · intro heq
    rcases hfin_ok heq with ⟨s5, hs5_pc, hs5_x20, hs5_reg, hs5_mem, hs5_ex⟩
    have hpres_lo : ∀ off, off + 32 ≤ offTmpC →
        readDigest s5 (scratchState + off) = readDigest s4 (scratchState + off) := fun off hoff =>
      readDigest_congr s5 s4 _ (fun k hk => hs5_mem _ (by
        left; rw [word_toNat_ofNat_lt _ (by unfold scratchState offTmpC at *; omega)]; omega))
    refine ⟨s5, hs5_pc, hs5_x20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs5_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4_x25, show pfBase + 288 + 96 = pfBase + 384 by omega]
    · rw [hpres_lo offR1 (by unfold offR1 offTmpC; omega), hs4_r1]
    · rw [hpres_lo offR2 (by unfold offR2 offTmpC; omega), hs4_r2]
    · rw [hpres_lo offR3 (by unfold offR3 offTmpC; omega), hs4_r3]
    · rw [hpres_lo offR4 (by unfold offR4 offTmpC; omega), hs4_r4']
    · rw [hpres_lo offRT1 (by unfold offRT1 offTmpC; omega), hs4_rt1]
    · rw [hpres_lo offRT2 (by unfold offRT2 offTmpC; omega), hs4_rt2]
    · rw [hpres_lo offRT3 (by unfold offRT3 offTmpC; omega), hs4_rt3]
    · rw [hpres_lo offZeta (by unfold offZeta offTmpC; omega), hs4_zeta']
    · rw [hpres_lo offTR (by unfold offTR offTmpC; omega), hs4_tr]
    · intro rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h25 h28 h29 h30 h31
      rw [hs5_reg rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31,
          hs4_reg rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h25 h28 h29 h30 h31,
          hs3_reg rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h25 h28 h29 h30 h31,
          hs2_reg rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h25 h28 h29 h30 h31,
          hs1_reg rg h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h25 h28 h29 h30 h31]
    · intro w hwC hwW hwS
      rw [hs5_mem w (by unfold offTmpC; omega),
          hs4_mem w hwC hwW hwS, hs3_mem w hwC hwW hwS,
          hs2_mem w hwC hwW hwS, hs1_mem w hwC hwW hwS]
    · exact sim_comp_sp impl (submission.image .check) checkM1AllRoundsSteps (17 + gfMulStepCount)
        checkM1RoundsPassSteps checkM1AllRoundsCycles (17 + gfMulStepCount) checkM1RoundsPassCycles 12
        s s4 s5 .unfinished h04 hs5_ex rfl rfl
  · intro hne
    rcases hfin_fail hne with ⟨s5, cy, hcy, hs5_ex⟩
    refine ⟨s5, checkM1AllRoundsCycles + cy, by unfold checkM1RoundsFailMaxCycles; omega, ?_⟩
    exact sim_comp_sp impl (submission.image .check) checkM1AllRoundsSteps (19 + gfMulStepCount + fuel)
      (checkM1AllRoundsSteps + (19 + gfMulStepCount + fuel))
      checkM1AllRoundsCycles cy (checkM1AllRoundsCycles + cy) 12 s s4 s5 .failure h04 hs5_ex rfl rfl

end CommitGolfCandidate.CheckMode1Rounds
