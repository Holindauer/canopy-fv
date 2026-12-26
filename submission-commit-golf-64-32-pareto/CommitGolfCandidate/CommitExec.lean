import CommitGolfCandidate.VcrSubCoset
import CommitGolfCandidate.VcrSubEncode
import CommitGolfCandidate.WriteMemory
import CommitGolfCandidate.CountingCoins
import CommitGolfCandidate.Model

/-!
# RV64IM Execution Refinement of `submission.image .commit`

Proves the complete execution, cycle count, oracle query count, and cryptographic
postcondition (`CommittedState`) of the actual Canopy sumcheck-based VCR `commit`
program (`commitCode 24`, 352 instructions):
1. Samples `2^24` uniform 256-bit salts via `RANDOM` (`x5 = 2`) into `trapdoor + 64 * 2^24`.
2. Hashes all `2^24` message leaves with their salts via `leafSubroutine` (`8 * 2^24` calls).
3. Builds the bottom Merkle forest `heap[2^24 - 1 .. 16]` (`2^24 - 16` calls).
4. Copies the 16 cap roots `heap[16..31]` to `scratchY0`, encodes `c_0 = bfEncode 0 y`
   via `bfEncode0Sub` (`0` calls), builds the 32-leaf coset-pair Merkle tree `MT_top`
   via `cosetTreeSub 32` (`63` calls), copies `MT_top[1]` to `layout.commitment`, and halts
   with `Exit.success`.

Total resources:
- Steps: `169 * 2^24 + 834063` (within `submission.steps .commit = 512 * 2^24 + 2097152`)
- Cycles: `236 * 2^24 + 834392 = 3960257368`
- Public oracle calls: `9 * 2^24 + 47 = 150994991 ≤ COMMIT_BUDGET`
-/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubCoset CommitGolfCandidate.VcrSubEncode
open CommitGolfCandidate.CanopyVCRSpec

/-! ## Layout Constants for `submission` (`depth = 24`) -/

def commitMsgAddr : Nat := 65536
def commitRootAddr : Nat := 4295032832
def commitTrapdoorAddr : Nat := 4295032864
def commitLeafAddr : Nat := 4831903776
def commitSaltAddr : Nat := 5368774688

theorem commit_layout_eq :
    submission.layout.message = commitMsgAddr ∧
    submission.layout.commitment = commitRootAddr ∧
    submission.layout.trapdoor = commitTrapdoorAddr ∧
    commitTrapdoorAddr + 32 * LENGTH = commitLeafAddr ∧
    commitTrapdoorAddr + 64 * LENGTH = commitSaltAddr := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> decide

/-- Exact step count, cycle count, and public oracle call count of `submission.image .commit`. -/
def commitTotalSteps : Nat := 169 * LENGTH + 834063
def commitTotalCycles : Nat := 236 * LENGTH + 834392
def commitTotalCalls : Nat := 9 * LENGTH + 47

theorem commitTotalCycles_val : commitTotalCycles = 3960257368 := by decide
theorem commitTotalCalls_val : commitTotalCalls = 150994991 := by decide

/-! ## Section 1: Decoded Main Instruction Slices (`0..122`) -/

private theorem getReg_setPC' (s : MachineState) (p : Word) (r : Reg) :
    (s.setPC p).getReg r = s.getReg r := rfl
private theorem getMem_setPC' (s : MachineState) (p a : Word) :
    (s.setPC p).getMem a = s.getMem a := rfl
private theorem setPC_pc' (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
private theorem getReg_setReg_eq' (s : MachineState) (r : Reg) (v : Word) (h : r ≠ .x0) :
    (s.setReg r v).getReg r = v := by simp [MachineState.getReg, MachineState.setReg, h]
private theorem getReg_setReg_ne' (s : MachineState) {r q : Reg} (v : Word) (h : q ≠ r) :
    (s.setReg r v).getReg q = s.getReg q := by
  by_cases h0 : r = .x0
  · subst h0; simp [MachineState.setReg]
  · simp [MachineState.getReg, MachineState.setReg, h0, h]
private theorem getMem_setReg' (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getMem a = s.getMem a := by
  by_cases h : r = .x0 <;> simp [MachineState.getMem, MachineState.setReg, h]
private theorem getReg_x0' (s : MachineState) : s.getReg .x0 = 0 := by simp [MachineState.getReg]
private theorem setPC_mem' (s : MachineState) (p : Word) : (s.setPC p).mem = s.mem := rfl
private theorem setReg_mem' (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).mem = s.mem := by
  by_cases h : r = .x0 <;> simp [MachineState.setReg, h]

private theorem setReg_setPC_comm (s : MachineState) (r : Reg) (v p : Word) :
    (s.setPC p).setReg r v = (s.setReg r v).setPC p := by
  by_cases h : r = .x0 <;> simp [MachineState.setReg, MachineState.setPC, h]
private theorem setPC_setPC' (s : MachineState) (p1 p2 : Word) :
    (s.setPC p1).setPC p2 = s.setPC p2 := rfl

private theorem pc_add_four (n : Nat) :
    BitVec.ofNat 64 (0x1000 + 4 * n) + (4 : Word) = BitVec.ofNat 64 (0x1000 + 4 * (n + 1)) := by
  rw [show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1

private theorem pc_sub_4k (n k : Nat) (h : k ≤ n) :
    BitVec.ofNat 64 (0x1000 + 4 * n) + (-BitVec.ofNat 64 (4 * k)) =
      BitVec.ofNat 64 (0x1000 + 4 * (n - k)) := by
  rw [← sub_eq_add_neg]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem signExtend12_ofNat_lt (v : Nat) (hv : v < 2048) :
    signExtend12 (BitVec.ofNat 12 v) = BitVec.ofNat 64 v := by
  unfold signExtend12; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hmsb : (BitVec.ofNat 12 v).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp [BitVec.toNat_ofNat]
    omega
  simp [hmsb, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 4096)]

private theorem bv_ofNat_ne_of_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h; apply hne
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

private theorem bv_ofNat_sub (a b : Nat) (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private theorem bv_ofNat_shl (a k : Nat) :
    BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod]

private theorem readDigest_congr (s1 s2 : MachineState) (addr : Nat)
    (h : ∀ k < 4, s1.getMem (BitVec.ofNat 64 (addr + 8 * k)) = s2.getMem (BitVec.ofNat 64 (addr + 8 * k))) :
    readDigest s1 addr = readDigest s2 addr := by
  unfold readDigest
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

private theorem se12_neg1 : signExtend12 0xfff#12 = -1#64 := by decide
private theorem se21_leaf : signExtend21 (BitVec.ofNat 21 (4 * 70)) = BitVec.ofNat 64 (4 * 70) := by decide
private theorem se13_leafBack : signExtend13 0x1fb0#13 = -BitVec.ofNat 64 (4 * 20) := by decide
private theorem se13_parBack : signExtend13 0x1fdc#13 = -BitVec.ofNat 64 (4 * 9) := by decide
private theorem se13_capBack : signExtend13 0x1fd0#13 = -BitVec.ofNat 64 (4 * 12) := by decide
private theorem se21_bfe : signExtend21 (BitVec.ofNat 21 (4 * 135)) = BitVec.ofNat 64 (4 * 135) := by decide
private theorem se21_coset : signExtend21 (BitVec.ofNat 21 (4 * 80)) = BitVec.ofNat 64 (4 * 80) := by decide

-- Main instruction sub-blocks of `commitCode 24` (`0..122`)
private def cmMvInstrs : List Instr :=
  [.ADDI .x8 .x10 0#12, .ADDI .x26 .x11 0#12, .ADDI .x9 .x12 0#12]
private def cmAdd18Instr : Instr := .ADD .x18 .x9 .x6
private def cmAdd23Instr : Instr := .ADD .x23 .x9 .x6
private def cmRandPrepInstrs : List Instr :=
  [.ADDI .x5 .x0 2#12, .ADDI .x10 .x18 0#12]
private def cmZero20Instr : Instr := .ADDI .x20 .x0 0#12
private def cmJalLeafInstr : Instr := .JAL .x1 (BitVec.ofNat 21 (4 * 70))
private def cmLeafTailPreInstrs : List Instr :=
  [.ADDI .x18 .x18 32#12, .ADDI .x23 .x23 32#12, .ADDI .x20 .x20 1#12]
private def cmLeafBltuInstr : Instr := .BLTU .x20 .x19 0x1fb0#13
private def cmParInitInstrs : List Instr :=
  [.ADDI .x20 .x19 0xfff#12, .ADDI .x19 .x0 15#12]
private def cmParPrepInstrs : List Instr :=
  [.SLLI .x6 .x20 6#6, .ADD .x10 .x9 .x6,
   .SLLI .x7 .x20 5#6, .ADD .x12 .x9 .x7,
   .ADDI .x5 .x0 0#12, .ADDI .x11 .x0 64#12, .ADDI .x13 .x0 0#12]
private def cmParDecInstr : Instr := .ADDI .x20 .x20 0xfff#12
private def cmParBneInstr : Instr := .BNE .x20 .x19 0x1fdc#13
private def cmCapsInitInstrs : List Instr :=
  [.ADDI .x20 .x0 0#12, .ADDI .x23 .x9 512#12, .ADDI .x22 .x0 512#12]
private def cmCapsTailPreInstrs : List Instr :=
  [.ADDI .x23 .x23 32#12, .ADDI .x22 .x22 32#12, .ADDI .x20 .x20 1#12, .ADDI .x6 .x0 16#12]
private def cmCapsBneInstr : Instr := .BNE .x20 .x6 0x1fd0#13
private def cmJalBfeInstr : Instr := .JAL .x1 (BitVec.ofNat 21 (4 * 135))
private def cmSet16Instr : Instr := .ADDI .x16 .x0 32#12
private def cmJalCosetInstr : Instr := .JAL .x1 (BitVec.ofNat 21 (4 * 80))
private def cmHaltPrepInstrs : List Instr :=
  [.ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12]

private theorem digits_2048_LENGTH : Nat.digits 2048 LENGTH = [0, 0, 4] := by
  have h1 : LENGTH = 16777216 := rfl
  rw [h1, Nat.digits_eq_cons_digits_div (by omega) (by omega)]
  norm_num

private theorem digits_2048_32LENGTH : Nat.digits 2048 (32 * LENGTH) = [0, 0, 128] := by
  have h1 : 32 * LENGTH = 536870912 := rfl
  rw [h1, Nat.digits_eq_cons_digits_div (by omega) (by omega)]
  norm_num

private theorem digits_2048_64LENGTH : Nat.digits 2048 (64 * LENGTH) = [0, 0, 256] := by
  have h1 : 64 * LENGTH = 1073741824 := rfl
  rw [h1, Nat.digits_eq_cons_digits_div (by omega) (by omega)]
  norm_num

private theorem digits_2048_scratchState : Nat.digits 2048 scratchState = [0, 5] := by
  have h1 : scratchState = 10240 := rfl
  rw [h1, Nat.digits_eq_cons_digits_div (by omega) (by omega)]
  norm_num

private def liInstrsFromDigits (rd : Reg) (ds : List Nat) : List Instr :=
  [.ADDI rd .x0 0] ++ (ds.reverse.flatMap fun d =>
    [.SLLI rd rd (BitVec.ofNat 6 11), .ADDI rd rd (BitVec.ofNat 12 d)])

private theorem liInstrs_scratchState : liInstrs .x3 scratchState = liInstrsFromDigits .x3 [0, 5] := by
  unfold liInstrs liInstrsFromDigits; rw [digits_2048_scratchState]

private theorem liInstrs_LENGTH : liInstrs .x19 LENGTH = liInstrsFromDigits .x19 [0, 0, 4] := by
  unfold liInstrs liInstrsFromDigits; rw [digits_2048_LENGTH]

private theorem liInstrs_64LENGTH : liInstrs .x6 (64 * LENGTH) = liInstrsFromDigits .x6 [0, 0, 256] := by
  unfold liInstrs liInstrsFromDigits; rw [digits_2048_64LENGTH]

private theorem liInstrs_32LENGTH (rd : Reg) : liInstrs rd (32 * LENGTH) = liInstrsFromDigits rd [0, 0, 128] := by
  unfold liInstrs liInstrsFromDigits; rw [digits_2048_32LENGTH]

private def commitMainInstrs : List Instr :=
  cmMvInstrs ++
  liInstrsFromDigits .x3 [0, 5] ++
  liInstrsFromDigits .x19 [0, 0, 4] ++
  liInstrsFromDigits .x6 [0, 0, 256] ++
  [cmAdd18Instr] ++
  liInstrsFromDigits .x6 [0, 0, 128] ++
  [cmAdd23Instr] ++
  cmRandPrepInstrs ++
  liInstrsFromDigits .x11 [0, 0, 128] ++
  [.ECALL] ++
  liInstrs .x21 scratchCompress ++
  [cmZero20Instr] ++
  copyDigestInstrs .x18 .x21 0 0 ++
  [cmJalLeafInstr] ++
  copyDigestInstrs .x21 .x23 0 0 ++
  cmLeafTailPreInstrs ++
  [cmLeafBltuInstr] ++
  cmParInitInstrs ++
  cmParPrepInstrs ++
  [.ECALL, cmParDecInstr, cmParBneInstr] ++
  cmCapsInitInstrs ++
  copyDigestInstrs .x23 .x22 0 0 ++
  cmCapsTailPreInstrs ++
  [cmCapsBneInstr, cmJalBfeInstr] ++
  liInstrs .x14 scratchC0 ++
  liInstrs .x15 scratchMT0 ++
  [cmSet16Instr, cmJalCosetInstr] ++
  liInstrs .x7 (scratchMT0 + 32) ++
  copyDigestInstrs .x7 .x26 0 0 ++
  cmHaltPrepInstrs ++
  [.ECALL]

private def commitMainWords : List (BitVec 32) :=
  (submission.image .commit).code.take 123

set_option maxRecDepth 65536 in
private theorem commitMain_allBase : allBase commitMainWords = true := by decide

set_option maxRecDepth 65536 in
private theorem commitMain_decode : decodeInstrs commitMainWords = commitMainInstrs := by decide

set_option maxRecDepth 65536 in
private theorem commitMainInstrs_len : commitMainInstrs.length = 123 := by decide

set_option maxRecDepth 65536 in
private theorem commitMainWords_len : commitMainWords.length = 123 := by decide

set_option maxRecDepth 65536 in
private theorem commit_hasMainSlice : HasSlice (submission.image .commit) 0 commitMainInstrs := by
  have h1 := hasSlice_of_allBase (submission.image .commit) 0 commitMainWords
    (by rw [commit_code_len]; omega)
    (by rw [commit_code_len, commitMainWords_len]; omega)
    (by rw [commitMainWords_len]; simp [commitMainWords])
    commitMain_allBase
  rwa [commitMain_decode] at h1

private theorem hasSlice_commitMain (off : Nat) (sub : List Instr)
    (hbound : off + sub.length ≤ 123)
    (hmatch : (commitMainInstrs.drop off).take sub.length = sub) :
    HasSlice (submission.image .commit) off sub := by
  have h := hasSlice_extract commit_hasMainSlice off (by rw [commitMainInstrs_len]; omega) hmatch
  simpa [Nat.zero_add] using h

-- Linear-block checks
private theorem cmMv_lin : ∀ i ∈ cmMvInstrs, IsLinearOneCycle i = true := by decide
private theorem cmRandPrep_lin : ∀ i ∈ cmRandPrepInstrs, IsLinearOneCycle i = true := by decide
private theorem cmLeafTailPre_lin : ∀ i ∈ cmLeafTailPreInstrs, IsLinearOneCycle i = true := by decide
private theorem cmParInit_lin : ∀ i ∈ cmParInitInstrs, IsLinearOneCycle i = true := by decide
private theorem cmParPrep_lin : ∀ i ∈ cmParPrepInstrs, IsLinearOneCycle i = true := by decide
private theorem cmCapsInit_lin : ∀ i ∈ cmCapsInitInstrs, IsLinearOneCycle i = true := by decide
private theorem cmCapsTailPre_lin : ∀ i ∈ cmCapsTailPreInstrs, IsLinearOneCycle i = true := by decide
private theorem cmHaltPrep_lin : ∀ i ∈ cmHaltPrepInstrs, IsLinearOneCycle i = true := by decide

/-! ## Section 2: Setup (`0..39`), Random Syscall (`40`), and Post-Random (`41..44`) -/

/-- Exact machine state just before the `RANDOM` syscall at PC index `40`. -/
def commitSetupState (init : MachineState) : MachineState :=
  let s1 := ((init.setReg .x8 (init.getReg .x10)).setReg .x26 (init.getReg .x11)).setReg .x9 (init.getReg .x12)
  let s2 := ((s1.setReg .x3 (BitVec.ofNat 64 scratchState)).setReg .x19 (BitVec.ofNat 64 LENGTH)).setReg .x6 (BitVec.ofNat 64 (64 * LENGTH))
  let s3 := (s2.setReg .x18 (init.getReg .x12 + BitVec.ofNat 64 (64 * LENGTH))).setReg .x6 (BitVec.ofNat 64 (32 * LENGTH))
  let s4 := (((s3.setReg .x23 (init.getReg .x12 + BitVec.ofNat 64 (32 * LENGTH))).setReg .x5 2#64).setReg .x10 (init.getReg .x12 + BitVec.ofNat 64 (64 * LENGTH))).setReg .x11 (BitVec.ofNat 64 (32 * LENGTH))
  s4.setPC (BitVec.ofNat 64 (0x1000 + 4 * 40))

/-- Exact machine state at `commit-leaf` (PC index `45`) after writing the sampled salts. -/
def commitReadyState (message : Message) (answer : BitVec (256 * LENGTH)) : MachineState :=
  let s0 := writeBits (commitSetupState (submission.initialState .commit message))
    (BitVec.ofNat 64 commitSaltAddr) answer
  ((s0.setReg .x21 (BitVec.ofNat 64 scratchCompress)).setReg .x20 0#64).setPC
    (BitVec.ofNat 64 (0x1000 + 4 * 45))

set_option maxRecDepth 65536 in
private theorem commit_setup_exec (init : MachineState)
    (hpc0 : init.pc = BitVec.ofNat 64 (0x1000 + 4 * 0)) :
    execute (submission.image .commit) 40 init true =
      pure ⟨.unfinished, commitSetupState init, 40, 0⟩ := by
  have h0 := execute_linear_block (submission.image .commit) 0 cmMvInstrs init true
    (hasSlice_commitMain 0 _ (by decide) (by decide)) hpc0 cmMv_lin (fun k hk => by
      have : k < 3 := by simpa [cmMvInstrs] using hk
      interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cmMvInstrs.foldl execInstrBr init := ⟨_, rfl⟩
  rw [← hs1_def] at h0
  change execute _ 3 init true = pure ⟨.unfinished, s1, 3, 0⟩ at h0
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 3) := by
    simp only [hs1_def, cmMvInstrs, List.foldl, execInstrBr, setPC_pc', hpc0, pc_add_four]
  have hli3 := execute_li (submission.image .commit) 3 .x3 scratchState s1 true (by decide)
    (by rw [liInstrs_scratchState]; exact hasSlice_commitMain 3 _ (by decide) (by decide)) hs1_pc
  rw [liInstrs_scratchState] at hli3
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = (s1.setReg .x3 (BitVec.ofNat 64 scratchState)).setPC (BitVec.ofNat 64 (0x1000 + 4 * 8)) := ⟨_, rfl⟩
  have hli3' : execute (submission.image .commit) 5 s1 true = pure ⟨.unfinished, s2, 5, 0⟩ := by rw [hs2_def]; exact hli3
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 8) := by rw [hs2_def, setPC_pc']
  have hli19 := execute_li (submission.image .commit) 8 .x19 LENGTH s2 true (by decide)
    (by rw [liInstrs_LENGTH]; exact hasSlice_commitMain 8 _ (by decide) (by decide)) hs2_pc
  rw [liInstrs_LENGTH] at hli19
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = (s2.setReg .x19 (BitVec.ofNat 64 LENGTH)).setPC (BitVec.ofNat 64 (0x1000 + 4 * 15)) := ⟨_, rfl⟩
  have hli19' : execute (submission.image .commit) 7 s2 true = pure ⟨.unfinished, s3, 7, 0⟩ := by rw [hs3_def]; exact hli19
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 15) := by rw [hs3_def, setPC_pc']
  have hli6a := execute_li (submission.image .commit) 15 .x6 (64 * LENGTH) s3 true (by decide)
    (by rw [liInstrs_64LENGTH]; exact hasSlice_commitMain 15 _ (by decide) (by decide)) hs3_pc
  rw [liInstrs_64LENGTH] at hli6a
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = (s3.setReg .x6 (BitVec.ofNat 64 (64 * LENGTH))).setPC (BitVec.ofNat 64 (0x1000 + 4 * 22)) := ⟨_, rfl⟩
  have hli6a' : execute (submission.image .commit) 7 s3 true = pure ⟨.unfinished, s4, 7, 0⟩ := by rw [hs4_def]; exact hli6a
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 22) := by rw [hs4_def, setPC_pc']
  have hadd18_f : fetch (submission.image .commit) s4 = some (.base cmAdd18Instr) :=
    fetch_of_hasSlice (hasSlice_commitMain 22 [cmAdd18Instr] (by decide) (by decide)) s4 0 (by decide)
      (by simpa [Nat.add_zero] using hs4_pc)
  have hadd18 := execute_step_base _ s4 true cmAdd18Instr hadd18_f rfl rfl
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = execInstrBr s4 cmAdd18Instr := ⟨_, rfl⟩
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 23) := by
    rw [hs5_def]; simp only [cmAdd18Instr, execInstrBr, setPC_pc', hs4_pc, pc_add_four]
  have hli6b := execute_li (submission.image .commit) 23 .x6 (32 * LENGTH) s5 true (by decide)
    (by rw [liInstrs_32LENGTH]; exact hasSlice_commitMain 23 _ (by decide) (by decide)) hs5_pc
  rw [liInstrs_32LENGTH] at hli6b
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = (s5.setReg .x6 (BitVec.ofNat 64 (32 * LENGTH))).setPC (BitVec.ofNat 64 (0x1000 + 4 * 30)) := ⟨_, rfl⟩
  have hli6b' : execute (submission.image .commit) 7 s5 true = pure ⟨.unfinished, s6, 7, 0⟩ := by rw [hs6_def]; exact hli6b
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 30) := by rw [hs6_def, setPC_pc']
  have hadd23_f : fetch (submission.image .commit) s6 = some (.base cmAdd23Instr) :=
    fetch_of_hasSlice (hasSlice_commitMain 30 [cmAdd23Instr] (by decide) (by decide)) s6 0 (by decide)
      (by simpa [Nat.add_zero] using hs6_pc)
  have hadd23 := execute_step_base _ s6 true cmAdd23Instr hadd23_f rfl rfl
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = execInstrBr s6 cmAdd23Instr := ⟨_, rfl⟩
  have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * 31) := by
    rw [hs7_def]; simp only [cmAdd23Instr, execInstrBr, setPC_pc', hs6_pc, pc_add_four]
  have hrp := execute_linear_block (submission.image .commit) 31 cmRandPrepInstrs s7 true
    (hasSlice_commitMain 31 _ (by decide) (by decide)) hs7_pc cmRandPrep_lin (fun k hk => by
      have : k = 0 ∨ k = 1 := by simp [cmRandPrepInstrs] at hk; omega
      rcases this with rfl | rfl <;> rfl)
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cmRandPrepInstrs.foldl execInstrBr s7 := ⟨_, rfl⟩
  rw [← hs8_def] at hrp
  change execute _ 2 s7 true = pure ⟨.unfinished, s8, 2, 0⟩ at hrp
  have hs8_pc : s8.pc = BitVec.ofNat 64 (0x1000 + 4 * 33) := by
    simp only [hs8_def, cmRandPrepInstrs, List.foldl, execInstrBr, setPC_pc', hs7_pc, pc_add_four]
  have hli11 := execute_li (submission.image .commit) 33 .x11 (32 * LENGTH) s8 true (by decide)
    (by rw [liInstrs_32LENGTH]; exact hasSlice_commitMain 33 _ (by decide) (by decide)) hs8_pc
  rw [liInstrs_32LENGTH] at hli11
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = (s8.setReg .x11 (BitVec.ofNat 64 (32 * LENGTH))).setPC (BitVec.ofNat 64 (0x1000 + 4 * 40)) := ⟨_, rfl⟩
  have hli11' : execute (submission.image .commit) 7 s8 true = pure ⟨.unfinished, s9, 7, 0⟩ := by rw [hs9_def]; exact hli11
  have hs9_eq : s9 = commitSetupState init := by
    have hpc_eq : s9.pc = (commitSetupState init).pc := by
      rw [hs9_def, setPC_pc']; rfl
    have hmeta : s9.mem = init.mem ∧ s9.code = init.code ∧ s9.committed = init.committed ∧
        s9.publicValues = init.publicValues ∧ s9.privateInput = init.privateInput ∧
        s9.inputBufBase = init.inputBufBase := by
      have hm1 : s1.mem = init.mem ∧ s1.code = init.code ∧ s1.committed = init.committed ∧
          s1.publicValues = init.publicValues ∧ s1.privateInput = init.privateInput ∧
          s1.inputBufBase = init.inputBufBase := by
        simp only [hs1_def, cmMvInstrs, List.foldl, execInstrBr, MachineState.setPC, MachineState.setReg,
          ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, and_self]
      have hm5 : s5.mem = init.mem ∧ s5.code = init.code ∧ s5.committed = init.committed ∧
          s5.publicValues = init.publicValues ∧ s5.privateInput = init.privateInput ∧
          s5.inputBufBase = init.inputBufBase := by
        simp only [hs5_def, cmAdd18Instr, execInstrBr, hs4_def, hs3_def, hs2_def, MachineState.setPC,
          MachineState.setReg, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, hm1, and_self]
      have hm7 : s7.mem = init.mem ∧ s7.code = init.code ∧ s7.committed = init.committed ∧
          s7.publicValues = init.publicValues ∧ s7.privateInput = init.privateInput ∧
          s7.inputBufBase = init.inputBufBase := by
        simp only [hs7_def, cmAdd23Instr, execInstrBr, hs6_def, MachineState.setPC, MachineState.setReg,
          ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, hm5, and_self]
      have hm8 : s8.mem = init.mem ∧ s8.code = init.code ∧ s8.committed = init.committed ∧
          s8.publicValues = init.publicValues ∧ s8.privateInput = init.privateInput ∧
          s8.inputBufBase = init.inputBufBase := by
        simp only [hs8_def, cmRandPrepInstrs, List.foldl, execInstrBr, MachineState.setPC,
          MachineState.setReg, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, hm7, and_self]
      simp only [hs9_def, MachineState.setPC, MachineState.setReg,
        ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, hm8, and_self]
    have hmc : (commitSetupState init).mem = init.mem ∧ (commitSetupState init).code = init.code ∧
        (commitSetupState init).committed = init.committed ∧
        (commitSetupState init).publicValues = init.publicValues ∧
        (commitSetupState init).privateInput = init.privateInput ∧
        (commitSetupState init).inputBufBase = init.inputBufBase := by
      simp only [commitSetupState, MachineState.setPC, MachineState.setReg,
        ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, and_self]
    have hregs_eq : s9.regs = (commitSetupState init).regs := by
      have hr1 : ∀ q, s1.regs q = if q == .x9 then init.getReg .x12 else if q == .x26 then init.getReg .x11 else if q == .x8 then init.getReg .x10 else init.regs q := by
        intro q
        simp only [hs1_def, cmMvInstrs, List.foldl, execInstrBr, MachineState.setPC, MachineState.setReg,
          MachineState.getReg, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, beq_iff_eq,
          signExtend12_ofNat_lt 0 (by omega), BitVec.add_zero]
      have hr1_g : ∀ r, r ≠ .x0 → s1.getReg r = s1.regs r := fun r h => by simp [MachineState.getReg, h]
      have hr4_9 : s4.getReg .x9 = init.getReg .x12 := by
        rw [hs4_def, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
            hs3_def, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
            hs2_def, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hr1_g .x9 (by decide), hr1 .x9]
        rfl
      have hr4_6 : s4.getReg .x6 = BitVec.ofNat 64 (64 * LENGTH) := by
        rw [hs4_def, getReg_setPC', getReg_setReg_eq' _ _ _ (by decide)]
      have hr5 : ∀ q, s5.regs q = if q == .x18 then init.getReg .x12 + BitVec.ofNat 64 (64 * LENGTH)
          else if q == .x6 then BitVec.ofNat 64 (64 * LENGTH)
          else if q == .x19 then BitVec.ofNat 64 LENGTH
          else if q == .x3 then BitVec.ofNat 64 scratchState else s1.regs q := by
        intro q
        rw [hs5_def]; simp only [cmAdd18Instr, execInstrBr, hr4_9, hr4_6, MachineState.setPC,
          MachineState.setReg, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
        rw [hs4_def, hs3_def, hs2_def]
        simp only [MachineState.setPC, MachineState.setReg, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      have hr6_9 : s6.getReg .x9 = init.getReg .x12 := by
        rw [hs6_def, getReg_setPC', getReg_setReg_ne' _ _ (by decide)]
        have : s5.getReg .x9 = s5.regs .x9 := by simp [MachineState.getReg]
        rw [this, hr5 .x9]; simp [hr1 .x9]
      have hr6_6 : s6.getReg .x6 = BitVec.ofNat 64 (32 * LENGTH) := by
        rw [hs6_def, getReg_setPC', getReg_setReg_eq' _ _ _ (by decide)]
      have hr7 : ∀ q, s7.regs q = if q == .x23 then init.getReg .x12 + BitVec.ofNat 64 (32 * LENGTH)
          else if q == .x6 then BitVec.ofNat 64 (32 * LENGTH) else s5.regs q := by
        intro q
        rw [hs7_def]; simp only [cmAdd23Instr, execInstrBr, hr6_9, hr6_6, MachineState.setPC,
          MachineState.setReg, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
        rw [hs6_def]; simp only [MachineState.setPC, MachineState.setReg, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      have hr7_18 : s7.getReg .x18 = init.getReg .x12 + BitVec.ofNat 64 (64 * LENGTH) := by
        have : s7.getReg .x18 = s7.regs .x18 := by simp [MachineState.getReg]
        rw [this, hr7 .x18]; simp [hr5 .x18]
      have hr8 : ∀ q, s8.regs q = if q == .x10 then init.getReg .x12 + BitVec.ofNat 64 (64 * LENGTH)
          else if q == .x5 then 2#64 else s7.regs q := by
        intro q
        rw [hs8_def]; simp only [cmRandPrepInstrs, List.foldl, execInstrBr, getReg_setPC',
          getReg_setReg_ne' _ _ (by decide : Reg.x18 ≠ .x5), hr7_18, getReg_x0',
          signExtend12_ofNat_lt 2 (by omega), signExtend12_ofNat_lt 0 (by omega),
          BitVec.zero_add, BitVec.add_zero, MachineState.setPC, MachineState.setReg,
          MachineState.getReg, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, beq_iff_eq]
        have hx18_s7 : s7.regs .x18 = init.getReg .x12 + BitVec.ofNat 64 (64 * LENGTH) := by
          have : s7.getReg .x18 = s7.regs .x18 := by simp [MachineState.getReg]
          rw [← this, hr7_18]
        simp only [hx18_s7, show (0 : Word) + 2#64 = 2#64 from BitVec.zero_add _,
          MachineState.getReg, reduceCtorEq, ↓reduceIte]
      funext q
      rw [hs9_def]
      simp only [commitSetupState, MachineState.setPC, MachineState.setReg,
        ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, hr8, hr7, hr5, hr1]
    have hmem_eq : s9.mem = (commitSetupState init).mem := hmeta.1.trans hmc.1.symm
    have hcode_eq : s9.code = (commitSetupState init).code := hmeta.2.1.trans hmc.2.1.symm
    have hcomm_eq : s9.committed = (commitSetupState init).committed := hmeta.2.2.1.trans hmc.2.2.1.symm
    have hpub_eq : s9.publicValues = (commitSetupState init).publicValues := hmeta.2.2.2.1.trans hmc.2.2.2.1.symm
    have hpriv_eq : s9.privateInput = (commitSetupState init).privateInput := hmeta.2.2.2.2.1.trans hmc.2.2.2.2.1.symm
    have hbuf_eq : s9.inputBufBase = (commitSetupState init).inputBufBase := hmeta.2.2.2.2.2.trans hmc.2.2.2.2.2.symm
    cases hs9 : s9; cases hc : commitSetupState init
    simp only [hs9, hc] at hpc_eq hmem_eq hcode_eq hcomm_eq hpub_eq hpriv_eq hbuf_eq hregs_eq
    subst hpc_eq; subst hmem_eq; subst hcode_eq; subst hcomm_eq; subst hpub_eq; subst hpriv_eq; subst hbuf_eq; subst hregs_eq; rfl
  rw [show (40 : Nat) = 3 + (5 + (7 + (7 + (1 + (7 + (1 + (2 + 7))))))) by omega,
      execute_compose_pure h0, execute_compose_pure hli3', execute_compose_pure hli19',
      execute_compose_pure hli6a', execute_compose_pure hadd18, ← hs5_def]
  simp only [instructionCycles, cmAdd18Instr]
  rw [execute_compose_pure hli6b', execute_compose_pure hadd23, ← hs7_def]
  simp only [instructionCycles, cmAdd23Instr]
  rw [execute_compose_pure hrp, hli11', hs9_eq]
  simp only [pure_bind, Execution.charge]

private theorem commit_ready_exec (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 41)) :
    execute (submission.image .commit) 4 s true =
      pure ⟨.unfinished,
        ((s.setReg .x21 (BitVec.ofNat 64 scratchCompress)).setReg .x20 0#64).setPC
          (BitVec.ofNat 64 (0x1000 + 4 * 45)), 4, 0⟩ := by
  have hli21 := execute_li (submission.image .commit) 41 .x21 scratchCompress s true (by decide)
    (hasSlice_commitMain 41 _ (by decide) (by decide)) hpc
  set s1 := (s.setReg .x21 (BitVec.ofNat 64 scratchCompress)).setPC (BitVec.ofNat 64 (0x1000 + 4 * 44))
  have hli21' : execute _ 3 s true = pure ⟨.unfinished, s1, 3, 0⟩ := hli21
  have hf : fetch (submission.image .commit) s1 = some (.base cmZero20Instr) :=
    fetch_of_hasSlice (hasSlice_commitMain 44 [cmZero20Instr] (by decide) (by decide)) s1 0 (by decide)
      (by simp [s1, setPC_pc'])
  have h1 := execute_step_base _ s1 true cmZero20Instr hf rfl rfl
  have heq : execInstrBr s1 cmZero20Instr =
      ((s.setReg .x21 (BitVec.ofNat 64 scratchCompress)).setReg .x20 0#64).setPC
        (BitVec.ofNat 64 (0x1000 + 4 * 45)) := by
    simp only [cmZero20Instr, execInstrBr, s1, getReg_x0', signExtend12_ofNat_lt 0 (by omega),
      BitVec.zero_add, pc_add_four]
    rfl
  rw [show (4 : Nat) = 3 + 1 by omega, execute_compose_pure hli21', h1, heq]
  simp only [pure_bind, Execution.charge, instructionCycles, cmZero20Instr]

private theorem liftM_bitvec_congr {a b : Nat} (h : a = b)
    (f : ∀ n, BitVec n → OracleComp World Execution) :
    (do let x ← (liftM ($ᵗ BitVec a : ProbComp (BitVec a)) : OracleComp World (BitVec a)); f a x) =
    (do let x ← (liftM ($ᵗ BitVec b : ProbComp (BitVec b)) : OracleComp World (BitVec b)); f b x) := by
  subst h; rfl

private theorem execute_step_random (image : Image) (state : MachineState) (fuel : Nat)
    (hfetch : fetch image state = some (.base .ECALL))
    (hx5 : state.getReg .x5 = 2#64)
    (hvalid : randomArgumentsValid state = true) :
    execute image (1 + fuel) state true =
      (do
        let answer ← liftM ($ᵗ BitVec (8 * (state.getReg .x11).toNat) :
          ProbComp (BitVec (8 * (state.getReg .x11).toNat)))
        let r ← execute image fuel (writeBits state (state.getReg .x10) answer) true
        pure (r.charge (1 + ((state.getReg .x11).toNat + 7) / 8) 0)) := by
  rw [Nat.add_comm 1 fuel, execute, hfetch]
  have h20 : (2#64 : Word) ≠ 0 := by decide
  have h21 : (2#64 : Word) ≠ 1 := by decide
  have h22 : decide ((2#64 : Word) = 2) = true := by decide
  simp only [hx5, h20, h21, ↓reduceIte, hvalid, Bool.true_and, h22]

/-- `commitSetupState` + `RANDOM` syscall + post-random init (`45` steps, `45 + 4 * LENGTH` cycles). -/
theorem execute_commit_prefix (message : Message) (rest : Nat) :
    execute (submission.image .commit) (45 + rest) (submission.initialState .commit message) true =
      (do
        let answer ← liftM ($ᵗ BitVec (256 * LENGTH) : ProbComp (BitVec (256 * LENGTH)))
        let r ← execute (submission.image .commit) rest (commitReadyState message answer) true
        pure (r.charge (45 + 4 * LENGTH) 0)) := by
  set init := submission.initialState .commit message
  set setup := commitSetupState init
  have hpc : setup.pc = BitVec.ofNat 64 (0x1000 + 4 * 40) := rfl
  have hx5 : setup.getReg .x5 = 2#64 := by simp [setup, commitSetupState]
  have hx10 : setup.getReg .x10 = BitVec.ofNat 64 commitSaltAddr := by
    have h12 : init.getReg .x12 = BitVec.ofNat 64 commitTrapdoorAddr := by
      unfold init Submission.initialState
      simp only [MachineState.getReg, MachineState.setReg, beq_iff_eq, reduceCtorEq, ↓reduceIte]
      exact congrArg (BitVec.ofNat 64) commit_layout_eq.2.2.1
    simp [setup, commitSetupState, h12]
    decide
  have hx11 : setup.getReg .x11 = BitVec.ofNat 64 (32 * LENGTH) := by
    simp [setup, commitSetupState]
  have hbytes : (setup.getReg .x11).toNat = 32 * LENGTH := by rw [hx11]; decide
  have hvalid : randomArgumentsValid setup = true := by
    unfold randomArgumentsValid; rw [hx10, hx11]; decide
  have hfetch : fetch (submission.image .commit) setup = some (.base .ECALL) :=
    fetch_of_hasSlice (hasSlice_commitMain 40 [.ECALL] (by decide) (by decide)) setup 0 (by decide)
      (by simpa [Nat.add_zero] using hpc)
  have hrand_step : execute (submission.image .commit) (1 + (4 + rest)) setup true =
      (do
        let answer ← liftM ($ᵗ BitVec (256 * LENGTH) : ProbComp (BitVec (256 * LENGTH)))
        let r ← execute (submission.image .commit) (4 + rest)
          (writeBits setup (BitVec.ofNat 64 commitSaltAddr) answer) true
        pure (r.charge (1 + 4 * LENGTH) 0)) := by
    have h := execute_step_random (submission.image .commit) setup (4 + rest) hfetch hx5 hvalid
    have hdiv8 : ((setup.getReg .x11).toNat + 7) / 8 = 4 * LENGTH := by
      rw [hbytes]; unfold LENGTH LOG_LENGTH; omega
    have hmul8 : 8 * (setup.getReg .x11).toNat = 256 * LENGTH := by rw [hbytes]; ring
    rw [hx10, hdiv8] at h
    exact h.trans (liftM_bitvec_congr hmul8 (fun _ ans => do
      let r ← execute (submission.image .commit) (4 + rest)
        (writeBits setup (BitVec.ofNat 64 commitSaltAddr) ans) true
      pure (r.charge (1 + 4 * LENGTH) 0)))
  rw [show 45 + rest = 40 + (1 + (4 + rest)) by omega,
      execute_compose_pure (commit_setup_exec init rfl)]
  change (do let r ← execute (submission.image .commit) (1 + (4 + rest)) setup true; pure (r.charge 40 0)) = _
  rw [hrand_step]
  simp only [bind_assoc, pure_bind]
  apply congrArg (fun k => liftM ($ᵗ BitVec (256 * LENGTH)) >>= k)
  funext answer
  have hwpc : (writeBits setup (BitVec.ofNat 64 commitSaltAddr) answer).pc =
      BitVec.ofNat 64 (0x1000 + 4 * 41) := by
    simp only [writeBits, MachineState.setPC, setup, commitSetupState]
    exact pc_add_four 40
  rw [execute_compose_pure (commit_ready_exec _ hwpc)]
  simp only [bind_assoc, pure_bind]
  have hready : (((writeBits setup (BitVec.ofNat 64 commitSaltAddr) answer).setReg .x21
      (BitVec.ofNat 64 scratchCompress)).setReg .x20 0#64).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * 45)) = commitReadyState message answer := rfl
  rw [hready]
  apply congrArg (fun k => execute _ rest (commitReadyState message answer) true >>= k)
  funext r
  simp only [Execution.charge, Nat.zero_add]
  have hcyc : 40 + (1 + 4 * LENGTH + (4 + r.cycles)) = (45 + 4 * LENGTH) + r.cycles := by
    unfold LENGTH LOG_LENGTH; omega
  rw [hcyc]

/-! ## Section 3: Leaf Loop (`45..65`) and Parent Loop (`66..77`) -/

private theorem leafOracle_congr (f g : Nat → Digest) :
    ∀ (m : Nat) (acc : Digest) (st : Nat),
      (∀ i, st ≤ i → i < st + m → f i = g i) →
      leafOracle m acc f st = leafOracle m acc g st
  | 0, _, _, _ => rfl
  | m + 1, acc, st, h => by
    rw [leafOracle, leafOracle, h st (by omega) (by omega)]
    exact congrArg (_ >>= ·) (funext fun d =>
      leafOracle_congr f g m d (st + 1) (fun i hi1 hi2 => h i (by omega) (by omega)))

/-- Pure `OracleComp World` specification of `count` leaf hashes starting at `idx`. -/
def commitLeavesOracle (msgBlocks : Nat → Nat → Digest) (salts : Nat → Digest) :
    Nat → Nat → (Nat → Digest) → OracleComp World (Nat → Digest)
  | _, 0, leaves => pure leaves
  | idx, count + 1, leaves => do
      let d ← leafOracle 8 (salts idx) (msgBlocks idx) 0
      let leaves' := fun i => if i = idx then d else leaves i
      commitLeavesOracle msgBlocks salts (idx + 1) count leaves'

/-- Pure `OracleComp World` specification of `count` parent hashes from `top` down to `top + 1 - count`. -/
def commitParentsOracle : Nat → Nat → (Nat → Digest) → OracleComp World (Nat → Digest)
  | _, 0, heap => pure heap
  | top, count + 1, heap => do
      let d ← World.query (.inr (.inl (heap (2 * top + 1) ++ heap (2 * top))))
      let heap' := fun i => if i = top then d else heap i
      commitParentsOracle (top - 1) count heap'

/-- Single iteration (`45..65`, `159` steps, `215` cycles, `8` oracle calls) of `commit-leaf`. -/
private theorem execute_commit_leaf_step (idx : Nat) (s : MachineState)
    (hidx : idx < LENGTH)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 45))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (commitMsgAddr + 256 * idx))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (commitSaltAddr + 32 * idx))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 LENGTH)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 idx)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (commitLeafAddr + 32 * idx)) :
    let salt := readDigest s (commitSaltAddr + 32 * idx)
    let blocks := fun b => readDigest s (commitMsgAddr + 256 * idx + 32 * b)
    ∃ finOf : Digest → MachineState,
      (∀ d : Digest,
        (finOf d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if idx + 1 < LENGTH then 45 else 66)) ∧
        (finOf d).getReg .x8 = BitVec.ofNat 64 (commitMsgAddr + 256 * (idx + 1)) ∧
        (finOf d).getReg .x18 = BitVec.ofNat 64 (commitSaltAddr + 32 * (idx + 1)) ∧
        (finOf d).getReg .x20 = BitVec.ofNat 64 (idx + 1) ∧
        (finOf d).getReg .x23 = BitVec.ofNat 64 (commitLeafAddr + 32 * (idx + 1)) ∧
        readDigest (finOf d) (commitLeafAddr + 32 * idx) = d ∧
        (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
          r ≠ .x13 → r ≠ .x18 → r ≠ .x20 → r ≠ .x23 → r ≠ .x28 →
          (finOf d).getReg r = s.getReg r) ∧
        (∀ w : Word,
          (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
          (∀ k < 4, w ≠ BitVec.ofNat 64 (commitLeafAddr + 32 * idx + 8 * k)) →
          (finOf d).getMem w = s.getMem w)) ∧
      execute (submission.image .commit) 159 s true =
        (do
          let d ← leafOracle 8 salt blocks 0
          pure ⟨.unfinished, finOf d, 215, 8⟩) := by
  dsimp only
  have hMb : MEMORY_BYTES = 2 ^ 36 := rfl
  have hL : LENGTH = 2 ^ 24 := rfl
  have hcp1 := execute_copyDigest (submission.image .commit) 45 .x18 .x21 0 0
    (commitSaltAddr + 32 * idx) scratchCompress s true
    (hasSlice_commitMain 45 _ (by decide) (by decide)) hpc hx18 hx21
    (by decide) (by decide) (by omega) (by omega)
    (by unfold commitSaltAddr; omega) (by unfold scratchCompress; omega)
    (by omega) (by omega)
    (by unfold commitSaltAddr LENGTH MEMORY_BYTES at *; omega)
    (by unfold scratchCompress MEMORY_BYTES; omega)
    (by unfold commitSaltAddr scratchCompress; omega)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = copyDigestState s (commitSaltAddr + 32 * idx) scratchCompress 0 0 45 := ⟨_, rfl⟩
  have hcp1' : execute (submission.image .commit) 8 s true = pure ⟨.unfinished, s1, 8, 0⟩ := by rw [hs1_def]; exact hcp1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 53) := by
    rw [hs1_def]; simp only [copyDigestState, setPC_pc']
  have hs1_reg : ∀ r : Reg, r ≠ .x6 → s1.getReg r = s.getReg r := by
    intro r h6; rw [hs1_def]
    simp only [copyDigestState, getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, ne_eq, h6, not_false_eq_true]
  have hs1_sc : readDigest s1 scratchCompress = readDigest s (commitSaltAddr + 32 * idx) := by
    rw [hs1_def]; simp only [copyDigestState, Nat.add_zero]
    rw [readDigest_congr _ (setDigestWords s scratchCompress (readDigest s (commitSaltAddr + 32 * idx))) _
          (fun k _ => by simp only [getMem_setPC', getMem_setReg']),
        readDigest_setDigestWords_eq _ _ _ (by unfold scratchCompress; omega)]
  have hs1_mem_out : ∀ w : Word, (w.toNat < scratchCompress ∨ scratchCompress + 32 ≤ w.toNat) →
      s1.getMem w = s.getMem w := by
    intro w hout; rw [hs1_def]
    exact copyDigestState_getMem_of_outside s _ _ 0 0 45 w (by unfold scratchCompress; omega) hout
  -- JAL x1, leaf (53 -> 123)
  have hf_jal : fetch (submission.image .commit) s1 = some (.base cmJalLeafInstr) :=
    fetch_of_hasSlice (hasSlice_commitMain 53 [cmJalLeafInstr] (by decide) (by decide)) s1 0 (by decide)
      (by simpa [Nat.add_zero] using hs1_pc)
  have hjal := execute_step_base _ s1 true cmJalLeafInstr hf_jal rfl rfl
  obtain ⟨sj, hsj_def⟩ : ∃ sj, sj = execInstrBr s1 cmJalLeafInstr := ⟨_, rfl⟩
  have hsj_eq : sj = (s1.setReg .x1 (BitVec.ofNat 64 (0x1000 + 4 * 54))).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * 123)) := by
    rw [hsj_def]; simp only [cmJalLeafInstr, execInstrBr, hs1_pc, pc_add_four, se21_leaf]
    rw [← BitVec.ofNat_add, show 0x1000 + 4 * 53 + 4 * 70 = 0x1000 + 4 * 123 by omega]
  -- leafSubroutine (138 steps, 194 cycles, 8 calls)
  have hleaf := execute_leafSubroutine (submission.image .commit) 123 (commitMsgAddr + 256 * idx) 54
    sj true commit_hasLeafSub (by rw [hsj_eq, setPC_pc'])
    (by rw [hsj_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true])
    (by decide)
    (by rw [hsj_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs1_reg .x21 (by decide), hx21])
    (by rw [hsj_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), hs1_reg .x8 (by decide), hx8])
    (by unfold commitMsgAddr; omega) (by unfold commitMsgAddr LENGTH MEMORY_BYTES at *; omega)
    (Or.inr (by unfold commitMsgAddr scratchCompress; omega))
  rcases hleaf with ⟨s2Of, hs2_post, hs2_ex⟩
  have hsj_sc : readDigest sj scratchCompress = readDigest s (commitSaltAddr + 32 * idx) := by
    rw [readDigest_congr sj s1 _ (fun k _ => by rw [hsj_eq, getMem_setPC', getMem_setReg']), hs1_sc]
  have hsj_lo : leafOracle 8 (readDigest s (commitSaltAddr + 32 * idx))
        (fun i => readDigest sj (commitMsgAddr + 256 * idx + 32 * i)) 0 =
      leafOracle 8 (readDigest s (commitSaltAddr + 32 * idx))
        (fun i => readDigest s (commitMsgAddr + 256 * idx + 32 * i)) 0 :=
    leafOracle_congr _ _ 8 _ 0 (fun i _ hi => by
      apply readDigest_congr; intro k hk
      rw [hsj_eq, getMem_setPC', getMem_setReg']
      exact hs1_mem_out _ (Or.inr (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitMsgAddr LENGTH LOG_LENGTH at *; omega)]
        unfold commitMsgAddr scratchCompress; omega)))
  rw [hsj_sc, hsj_lo] at hs2_ex
  -- Post-leaf: copyDigest 21 23 (8) + tailPre (3) + BLTU (1) = 12 steps
  let s3Of : Digest → MachineState := fun d =>
    copyDigestState (s2Of d) scratchCompress (commitLeafAddr + 32 * idx) 0 0 54
  let s4Of : Digest → MachineState := fun d => cmLeafTailPreInstrs.foldl execInstrBr (s3Of d)
  let finOf : Digest → MachineState := fun d => execInstrBr (s4Of d) cmLeafBltuInstr
  have hpost : ∀ d : Digest,
      execute (submission.image .commit) 12 (s2Of d) true = pure ⟨.unfinished, finOf d, 12, 0⟩ ∧
      (finOf d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if idx + 1 < LENGTH then 45 else 66)) ∧
      (finOf d).getReg .x8 = BitVec.ofNat 64 (commitMsgAddr + 256 * (idx + 1)) ∧
      (finOf d).getReg .x18 = BitVec.ofNat 64 (commitSaltAddr + 32 * (idx + 1)) ∧
      (finOf d).getReg .x20 = BitVec.ofNat 64 (idx + 1) ∧
      (finOf d).getReg .x23 = BitVec.ofNat 64 (commitLeafAddr + 32 * (idx + 1)) ∧
      readDigest (finOf d) (commitLeafAddr + 32 * idx) = d ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
        r ≠ .x13 → r ≠ .x18 → r ≠ .x20 → r ≠ .x23 → r ≠ .x28 →
        (finOf d).getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (∀ k < 4, w ≠ BitVec.ofNat 64 (commitLeafAddr + 32 * idx + 8 * k)) →
        (finOf d).getMem w = s.getMem w) := by
    intro d
    have hp := hs2_post d
    have hs2_reg_s : ∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x10 → r ≠ .x11 →
        r ≠ .x12 → r ≠ .x13 → r ≠ .x28 → (s2Of d).getReg r = s.getReg r := by
      intro r h1 h5 h6 h8 h10 h11 h12 h13 h28
      rw [hp.reg_pres r h5 h6 h8 h10 h11 h12 h13 h28, hsj_eq, getReg_setPC',
          getReg_setReg_ne' _ _ h1, hs1_reg r h6]
    have hcp2 := execute_copyDigest (submission.image .commit) 54 .x21 .x23 0 0
      scratchCompress (commitLeafAddr + 32 * idx) (s2Of d) true
      (hasSlice_commitMain 54 _ (by decide) (by decide)) hp.pc_eq
      (by rw [hs2_reg_s .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hx21])
      (by rw [hs2_reg_s .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hx23])
      (by decide) (by decide) (by omega) (by omega)
      (by unfold scratchCompress; omega) (by unfold commitLeafAddr; omega)
      (by omega) (by omega)
      (by unfold scratchCompress MEMORY_BYTES; omega)
      (by unfold commitLeafAddr LENGTH LOG_LENGTH MEMORY_BYTES at *; omega)
      (by unfold commitLeafAddr scratchCompress; omega)
    have hcp2' : execute (submission.image .commit) 8 (s2Of d) true = pure ⟨.unfinished, s3Of d, 8, 0⟩ := hcp2
    have hs3_pc : (s3Of d).pc = BitVec.ofNat 64 (0x1000 + 4 * 62) := by
      simp only [s3Of, copyDigestState, setPC_pc']
    have hs3_reg : ∀ r : Reg, r ≠ .x6 → (s3Of d).getReg r = (s2Of d).getReg r := by
      intro r h6; simp only [s3Of, copyDigestState, getReg_setPC', getReg_setReg_ne',
        setDigestWords_getReg, ne_eq, h6, not_false_eq_true]
    have h3 := execute_linear_block (submission.image .commit) 62 cmLeafTailPreInstrs (s3Of d) true
      (hasSlice_commitMain 62 _ (by decide) (by decide)) hs3_pc cmLeafTailPre_lin (fun k hk => by
        have : k < 3 := by simpa [cmLeafTailPreInstrs] using hk
        interval_cases k <;> rfl)
    change execute _ 3 (s3Of d) true = pure ⟨.unfinished, s4Of d, 3, 0⟩ at h3
    have hs4_pc : (s4Of d).pc = BitVec.ofNat 64 (0x1000 + 4 * 65) := by
      simp only [s4Of, cmLeafTailPreInstrs, List.foldl, execInstrBr, setPC_pc', hs3_pc, pc_add_four]
    have hs4_x18 : (s4Of d).getReg .x18 = BitVec.ofNat 64 (commitSaltAddr + 32 * (idx + 1)) := by
      simp only [s4Of, cmLeafTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hs3_reg .x18 (by decide), hs2_reg_s .x18 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hx18,
        signExtend12_ofNat_lt 32 (by omega)]
      rw [← BitVec.ofNat_add, show commitSaltAddr + 32 * idx + 32 = commitSaltAddr + 32 * (idx + 1) by ring]
    have hs4_x23 : (s4Of d).getReg .x23 = BitVec.ofNat 64 (commitLeafAddr + 32 * (idx + 1)) := by
      simp only [s4Of, cmLeafTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hs3_reg .x23 (by decide), hs2_reg_s .x23 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hx23,
        signExtend12_ofNat_lt 32 (by omega)]
      rw [← BitVec.ofNat_add, show commitLeafAddr + 32 * idx + 32 = commitLeafAddr + 32 * (idx + 1) by ring]
    have hs4_x20 : (s4Of d).getReg .x20 = BitVec.ofNat 64 (idx + 1) := by
      simp only [s4Of, cmLeafTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true,
        hs3_reg .x20 (by decide), hs2_reg_s .x20 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hx20,
        signExtend12_ofNat_lt 1 (by omega)]
      rw [← BitVec.ofNat_add]
    have hs4_x19 : (s4Of d).getReg .x19 = BitVec.ofNat 64 LENGTH := by
      simp only [s4Of, cmLeafTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hs3_reg .x19 (by decide),
        hs2_reg_s .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), hx19]
    have hs4_mem : (s4Of d).mem = (s3Of d).mem := by
      simp only [s4Of, cmLeafTailPreInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hf_bltu : fetch (submission.image .commit) (s4Of d) = some (.base cmLeafBltuInstr) :=
      fetch_of_hasSlice (hasSlice_commitMain 65 [cmLeafBltuInstr] (by decide) (by decide)) (s4Of d) 0 (by decide)
        (by simpa [Nat.add_zero] using hs4_pc)
    have hbltu := execute_step_base _ (s4Of d) true cmLeafBltuInstr hf_bltu rfl rfl
    have hfin_eq : finOf d = (s4Of d).setPC
        (BitVec.ofNat 64 (0x1000 + 4 * (if idx + 1 < LENGTH then 45 else 66))) := by
      simp only [finOf, cmLeafBltuInstr, execInstrBr, hs4_x20, hs4_x19, hs4_pc, se13_leafBack]
      by_cases hlt : idx + 1 < LENGTH
      · have hult : BitVec.ult (BitVec.ofNat 64 (idx + 1)) (BitVec.ofNat 64 LENGTH) = true := by
          rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by decide : LENGTH < 2 ^ 64)]
          exact decide_eq_true hlt
        simp only [hlt, hult, ↓reduceIte, pc_sub_4k 65 20 (by omega)]
      · have hult : BitVec.ult (BitVec.ofNat 64 (idx + 1)) (BitVec.ofNat 64 LENGTH) = false := by
          rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by decide : LENGTH < 2 ^ 64)]
          exact decide_eq_false hlt
        simp only [hlt, hult, Bool.false_eq_true, ↓reduceIte, pc_add_four]
    refine ⟨?_, by rw [hfin_eq, setPC_pc'], ?_, by rw [hfin_eq, getReg_setPC', hs4_x18],
      by rw [hfin_eq, getReg_setPC', hs4_x20], by rw [hfin_eq, getReg_setPC', hs4_x23], ?_, ?_, ?_⟩
    · rw [show (12 : Nat) = 8 + (3 + 1) by omega, execute_compose_pure hcp2', execute_compose_pure h3, hbltu]
      simp only [pure_bind, Execution.charge, instructionCycles, cmLeafBltuInstr]; rfl
    · rw [hfin_eq, getReg_setPC']
      simp only [s4Of, cmLeafTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, reduceCtorEq, not_false_eq_true, hs3_reg .x8 (by decide), hp.x8_eq]
      rw [show commitMsgAddr + 256 * idx + 256 = commitMsgAddr + 256 * (idx + 1) by ring]
    · rw [readDigest_congr (finOf d) (s3Of d) _ (fun k _ => by
            rw [hfin_eq, getMem_setPC']; simp only [MachineState.getMem, hs4_mem])]
      simp only [s3Of, copyDigestState, Nat.add_zero]
      rw [readDigest_congr _ (setDigestWords (s2Of d) (commitLeafAddr + 32 * idx) (readDigest (s2Of d) scratchCompress)) _
            (fun k _ => by simp only [getMem_setPC', getMem_setReg']),
          readDigest_setDigestWords_eq _ _ _ (by unfold commitLeafAddr LENGTH at *; omega), hp.digest_eq]
    · intro r h1 h5 h6 h8 h10 h11 h12 h13 h18 h20 h23 h28
      rw [hfin_eq, getReg_setPC']
      simp only [s4Of, cmLeafTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h18, h20, h23, not_false_eq_true]
      rw [hs3_reg r h6, hs2_reg_s r h1 h5 h6 h8 h10 h11 h12 h13 h28]
    · intro w hnotSc hnotLeaf
      rw [hfin_eq, getMem_setPC', show (s4Of d).getMem w = (s3Of d).getMem w by simp [MachineState.getMem, hs4_mem]]
      simp only [s3Of, copyDigestState, getMem_setPC', getMem_setReg', Nat.add_zero]
      rw [setDigestWords_getMem_outside _ _ _ w hnotLeaf, hp.mem_pres w hnotSc,
          hsj_eq, getMem_setPC', getMem_setReg', hs1_mem_out w (by omega)]
  refine ⟨finOf, fun d => (hpost d).2, ?_⟩
  have h147 : execute (submission.image .commit) (8 + (1 + leafStepCount)) s true =
      (do
        let d ← leafOracle 8 (readDigest s (commitSaltAddr + 32 * idx))
          (fun b => readDigest s (commitMsgAddr + 256 * idx + 32 * b)) 0
        pure ⟨.unfinished, s2Of d, 8 + (1 + leafCycleCount), 8⟩) := by
    rw [execute_compose_pure hcp1', execute_compose_pure hjal, ← hsj_def]
    simp only [instructionCycles, cmJalLeafInstr]
    rw [hs2_ex]
    simp only [bind_assoc, pure_bind, Execution.charge, Nat.add_zero]
  have h147u : ∀ r ∈ support (execute (submission.image .commit) (8 + (1 + leafStepCount)) s true),
      r.exit = .unfinished := by
    rw [h147]; intro r hr; simp at hr; rcases hr with ⟨_, _, hr⟩; rw [← hr]
  rw [show (159 : Nat) = (8 + (1 + leafStepCount)) + 12 by unfold leafStepCount; omega,
      execute_compose_bind h147u, h147]
  simp only [bind_assoc, pure_bind]
  apply congrArg (fun k => _ >>= k); funext d
  rw [(hpost d).1]
  simp only [pure_bind, Execution.charge, Nat.add_zero]
  rw [show 8 + (1 + leafCycleCount) + 12 = 215 by unfold leafCycleCount COMPRESSION_CYCLES; omega]

/-- Full `commit-leaf` loop induction (`count` iterations from `idx`, `idx + count = LENGTH`). -/
theorem execute_commit_leaves (msgBlocks : Nat → Nat → Digest) (salts : Nat → Digest) :
    ∀ (count idx : Nat) (_hpos : 0 < count) (hsum : idx + count = LENGTH) (s : MachineState)
      (leaves0 : Nat → Digest),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 45) →
      s.getReg .x8 = BitVec.ofNat 64 (commitMsgAddr + 256 * idx) →
      s.getReg .x18 = BitVec.ofNat 64 (commitSaltAddr + 32 * idx) →
      s.getReg .x19 = BitVec.ofNat 64 LENGTH →
      s.getReg .x20 = BitVec.ofNat 64 idx →
      s.getReg .x21 = BitVec.ofNat 64 scratchCompress →
      s.getReg .x23 = BitVec.ofNat 64 (commitLeafAddr + 32 * idx) →
      (∀ i, idx ≤ i → i < LENGTH → ∀ b < 8,
        readDigest s (commitMsgAddr + 256 * i + 32 * b) = msgBlocks i b) →
      (∀ i, idx ≤ i → i < LENGTH →
        readDigest s (commitSaltAddr + 32 * i) = salts i) →
      (∀ i < idx, readDigest s (commitLeafAddr + 32 * i) = leaves0 i) →
      ∃ finOf : (Nat → Digest) → MachineState,
        (∀ leaves ∈ support (commitLeavesOracle msgBlocks salts idx count leaves0),
          (finOf leaves).pc = BitVec.ofNat 64 (0x1000 + 4 * 66) ∧
          (∀ i < LENGTH, readDigest (finOf leaves) (commitLeafAddr + 32 * i) = leaves i) ∧
          (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
            r ≠ .x13 → r ≠ .x18 → r ≠ .x20 → r ≠ .x23 → r ≠ .x28 →
            (finOf leaves).getReg r = s.getReg r) ∧
          (∀ w : Word,
            (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
            (w.toNat < commitLeafAddr ∨ commitLeafAddr + 32 * LENGTH ≤ w.toNat) →
            (finOf leaves).getMem w = s.getMem w)) ∧
        execute (submission.image .commit) (159 * count) s true =
          (do
            let leaves ← commitLeavesOracle msgBlocks salts idx count leaves0
            pure ⟨.unfinished, finOf leaves, 215 * count, 8 * count⟩) := by
  intro count
  induction count with
  | zero => intro _ hpos; omega
  | succ count' ih =>
    intro idx _ hsum s leaves0 hpc hx8 hx18 hx19 hx20 hx21 hx23 hmsg hsalt hdone
    have hL : LENGTH = 2 ^ 24 := rfl
    rcases execute_commit_leaf_step idx s (by omega) hpc hx8 hx18 hx19 hx20 hx21 hx23 with
      ⟨stepFin, hsf, hstep_ex⟩
    have hs_eq : readDigest s (commitSaltAddr + 32 * idx) = salts idx := hsalt idx (by omega) (by omega)
    have hlo_eq : leafOracle 8 (readDigest s (commitSaltAddr + 32 * idx))
        (fun b => readDigest s (commitMsgAddr + 256 * idx + 32 * b)) 0 =
        leafOracle 8 (salts idx) (msgBlocks idx) 0 := by
      rw [hs_eq]
      have hcongr : ∀ m acc st, st + m ≤ 8 →
          leafOracle m acc (fun b => readDigest s (commitMsgAddr + 256 * idx + 32 * b)) st =
          leafOracle m acc (msgBlocks idx) st := by
        intro m; induction m with
        | zero => intro _ _ _; rfl
        | succ m' ihm =>
          intro acc st hst
          simp only [leafOracle]
          rw [hmsg idx (by omega) (by omega) st (by omega)]
          exact congrArg (fun k => _ >>= k) (funext fun ans => ihm ans (st + 1) (by omega))
      exact hcongr 8 (salts idx) 0 (by omega)
    rw [hlo_eq] at hstep_ex
    cases count' with
    | zero =>
      have hlast : ¬ (idx + 1 < LENGTH) := by omega
      refine ⟨fun leaves => stepFin (leaves idx), ?_, ?_⟩
      · intro leaves hmem
        simp only [commitLeavesOracle, bind_pure, support_bind, Set.mem_iUnion,
          support_pure, Set.mem_singleton_iff] at hmem
        rcases hmem with ⟨d, _, rfl⟩
        have h := hsf d
        simp only [hlast, ↓reduceIte] at h
        refine ⟨by dsimp only; rw [if_pos rfl]; exact h.1, ?_,
          by intro r h1 h5 h6 h8 h10 h11 h12 h13 h18 h20 h23 h28
             dsimp only; rw [if_pos rfl]; exact h.2.2.2.2.2.2.1 r h1 h5 h6 h8 h10 h11 h12 h13 h18 h20 h23 h28, ?_⟩
        · intro i hi
          dsimp only; rw [if_pos rfl]
          by_cases hii : i = idx
          · subst hii; simpa using h.2.2.2.2.2.1
          · simp only [hii, ↓reduceIte]
            rw [readDigest_congr (stepFin d) s _ (fun k hk => h.2.2.2.2.2.2.2 _
              (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitLeafAddr; omega)]
                          unfold commitLeafAddr scratchCompress; omega))
              (fun l hl => bv_ofNat_ne_of_ne (by unfold commitLeafAddr; omega)
                (by unfold commitLeafAddr; omega) (by omega)))]
            exact hdone i (by omega)
        · intro w hnotSc hnotL
          dsimp only; rw [if_pos rfl]
          exact h.2.2.2.2.2.2.2 w hnotSc (fun k hk heq => by
            have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitLeafAddr; omega)] at this
            omega)
      · simp only [Nat.mul_one, commitLeavesOracle, bind_pure]
        rw [hstep_ex]; simp only [bind_assoc, pure_bind]
        apply congrArg (fun k => _ >>= k); funext d; simp only [ite_true]
    | succ count'' =>
      have hlt : idx + 1 < LENGTH := by omega
      have hsub : ∀ d : Digest,
          let leaves1 := fun i => if i = idx then d else leaves0 i
          ∃ endOf : (Nat → Digest) → MachineState,
            (∀ leaves ∈ support (commitLeavesOracle msgBlocks salts (idx + 1) (count'' + 1) leaves1),
              (endOf leaves).pc = BitVec.ofNat 64 (0x1000 + 4 * 66) ∧
              (∀ i < LENGTH, readDigest (endOf leaves) (commitLeafAddr + 32 * i) = leaves i) ∧
              (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
                r ≠ .x13 → r ≠ .x18 → r ≠ .x20 → r ≠ .x23 → r ≠ .x28 →
                (endOf leaves).getReg r = (stepFin d).getReg r) ∧
              (∀ w : Word,
                (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
                (w.toNat < commitLeafAddr ∨ commitLeafAddr + 32 * LENGTH ≤ w.toNat) →
                (endOf leaves).getMem w = (stepFin d).getMem w)) ∧
            execute (submission.image .commit) (159 * (count'' + 1)) (stepFin d) true =
              (do
                let leaves ← commitLeavesOracle msgBlocks salts (idx + 1) (count'' + 1) leaves1
                pure ⟨.unfinished, endOf leaves, 215 * (count'' + 1), 8 * (count'' + 1)⟩) := by
        intro d; dsimp only
        have h := hsf d; simp only [hlt, ↓reduceIte] at h
        have hmem_pres_msg : ∀ i, idx + 1 ≤ i → i < LENGTH → ∀ b < 8,
            readDigest (stepFin d) (commitMsgAddr + 256 * i + 32 * b) = msgBlocks i b := by
          intro i hi1 hi2 b hb
          rw [readDigest_congr (stepFin d) s _ (fun k hk => h.2.2.2.2.2.2.2 _
            (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitMsgAddr LENGTH at *; omega)]
                        unfold commitMsgAddr scratchCompress; omega))
            (fun l hl => bv_ofNat_ne_of_ne (by unfold commitMsgAddr LENGTH at *; omega)
              (by unfold commitLeafAddr LENGTH at *; omega)
              (by unfold commitMsgAddr commitLeafAddr LENGTH at *; omega)))]
          exact hmsg i (by omega) hi2 b hb
        have hmem_pres_salt : ∀ i, idx + 1 ≤ i → i < LENGTH →
            readDigest (stepFin d) (commitSaltAddr + 32 * i) = salts i := by
          intro i hi1 hi2
          rw [readDigest_congr (stepFin d) s _ (fun k hk => h.2.2.2.2.2.2.2 _
            (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitSaltAddr LENGTH at *; omega)]
                        unfold commitSaltAddr scratchCompress; omega))
            (fun l hl => bv_ofNat_ne_of_ne (by unfold commitSaltAddr LENGTH at *; omega)
              (by unfold commitLeafAddr LENGTH at *; omega)
              (by unfold commitSaltAddr commitLeafAddr LENGTH at *; omega)))]
          exact hsalt i (by omega) hi2
        have hdone1 : ∀ i < idx + 1,
            readDigest (stepFin d) (commitLeafAddr + 32 * i) = (if i = idx then d else leaves0 i) := by
          intro i hi
          by_cases hii : i = idx
          · subst hii; simpa using h.2.2.2.2.2.1
          · simp only [hii, ↓reduceIte]
            rw [readDigest_congr (stepFin d) s _ (fun k hk => h.2.2.2.2.2.2.2 _
              (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitLeafAddr LENGTH at *; omega)]
                          unfold commitLeafAddr scratchCompress; omega))
              (fun l hl => bv_ofNat_ne_of_ne (by unfold commitLeafAddr LENGTH at *; omega)
                (by unfold commitLeafAddr LENGTH at *; omega) (by omega)))]
            exact hdone i (by omega)
        exact ih (idx + 1) (by omega) (by omega) (stepFin d) (fun i => if i = idx then d else leaves0 i)
          h.1 h.2.1 h.2.2.1
          (by rw [h.2.2.2.2.2.2.1 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx19])
          h.2.2.2.1
          (by rw [h.2.2.2.2.2.2.1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx21])
          h.2.2.2.2.1 hmem_pres_msg hmem_pres_salt hdone1
      choose endOf hend hex using hsub
      -- Note: `commitLeavesOracle` never overwrites `leaves idx` for indices `≥ idx + 1`!
      have hleaf_idx_stable : ∀ (m st : Nat) (f : Nat → Digest) (g : Nat → Digest),
          g ∈ support (commitLeavesOracle msgBlocks salts st m f) → idx < st → g idx = f idx := by
        intro m; induction m with
        | zero => intro st f g hg _; simp [commitLeavesOracle] at hg; rw [hg]
        | succ m' ihm =>
          intro st f g hg hlt'
          simp only [commitLeavesOracle, support_bind, Set.mem_iUnion] at hg
          rcases hg with ⟨ans, _, hg'⟩
          have h1 := ihm (st + 1) _ g hg' (by omega)
          rw [h1]; simp [show idx ≠ st by omega]
      let combEnd : (Nat → Digest) → MachineState := fun leaves => endOf (leaves idx) leaves
      refine ⟨combEnd, ?_, ?_⟩
      · intro leaves hmem
        rw [commitLeavesOracle, support_bind] at hmem
        simp only [Set.mem_iUnion] at hmem
        rcases hmem with ⟨d, _, hmem'⟩
        have hidx_val : leaves idx = d := by
          have := hleaf_idx_stable (count'' + 1) (idx + 1) (fun i => if i = idx then d else leaves0 i)
            leaves hmem' (by omega)
          simpa using this
        have he := hend d leaves hmem'
        have hs := hsf d
        dsimp only [combEnd]; rw [hidx_val]
        refine ⟨he.1, he.2.1,
          fun r h1 h5 h6 h8 h10 h11 h12 h13 h18 h20 h23 h28 =>
            (he.2.2.1 r h1 h5 h6 h8 h10 h11 h12 h13 h18 h20 h23 h28).trans
              (hs.2.2.2.2.2.2.1 r h1 h5 h6 h8 h10 h11 h12 h13 h18 h20 h23 h28),
          fun w hnotSc hnotL =>
            (he.2.2.2 w hnotSc hnotL).trans (hs.2.2.2.2.2.2.2 w hnotSc (fun k hk heq => by
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitLeafAddr; omega)] at this
              omega))⟩
      · have h1u : ∀ r ∈ support (execute (submission.image .commit) 159 s true), r.exit = .unfinished := by
          rw [hstep_ex]; intro r hr; simp at hr; rcases hr with ⟨_, _, hr⟩; rw [← hr]
        rw [show 159 * (count'' + 1 + 1) = 159 + 159 * (count'' + 1) by ring,
            execute_compose_bind h1u, hstep_ex]
        simp only [commitLeavesOracle, bind_assoc, pure_bind]
        apply congrArg (fun k => leafOracle 8 (salts idx) (msgBlocks idx) 0 >>= k)
        funext d
        rw [hex d]
        simp only [bind_assoc, pure_bind]
        apply bind_congr_of_forall_mem_support
        intro leaves hmem
        have hidx_val : leaves idx = d := by
          have := hleaf_idx_stable (count'' + 1) (idx + 1) (fun i => if i = idx then d else leaves0 i)
            leaves hmem (by omega)
          simpa using this
        simp only [Execution.charge, combEnd, hidx_val]
        rw [show 215 + 215 * (count'' + 1) = 215 * (count'' + 1 + 1) by ring,
            show 8 + 8 * (count'' + 1) = 8 * (count'' + 1 + 1) by ring]

/-- Single iteration (`68..77`, `10` steps, `17` cycles, `1` oracle call) of `commit-parent`. -/
private theorem execute_commit_parent_step (node : Nat) (s : MachineState)
    (hlo : 16 ≤ node) (hhi : node < LENGTH)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 68))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 commitTrapdoorAddr)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 15)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 node) :
    let L := readDigest s (commitTrapdoorAddr + 32 * (2 * node))
    let R := readDigest s (commitTrapdoorAddr + 32 * (2 * node + 1))
    ∃ finOf : Digest → MachineState,
      (∀ d : Digest,
        (finOf d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if node = 16 then 78 else 68)) ∧
        (finOf d).getReg .x20 = BitVec.ofNat 64 (node - 1) ∧
        readDigest (finOf d) (commitTrapdoorAddr + 32 * node) = d ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x20 →
          (finOf d).getReg r = s.getReg r) ∧
        (∀ w : Word,
          (∀ k < 4, w ≠ BitVec.ofNat 64 (commitTrapdoorAddr + 32 * node + 8 * k)) →
          (finOf d).getMem w = s.getMem w)) ∧
      execute (submission.image .commit) 10 s true =
        (do
          let d ← World.query (.inr (.inl (R ++ L)))
          pure ⟨.unfinished, finOf d, 17, 1⟩) := by
  dsimp only
  have hL : LENGTH = 2 ^ 24 := rfl
  have hMb : MEMORY_BYTES = 2 ^ 36 := rfl
  have h7 := execute_linear_block (submission.image .commit) 68 cmParPrepInstrs s true
    (hasSlice_commitMain 68 _ (by decide) (by decide)) hpc cmParPrep_lin (fun k hk => by
      have : k < 7 := by simpa [cmParPrepInstrs] using hk
      interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cmParPrepInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [← hs1_def] at h7
  change execute _ 7 s true = pure ⟨.unfinished, s1, 7, 0⟩ at h7
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 75) := by
    simp only [hs1_def, cmParPrepInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, cmParPrepInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      s1.getReg r = s.getReg r := by
    intro r h5 h6 h7' h10 h11 h12 h13
    simp only [hs1_def, cmParPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h5, h6, h7', h10, h11, h12, h13, not_false_eq_true]
  have hs1_x5 : s1.getReg .x5 = 0#64 := by
    simp only [hs1_def, cmParPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]; rfl
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 (commitTrapdoorAddr + 64 * node) := by
    simp only [hs1_def, cmParPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx9, hx20,
      show (6#6 : BitVec 6).toNat = 6 from rfl, bv_ofNat_shl]
    rw [← BitVec.ofNat_add]; congr 1; ring
  have hs1_x11 : s1.getReg .x11 = 64#64 := by
    simp only [hs1_def, cmParPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 64 (by omega), BitVec.zero_add]; rfl
  have hs1_x12 : s1.getReg .x12 = BitVec.ofNat 64 (commitTrapdoorAddr + 32 * node) := by
    simp only [hs1_def, cmParPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx9, hx20,
      show (5#6 : BitVec 6).toNat = 5 from rfl, bv_ofNat_shl]
    rw [← BitVec.ofNat_add]; congr 1; ring
  have hs1_x13 : s1.getReg .x13 = 0#64 := by
    simp only [hs1_def, cmParPrepInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true,
      signExtend12_ofNat_lt 0 (by omega), BitVec.zero_add]; rfl
  -- ECALL compress (1 step, 8 cycles, 1 call)
  have hf_ec : fetch (submission.image .commit) s1 = some (.base .ECALL) :=
    fetch_of_hasSlice (hasSlice_commitMain 75 [.ECALL] (by decide) (by decide)) s1 0 (by decide)
      (by simpa [Nat.add_zero] using hs1_pc)
  have hbuf : readBuffer s1 (commitTrapdoorAddr + 64 * node) 64 =
      readDigest s (commitTrapdoorAddr + 32 * (2 * node + 1)) ++
      readDigest s (commitTrapdoorAddr + 32 * (2 * node)) := by
    rw [readBuffer_64_eq_readDigest s1 (commitTrapdoorAddr + 64 * node) (by unfold commitTrapdoorAddr; omega)]
    have h1 : commitTrapdoorAddr + 64 * node + 32 = commitTrapdoorAddr + 32 * (2 * node + 1) := by ring
    have h2 : commitTrapdoorAddr + 64 * node = commitTrapdoorAddr + 32 * (2 * node) := by ring
    rw [h1, h2,
        readDigest_congr s1 s _ (fun k _ => by simp [MachineState.getMem, hs1_mem]),
        readDigest_congr s1 s _ (fun k _ => by simp [MachineState.getMem, hs1_mem])]
  have hec := execute_step_compress (submission.image .commit) s1 true
    (commitTrapdoorAddr + 64 * node) (commitTrapdoorAddr + 32 * node)
    hf_ec hs1_x5 hs1_x10 hs1_x11 hs1_x12 hs1_x13
    (by unfold commitTrapdoorAddr; omega)
    (by unfold commitTrapdoorAddr LENGTH LOG_LENGTH MEMORY_BYTES at *; omega)
    (by unfold commitTrapdoorAddr; omega)
    (by unfold commitTrapdoorAddr LENGTH LOG_LENGTH MEMORY_BYTES at *; omega)
  rw [hbuf] at hec
  -- Tail: ADDI x20, x20, -1 (76) + BNE x20, x19, 68 (77)
  let s2Of : Digest → MachineState := fun d =>
    (setDigestWords s1 (commitTrapdoorAddr + 32 * node) d).setPC (BitVec.ofNat 64 (0x1000 + 4 * 76))
  let s3Of : Digest → MachineState := fun d => execInstrBr (s2Of d) cmParDecInstr
  let finOf : Digest → MachineState := fun d => execInstrBr (s3Of d) cmParBneInstr
  have hwa : ∀ d : Digest, writeBits s1 (BitVec.ofNat 64 (commitTrapdoorAddr + 32 * node)) d = s2Of d := by
    intro d
    simp only [s2Of]
    rw [writeBits_256_eq_setDigestWords s1 (commitTrapdoorAddr + 32 * node) d
          (by unfold commitTrapdoorAddr; omega),
        hs1_pc, pc_add_four]
  have htail : ∀ d : Digest,
      execute (submission.image .commit) 2 (s2Of d) true = pure ⟨.unfinished, finOf d, 2, 0⟩ ∧
      (finOf d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if node = 16 then 78 else 68)) ∧
      (finOf d).getReg .x20 = BitVec.ofNat 64 (node - 1) ∧
      readDigest (finOf d) (commitTrapdoorAddr + 32 * node) = d ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x20 →
        (finOf d).getReg r = s.getReg r) ∧
      (∀ w : Word,
        (∀ k < 4, w ≠ BitVec.ofNat 64 (commitTrapdoorAddr + 32 * node + 8 * k)) →
        (finOf d).getMem w = s.getMem w) := by
    intro d
    have hf1 : fetch (submission.image .commit) (s2Of d) = some (.base cmParDecInstr) :=
      fetch_of_hasSlice (hasSlice_commitMain 76 [cmParDecInstr] (by decide) (by decide)) (s2Of d) 0 (by decide)
        (by simp [s2Of, setPC_pc'])
    have hd1 := execute_step_base _ (s2Of d) true cmParDecInstr hf1 rfl rfl
    have hs3_pc : (s3Of d).pc = BitVec.ofNat 64 (0x1000 + 4 * 77) := by
      simp only [s3Of, cmParDecInstr, execInstrBr, setPC_pc', s2Of, pc_add_four]
    have hs3_x20 : (s3Of d).getReg .x20 = BitVec.ofNat 64 (node - 1) := by
      simp only [s3Of, cmParDecInstr, execInstrBr, getReg_setPC', getReg_setReg_eq', s2Of,
        setDigestWords_getReg, ne_eq, reduceCtorEq, not_false_eq_true,
        hs1_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hx20, se12_neg1]
      rw [← sub_eq_add_neg, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
          bv_ofNat_sub node 1 (by omega) (by omega)]
    have hs3_x19 : (s3Of d).getReg .x19 = BitVec.ofNat 64 15 := by
      simp only [s3Of, cmParDecInstr, execInstrBr, getReg_setPC', getReg_setReg_ne', s2Of,
        setDigestWords_getReg, ne_eq, reduceCtorEq, not_false_eq_true,
        hs1_reg .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx19]
    have hf2 : fetch (submission.image .commit) (s3Of d) = some (.base cmParBneInstr) :=
      fetch_of_hasSlice (hasSlice_commitMain 77 [cmParBneInstr] (by decide) (by decide)) (s3Of d) 0 (by decide)
        (by simpa [Nat.add_zero] using hs3_pc)
    have hd2 := execute_step_base _ (s3Of d) true cmParBneInstr hf2 rfl rfl
    have hfin_eq : finOf d = (s3Of d).setPC
        (BitVec.ofNat 64 (0x1000 + 4 * (if node = 16 then 78 else 68))) := by
      simp only [finOf, cmParBneInstr, execInstrBr, hs3_x20, hs3_x19, hs3_pc, se13_parBack]
      by_cases h16 : node = 16
      · subst h16; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pc_add_four]
      · have hne : BitVec.ofNat 64 (node - 1) ≠ BitVec.ofNat 64 15 :=
          bv_ofNat_ne_of_ne (by omega) (by decide) (by omega)
        simp only [h16, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true,
          pc_sub_4k 77 9 (by omega)]
    have hfin_mem : ∀ w, (finOf d).getMem w = (setDigestWords s1 (commitTrapdoorAddr + 32 * node) d).getMem w := by
      intro w; rw [hfin_eq, getMem_setPC']
      simp only [s3Of, cmParDecInstr, execInstrBr, getMem_setPC', getMem_setReg', s2Of]
    refine ⟨?_, by rw [hfin_eq, setPC_pc'], by rw [hfin_eq, getReg_setPC', hs3_x20], ?_, ?_, ?_⟩
    · rw [show (2 : Nat) = 1 + 1 from rfl, execute_compose_pure hd1, hd2]
      simp only [pure_bind, Execution.charge, instructionCycles, cmParDecInstr, cmParBneInstr]; rfl
    · rw [readDigest_congr (finOf d) (setDigestWords s1 (commitTrapdoorAddr + 32 * node) d) _ (fun k _ => hfin_mem _),
          readDigest_setDigestWords_eq _ _ _ (by unfold commitTrapdoorAddr LENGTH at *; omega)]
    · intro r h5 h6 h7' h10 h11 h12 h13 h20
      rw [hfin_eq, getReg_setPC']
      simp only [s3Of, cmParDecInstr, execInstrBr, getReg_setPC', getReg_setReg_ne', s2Of,
        setDigestWords_getReg, ne_eq, h20, not_false_eq_true]
      exact hs1_reg r h5 h6 h7' h10 h11 h12 h13
    · intro w hnot
      rw [hfin_mem w, setDigestWords_getMem_outside _ _ _ w hnot]
      simp [MachineState.getMem, hs1_mem]
  refine ⟨finOf, fun d => (htail d).2, ?_⟩
  have h8 : execute (submission.image .commit) (7 + 1) s true =
      (do
        let d ← World.query (.inr (.inl (readDigest s (commitTrapdoorAddr + 32 * (2 * node + 1)) ++
          readDigest s (commitTrapdoorAddr + 32 * (2 * node)))))
        pure ⟨.unfinished, s2Of d, 7 + COMPRESSION_CYCLES, 1⟩) := by
    rw [execute_compose_pure h7, hec]
    simp only [bind_assoc, pure_bind]
    apply congrArg (fun k => _ >>= k); funext (d : Digest)
    have hch : (Execution.mk .unfinished
        (writeBits s1 (BitVec.ofNat 64 (commitTrapdoorAddr + 32 * node)) d)
        COMPRESSION_CYCLES 1).charge 7 0 =
        ⟨.unfinished, s2Of d, 7 + COMPRESSION_CYCLES, 1⟩ := by
      rw [hwa d]; rfl
    exact congrArg pure hch
  have h8u : ∀ r ∈ support (execute (submission.image .commit) (7 + 1) s true), r.exit = .unfinished := by
    intro r hr; rw [h8] at hr
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨_, _, rfl⟩; rfl
  rw [show (10 : Nat) = (7 + 1) + 2 by omega, execute_compose_bind h8u, h8]
  simp only [bind_assoc, pure_bind]
  apply congrArg (fun k => _ >>= k); funext d; rw [(htail d).1]
  simp only [pure_bind, Execution.charge, Nat.add_zero]
  rw [show 7 + COMPRESSION_CYCLES + 2 = 17 by unfold COMPRESSION_CYCLES; omega]

/-- Full `commit-parent` loop induction (`count` iterations from `top` down to `16`, `top = 15 + count`). -/
theorem execute_commit_parents :
    ∀ (count top : Nat) (_hpos : 0 < count) (hsum : top = 15 + count) (hhi : top < LENGTH)
      (s : MachineState) (heap0 : Nat → Digest),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 68) →
      s.getReg .x9 = BitVec.ofNat 64 commitTrapdoorAddr →
      s.getReg .x19 = BitVec.ofNat 64 15 →
      s.getReg .x20 = BitVec.ofNat 64 top →
      (∀ u, top < u → u < 2 * LENGTH → readDigest s (commitTrapdoorAddr + 32 * u) = heap0 u) →
      ∃ finOf : (Nat → Digest) → MachineState,
        (∀ heap ∈ support (commitParentsOracle top count heap0),
          (finOf heap).pc = BitVec.ofNat 64 (0x1000 + 4 * 78) ∧
          (∀ u, 16 ≤ u → u < 2 * LENGTH → readDigest (finOf heap) (commitTrapdoorAddr + 32 * u) = heap u) ∧
          (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x20 →
            (finOf heap).getReg r = s.getReg r) ∧
          (∀ w : Word,
            (w.toNat < commitTrapdoorAddr + 512 ∨ commitTrapdoorAddr + 32 * (top + 1) ≤ w.toNat) →
            (finOf heap).getMem w = s.getMem w)) ∧
        execute (submission.image .commit) (10 * count) s true =
          (do
            let heap ← commitParentsOracle top count heap0
            pure ⟨.unfinished, finOf heap, 17 * count, count⟩) := by
  intro count
  induction count with
  | zero => intro _ hpos; omega
  | succ count' ih =>
    intro top _ hsum hhi s heap0 hpc hx9 hx19 hx20 hheap
    rcases execute_commit_parent_step top s (by omega) hhi hpc hx9 hx19 hx20 with
      ⟨stepFin, hsf, hstep_ex⟩
    have hL : readDigest s (commitTrapdoorAddr + 32 * (2 * top)) = heap0 (2 * top) :=
      hheap (2 * top) (by omega) (by omega)
    have hR : readDigest s (commitTrapdoorAddr + 32 * (2 * top + 1)) = heap0 (2 * top + 1) :=
      hheap (2 * top + 1) (by omega) (by omega)
    rw [hL, hR] at hstep_ex
    cases count' with
    | zero =>
      have h16 : top = 16 := by omega
      subst h16
      have hL : LENGTH = 2 ^ 24 := rfl
      refine ⟨fun heap => stepFin (heap 16), ?_, ?_⟩
      · intro heap hmem
        simp only [commitParentsOracle, support_bind, Set.mem_iUnion,
          support_pure, Set.mem_singleton_iff] at hmem
        rcases hmem with ⟨d, _, rfl⟩
        have h := hsf d; simp only [↓reduceIte] at h
        have htop : (if (16 : Nat) = 16 then d else heap0 16) = d := if_pos rfl
        dsimp only
        rw [htop]
        refine ⟨h.1, ?_, h.2.2.2.1, ?_⟩
        · intro u hu1 hu2
          by_cases hut : u = 16
          · subst hut; rw [htop]; exact h.2.2.1
          · simp only [hut, ↓reduceIte]
            rw [readDigest_congr (stepFin d) s _ (fun k hk => h.2.2.2.2 _ (fun l hl =>
              bv_ofNat_ne_of_ne (by unfold commitTrapdoorAddr; omega)
                (by unfold commitTrapdoorAddr; omega) (by omega)))]
            exact hheap u (by omega) hu2
        · intro w hout
          exact h.2.2.2.2 w (fun k hk heq => by
            have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitTrapdoorAddr; omega)] at this
            omega)
      · simp only [Nat.mul_one]
        conv_rhs => rw [commitParentsOracle]
        rw [hstep_ex]; simp only [bind_assoc, pure_bind]
        exact congrArg
          ((World.query (.inr (.inl (heap0 (2 * 16 + 1) ++ heap0 (2 * 16)))) : OracleComp World Digest) >>= ·)
          (funext fun (d : Digest) => by
            have htop : (if (16 : Nat) = 16 then d else heap0 16) = d := if_pos rfl
            exact congrArg (fun x => (pure ⟨.unfinished, stepFin x, 17, 1⟩ : OracleComp World Execution)) htop.symm)
    | succ count'' =>
      have hne16 : top ≠ 16 := by omega
      have hsub : ∀ d : Digest,
          let heap1 := fun i => if i = top then d else heap0 i
          ∃ endOf : (Nat → Digest) → MachineState,
            (∀ heap ∈ support (commitParentsOracle (top - 1) (count'' + 1) heap1),
              (endOf heap).pc = BitVec.ofNat 64 (0x1000 + 4 * 78) ∧
              (∀ u, 16 ≤ u → u < 2 * LENGTH → readDigest (endOf heap) (commitTrapdoorAddr + 32 * u) = heap u) ∧
              (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x20 →
                (endOf heap).getReg r = (stepFin d).getReg r) ∧
              (∀ w : Word,
                (w.toNat < commitTrapdoorAddr + 512 ∨ commitTrapdoorAddr + 32 * top ≤ w.toNat) →
                (endOf heap).getMem w = (stepFin d).getMem w)) ∧
            execute (submission.image .commit) (10 * (count'' + 1)) (stepFin d) true =
              (do
                let heap ← commitParentsOracle (top - 1) (count'' + 1) heap1
                pure ⟨.unfinished, endOf heap, 17 * (count'' + 1), count'' + 1⟩) := by
        intro d; dsimp only
        have h := hsf d; simp only [hne16, ↓reduceIte] at h
        have hheap1 : ∀ u, top - 1 < u → u < 2 * LENGTH →
            readDigest (stepFin d) (commitTrapdoorAddr + 32 * u) = (if u = top then d else heap0 u) := by
          intro u hu1 hu2
          by_cases hut : u = top
          · subst hut; simpa using h.2.2.1
          · simp only [hut, ↓reduceIte]
            rw [readDigest_congr (stepFin d) s _ (fun k hk => h.2.2.2.2 _ (fun l hl =>
              bv_ofNat_ne_of_ne (by unfold commitTrapdoorAddr LENGTH LOG_LENGTH at *; omega)
                (by unfold commitTrapdoorAddr LENGTH LOG_LENGTH at *; omega) (by omega)))]
            exact hheap u (by omega) hu2
        have hrec := ih (top - 1) (by omega) (by omega) (by omega) (stepFin d)
          (fun i => if i = top then d else heap0 i) h.1
          (by rw [h.2.2.2.1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), hx9])
          (by rw [h.2.2.2.1 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), hx19])
          h.2.1 hheap1
        simpa [show top - 1 + 1 = top by omega] using hrec
      choose endOf hend hex using hsub
      have htop_stable : ∀ (m hi : Nat) (f g : Nat → Digest),
          g ∈ support (commitParentsOracle hi m f) → hi < top → g top = f top := by
        intro m; induction m with
        | zero => intro hi f g hg _; simp [commitParentsOracle] at hg; rw [hg]
        | succ m' ihm =>
          intro hi f g hg hlt
          simp only [commitParentsOracle, support_bind, Set.mem_iUnion] at hg
          rcases hg with ⟨ans, _, hg'⟩
          rw [ihm (hi - 1) _ g hg' (by omega)]; simp [show top ≠ hi by omega]
      let combEnd : (Nat → Digest) → MachineState := fun heap => endOf (heap top) heap
      refine ⟨combEnd, ?_, ?_⟩
      · intro heap hmem
        rw [commitParentsOracle, support_bind] at hmem
        simp only [Set.mem_iUnion] at hmem
        rcases hmem with ⟨d, _, hmem'⟩
        have htv : heap top = d := by
          have := htop_stable (count'' + 1) (top - 1) (fun i => if i = top then d else heap0 i)
            heap hmem' (by omega)
          simpa using this
        have he := hend d heap hmem'
        have hs := hsf d
        dsimp only [combEnd]; rw [htv]
        refine ⟨he.1, he.2.1,
          fun r h5 h6 h7' h10 h11 h12 h13 h20 =>
            (he.2.2.1 r h5 h6 h7' h10 h11 h12 h13 h20).trans
              (hs.2.2.2.1 r h5 h6 h7' h10 h11 h12 h13 h20),
          fun w hout =>
            (he.2.2.2 w (by omega)).trans (hs.2.2.2.2 w (fun k hk heq => by
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitTrapdoorAddr LENGTH LOG_LENGTH at *; omega)] at this
              omega))⟩
      · have h1u : ∀ r ∈ support (execute (submission.image .commit) 10 s true), r.exit = .unfinished := by
          intro r hr; rw [hstep_ex] at hr
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨_, _, rfl⟩; rfl
        rw [show 10 * (count'' + 1 + 1) = 10 + 10 * (count'' + 1) by ring,
            execute_compose_bind h1u, hstep_ex]
        conv_rhs => rw [commitParentsOracle]
        simp only [bind_assoc, pure_bind]
        apply congrArg (fun k => _ >>= k); funext d; rw [hex d]
        simp only [bind_assoc, pure_bind]
        apply bind_congr_of_forall_mem_support
        intro heap hmem
        have htv : heap top = d := by
          have := htop_stable (count'' + 1) (top - 1) (fun i => if i = top then d else heap0 i)
            heap hmem (by omega)
          simpa using this
        simp only [Execution.charge, combEnd, htv]
        rw [show 17 + 17 * (count'' + 1) = 17 * (count'' + 1 + 1) by omega,
            show 1 + (count'' + 1) = count'' + 1 + 1 by omega]

/-! ## Section 4: Cap Copy (`78..93`), `bfEncode0Sub` (`94`), `cosetTreeSub` (`95..106`), Output & Halt (`107..122`) -/

private theorem execute_commit_caps_loop (caps : Fin 16 → Digest) :
    ∀ (rem idx : Nat) (_hpos : 0 < rem) (hsum : idx + rem = 16) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 81) →
      s.getReg .x20 = BitVec.ofNat 64 idx →
      s.getReg .x23 = BitVec.ofNat 64 (commitTrapdoorAddr + 512 + 32 * idx) →
      s.getReg .x22 = BitVec.ofNat 64 (scratchY0 + 32 * idx) →
      (∀ i (hi : i < idx), readDigest s (scratchY0 + 32 * i) = caps ⟨i, by omega⟩) →
      (∀ i (_hlo : idx ≤ i) (hi : i < 16), readDigest s (commitTrapdoorAddr + 512 + 32 * i) = caps ⟨i, hi⟩) →
      ∃ fin : MachineState,
        fin.pc = BitVec.ofNat 64 (0x1000 + 4 * 94) ∧
        (∀ i (hi : i < 16), readDigest fin (scratchY0 + 32 * i) = caps ⟨i, hi⟩) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x20 → r ≠ .x22 → r ≠ .x23 → fin.getReg r = s.getReg r) ∧
        (∀ w : Word, (w.toNat < scratchY0 ∨ scratchY0 + 512 ≤ w.toNat) → fin.getMem w = s.getMem w) ∧
        execute (submission.image .commit) (13 * rem) s true = pure ⟨.unfinished, fin, 13 * rem, 0⟩ := by
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ rem' ih =>
    intro idx _ hsum s hpc hx20 hx23 hx22 hdone htodo
    have hcp := execute_copyDigest (submission.image .commit) 81 .x23 .x22 0 0
      (commitTrapdoorAddr + 512 + 32 * idx) (scratchY0 + 32 * idx) s true
      (hasSlice_commitMain 81 _ (by decide) (by decide)) hpc hx23 hx22
      (by decide) (by decide) (by omega) (by omega)
      (by unfold commitTrapdoorAddr; omega) (by unfold scratchY0; omega)
      (by omega) (by omega)
      (by unfold commitTrapdoorAddr MEMORY_BYTES; omega)
      (by unfold scratchY0 MEMORY_BYTES; omega)
      (by unfold commitTrapdoorAddr scratchY0; omega)
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = copyDigestState s (commitTrapdoorAddr + 512 + 32 * idx) (scratchY0 + 32 * idx) 0 0 81 := ⟨_, rfl⟩
    have hcp' : execute (submission.image .commit) 8 s true = pure ⟨.unfinished, s1, 8, 0⟩ := by rw [hs1_def]; exact hcp
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 89) := by rw [hs1_def]; simp [copyDigestState, setPC_pc']
    have hs1_reg : ∀ r : Reg, r ≠ .x6 → s1.getReg r = s.getReg r := by
      intro r h6; rw [hs1_def]; simp [copyDigestState, getReg_setPC', getReg_setReg_ne', setDigestWords_getReg, h6]
    have h4 := execute_linear_block (submission.image .commit) 89 cmCapsTailPreInstrs s1 true
      (hasSlice_commitMain 89 _ (by decide) (by decide)) hs1_pc cmCapsTailPre_lin (fun k hk => by
        have : k < 4 := by simpa [cmCapsTailPreInstrs] using hk
        interval_cases k <;> rfl)
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cmCapsTailPreInstrs.foldl execInstrBr s1 := ⟨_, rfl⟩
    rw [← hs2_def] at h4
    change execute _ 4 s1 true = pure ⟨.unfinished, s2, 4, 0⟩ at h4
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 93) := by
      simp only [hs2_def, cmCapsTailPreInstrs, List.foldl, execInstrBr, setPC_pc', hs1_pc, pc_add_four]
    have hs2_mem : s2.mem = s1.mem := by
      simp only [hs2_def, cmCapsTailPreInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs2_x20 : s2.getReg .x20 = BitVec.ofNat 64 (idx + 1) := by
      simp only [hs2_def, cmCapsTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs1_reg .x20 (by decide), hx20,
        signExtend12_ofNat_lt 1 (by omega)]
      rw [← BitVec.ofNat_add]
    have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 16 := by
      simp only [hs2_def, cmCapsTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_x0', signExtend12_ofNat_lt 16 (by omega), BitVec.zero_add]; rfl
    have hs2_x23 : s2.getReg .x23 = BitVec.ofNat 64 (commitTrapdoorAddr + 512 + 32 * (idx + 1)) := by
      simp only [hs2_def, cmCapsTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs1_reg .x23 (by decide), hx23,
        signExtend12_ofNat_lt 32 (by omega)]
      rw [← BitVec.ofNat_add, show commitTrapdoorAddr + 512 + 32 * idx + 32 = commitTrapdoorAddr + 512 + 32 * (idx + 1) by ring]
    have hs2_x22 : s2.getReg .x22 = BitVec.ofNat 64 (scratchY0 + 32 * (idx + 1)) := by
      simp only [hs2_def, cmCapsTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs1_reg .x22 (by decide), hx22,
        signExtend12_ofNat_lt 32 (by omega)]
      rw [← BitVec.ofNat_add, show scratchY0 + 32 * idx + 32 = scratchY0 + 32 * (idx + 1) by ring]
    have hf_bne : fetch (submission.image .commit) s2 = some (.base cmCapsBneInstr) :=
      fetch_of_hasSlice (hasSlice_commitMain 93 [cmCapsBneInstr] (by decide) (by decide)) s2 0 (by decide)
        (by simpa [Nat.add_zero] using hs2_pc)
    have hbne := execute_step_base _ s2 true cmCapsBneInstr hf_bne rfl rfl
    obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = execInstrBr s2 cmCapsBneInstr := ⟨_, rfl⟩
    have hs3_eq : s3 = s2.setPC (BitVec.ofNat 64 (0x1000 + 4 * (if idx + 1 = 16 then 94 else 81))) := by
      rw [hs3_def]; simp only [cmCapsBneInstr, execInstrBr, hs2_x20, hs2_x6, hs2_pc, se13_capBack]
      by_cases h16 : idx + 1 = 16
      · rw [h16]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pc_add_four]
      · have hne : BitVec.ofNat 64 (idx + 1) ≠ BitVec.ofNat 64 16 :=
          bv_ofNat_ne_of_ne (by omega) (by decide) h16
        simp only [h16, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true, pc_sub_4k 93 12 (by omega)]
    have h13 : execute (submission.image .commit) 13 s true = pure ⟨.unfinished, s3, 13, 0⟩ := by
      rw [show (13 : Nat) = 8 + (4 + 1) by omega, execute_compose_pure hcp', execute_compose_pure h4, hbne, ← hs3_def]
      simp only [pure_bind, Execution.charge, instructionCycles, cmCapsBneInstr]
    have hs3_mem_out : ∀ w : Word, (w.toNat < scratchY0 + 32 * idx ∨ scratchY0 + 32 * idx + 32 ≤ w.toNat) →
        s3.getMem w = s.getMem w := by
      intro w hout
      rw [hs3_eq, getMem_setPC', show s2.getMem w = s1.getMem w by simp [MachineState.getMem, hs2_mem], hs1_def]
      exact copyDigestState_getMem_of_outside s _ _ 0 0 81 w (by unfold scratchY0; omega) hout
    have hs3_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x20 → r ≠ .x22 → r ≠ .x23 → s3.getReg r = s.getReg r := by
      intro r h6 h20 h22 h23
      rw [hs3_eq, getReg_setPC']
      simp only [hs2_def, cmCapsTailPreInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h6, h20, h22, h23, not_false_eq_true]
      exact hs1_reg r h6
    have hdone1 : ∀ i (hi : i < idx + 1), readDigest s3 (scratchY0 + 32 * i) = caps ⟨i, by omega⟩ := by
      intro i hi
      by_cases hii : i = idx
      · subst hii
        rw [readDigest_congr s3 s1 _ (fun k _ => by rw [hs3_eq, getMem_setPC']; simp [MachineState.getMem, hs2_mem]),
            hs1_def]
        simp only [copyDigestState, Nat.add_zero]
        rw [readDigest_congr _ (setDigestWords s (scratchY0 + 32 * i) (readDigest s (commitTrapdoorAddr + 512 + 32 * i))) _
              (fun k _ => by simp only [getMem_setPC', getMem_setReg']),
            readDigest_setDigestWords_eq _ _ _ (by unfold scratchY0; omega)]
        exact htodo i (by omega) (by omega)
      · rw [readDigest_congr s3 s _ (fun k hk => hs3_mem_out _ (Or.inl (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]; omega)))]
        exact hdone i (by omega)
    cases rem' with
    | zero =>
      have h16 : idx + 1 = 16 := by omega
      simp only [h16, ↓reduceIte] at hs3_eq
      refine ⟨s3, by rw [hs3_eq, setPC_pc'], fun i hi => hdone1 i (by omega), hs3_reg,
        fun w hout => hs3_mem_out w (by omega), by simpa [Nat.mul_one] using h13⟩
    | succ rem'' =>
      have hne16 : idx + 1 ≠ 16 := by omega
      simp only [hne16, ↓reduceIte] at hs3_eq
      rcases ih (idx + 1) (by omega) (by omega) s3 (by rw [hs3_eq, setPC_pc'])
        (by rw [hs3_eq, getReg_setPC', hs2_x20])
        (by rw [hs3_eq, getReg_setPC', hs2_x23])
        (by rw [hs3_eq, getReg_setPC', hs2_x22])
        hdone1
        (fun i hi1 hi2 => by
          rw [readDigest_congr s3 s _ (fun k hk => hs3_mem_out _ (Or.inr (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitTrapdoorAddr; omega)]
            unfold commitTrapdoorAddr scratchY0; omega)))]
          exact htodo i (by omega) hi2) with
        ⟨fin, hfin_pc, hfin_y, hfin_reg, hfin_mem, hrest⟩
      refine ⟨fin, hfin_pc, hfin_y,
        fun r h6 h20 h22 h23 => (hfin_reg r h6 h20 h22 h23).trans (hs3_reg r h6 h20 h22 h23),
        fun w hout => (hfin_mem w hout).trans (hs3_mem_out w (by omega)), ?_⟩
      rw [show 13 * (rem'' + 1 + 1) = 13 + 13 * (rem'' + 1) by ring,
          execute_compose_pure h13, hrest]
      simp only [pure_bind, Execution.charge]

/-- Upper Canopy commitment + halt (`78..122`, `834176` steps, `834617` cycles, `63` calls). -/
theorem execute_commit_upper (s : MachineState) (fuel : Nat)
    (htw : HasTwiddles (submission.image .commit) s)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 78))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 commitTrapdoorAddr)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 commitRootAddr) :
    let y : Fin 16 → GF256 := fun i => ⟨readDigest s (commitTrapdoorAddr + 32 * (16 + i.val))⟩
    let c0 : Nat → Digest := fun i => if hi : i < 64 then (bfEncode 0 y ⟨i, hi⟩).bits else 0
    ∃ finOf : (Nat → Digest) → MachineState,
      (∀ mt ∈ support (cosetTreeOracle c0 32),
        readDigest (finOf mt) commitRootAddr = mt 1 ∧
        (∀ w : Word, commitTrapdoorAddr ≤ w.toNat → (finOf mt).getMem w = s.getMem w)) ∧
      execute (submission.image .commit) (834176 + fuel) s true =
        (do
          let mt ← cosetTreeOracle c0 32
          pure ⟨.success, finOf mt, 834617, 63⟩) := by
  dsimp only
  set y : Fin 16 → GF256 := fun i => ⟨readDigest s (commitTrapdoorAddr + 32 * (16 + i.val))⟩
  set c0 : Nat → Digest := fun i => if hi : i < 64 then (bfEncode 0 y ⟨i, hi⟩).bits else 0
  have hdb : dataBase (submission.image .commit) = 2 ^ 36 - 480 := dataBase_submission .commit
  -- 1. Caps init (3 steps) + Caps loop (208 steps)
  have hci := execute_linear_block (submission.image .commit) 78 cmCapsInitInstrs s true
    (hasSlice_commitMain 78 _ (by decide) (by decide)) hpc cmCapsInit_lin (fun k hk => by
      have : k < 3 := by simpa [cmCapsInitInstrs] using hk
      interval_cases k <;> rfl)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cmCapsInitInstrs.foldl execInstrBr s := ⟨_, rfl⟩
  rw [← hs1_def] at hci; change execute _ 3 s true = pure ⟨.unfinished, s1, 3, 0⟩ at hci
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 81) := by
    simp only [hs1_def, cmCapsInitInstrs, List.foldl, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    simp only [hs1_def, cmCapsInitInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x20 → r ≠ .x22 → r ≠ .x23 → s1.getReg r = s.getReg r := by
    intro r h20 h22 h23
    simp only [hs1_def, cmCapsInitInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h20, h22, h23, not_false_eq_true]
  rcases execute_commit_caps_loop (fun i => (y i).bits) 16 0 (by omega) rfl s1 hs1_pc
    (by simp [hs1_def, cmCapsInitInstrs, execInstrBr, getReg_setPC', getReg_setReg_eq',
              getReg_setReg_ne', getReg_x0', signExtend12_ofNat_lt])
    (by simp only [hs1_def, cmCapsInitInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
              getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx9,
              signExtend12_ofNat_lt 512 (by omega)]
        rw [← BitVec.ofNat_add])
    (by simp only [hs1_def, cmCapsInitInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
              getReg_x0', signExtend12_ofNat_lt 512 (by omega), BitVec.zero_add]; rfl)
    (fun i hi => by omega)
    (fun i _ hi => by
      rw [readDigest_congr s1 s _ (fun k _ => by simp [MachineState.getMem, hs1_mem]),
          show commitTrapdoorAddr + 512 + 32 * i = commitTrapdoorAddr + 32 * (16 + i) by ring]) with
    ⟨s2, hs2_pc, hs2_y, hs2_reg, hs2_mem, hcaps⟩
  -- 2. JAL x1, bf-encode0 (94 -> 229) + bfEncode0Sub (832694 steps)
  have hf_jb : fetch (submission.image .commit) s2 = some (.base cmJalBfeInstr) :=
    fetch_of_hasSlice (hasSlice_commitMain 94 [cmJalBfeInstr] (by decide) (by decide)) s2 0 (by decide)
      (by simpa [Nat.add_zero] using hs2_pc)
  have hjb := execute_step_base _ s2 true cmJalBfeInstr hf_jb rfl rfl
  obtain ⟨s2j, hs2j_def⟩ : ∃ s2j, s2j = execInstrBr s2 cmJalBfeInstr := ⟨_, rfl⟩
  have hs2j_eq : s2j = (s2.setReg .x1 (BitVec.ofNat 64 (0x1000 + 4 * 95))).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * (142 + 87))) := by
    rw [hs2j_def]; simp only [cmJalBfeInstr, execInstrBr, hs2_pc, pc_add_four, se21_bfe]
    rw [← BitVec.ofNat_add, show 0x1000 + 4 * 94 + 4 * 135 = 0x1000 + 4 * (142 + 87) by omega]
  have hs2j_tw : HasTwiddles (submission.image .commit) s2j := by
    refine ⟨by rw [hs2j_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
                  hs2_reg .x2 (by decide) (by decide) (by decide) (by decide),
                  hs1_reg .x2 (by decide) (by decide) (by decide), htw.1], fun k hk => ?_⟩
    rw [hs2j_eq, getMem_setPC', getMem_setReg', hs2_mem _ (Or.inr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hdb]; omega), hdb]
      unfold scratchY0; omega))]
    simp only [MachineState.getMem, hs1_mem]; exact htw.2 k hk
  rcases execute_bfEncode0Sub (submission.image .commit) 142 95 s2j true commit_hasVcrLibBasic
    (by rw [hdb]; omega) (by rw [hdb]; unfold MEMORY_BYTES; omega)
    (by rw [hdb]; unfold scratchState; omega) hs2j_tw
    (by rw [hs2j_eq, setPC_pc'])
    (by rw [hs2j_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true])
    (by decide)
    (by rw [hs2j_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
            hs2_reg .x3 (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x3 (by decide) (by decide) (by decide), hx3])
    y (fun i hi => by
      rw [readDigest_congr s2j s2 _ (fun k _ => by rw [hs2j_eq, getMem_setPC', getMem_setReg']), hs2_y i hi]) with
    ⟨s3, hs3_post, _, hbfe⟩
  -- 3. Coset prep (95..106: 12 steps) + cosetTreeSub 32 (1242 steps, 1683 cycles, 63 calls)
  have hli14 := execute_li (submission.image .commit) 95 .x14 scratchC0 s3 true (by decide)
    (hasSlice_commitMain 95 _ (by decide) (by decide)) hs3_post.pc_eq
  set s4 := (s3.setReg .x14 (BitVec.ofNat 64 scratchC0)).setPC (BitVec.ofNat 64 (0x1000 + 4 * 100))
  have hli14' : execute _ 5 s3 true = pure ⟨.unfinished, s4, 5, 0⟩ := hli14
  have hli15 := execute_li (submission.image .commit) 100 .x15 scratchMT0 s4 true (by decide)
    (hasSlice_commitMain 100 _ (by decide) (by decide)) (by simp [s4, setPC_pc'])
  set s5 := (s4.setReg .x15 (BitVec.ofNat 64 scratchMT0)).setPC (BitVec.ofNat 64 (0x1000 + 4 * 105))
  have hli15' : execute _ 5 s4 true = pure ⟨.unfinished, s5, 5, 0⟩ := hli15
  have hf_16 : fetch (submission.image .commit) s5 = some (.base cmSet16Instr) :=
    fetch_of_hasSlice (hasSlice_commitMain 105 [cmSet16Instr] (by decide) (by decide)) s5 0 (by decide)
      (by simp [s5, setPC_pc'])
  have h16 := execute_step_base _ s5 true cmSet16Instr hf_16 rfl rfl
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = execInstrBr s5 cmSet16Instr := ⟨_, rfl⟩
  have hs6_eq : s6 = (s5.setReg .x16 (BitVec.ofNat 64 32)).setPC (BitVec.ofNat 64 (0x1000 + 4 * 106)) := by
    rw [hs6_def]; simp only [cmSet16Instr, execInstrBr, getReg_x0', signExtend12_ofNat_lt 32 (by omega),
      BitVec.zero_add, s5, setPC_pc', pc_add_four]; rfl
  have hf_jc : fetch (submission.image .commit) s6 = some (.base cmJalCosetInstr) :=
    fetch_of_hasSlice (hasSlice_commitMain 106 [cmJalCosetInstr] (by decide) (by decide)) s6 0 (by decide)
      (by rw [hs6_eq, setPC_pc'])
  have hjc := execute_step_base _ s6 true cmJalCosetInstr hf_jc rfl rfl
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = execInstrBr s6 cmJalCosetInstr := ⟨_, rfl⟩
  have hs7_eq : s7 = (s6.setReg .x1 (BitVec.ofNat 64 (0x1000 + 4 * 107))).setPC
      (BitVec.ofNat 64 (0x1000 + 4 * (142 + 44))) := by
    rw [hs7_def]; simp only [cmJalCosetInstr, execInstrBr, hs6_eq, setPC_pc', pc_add_four, se21_coset]
    rw [← BitVec.ofNat_add, show 0x1000 + 4 * 106 + 4 * 80 = 0x1000 + 4 * (142 + 44) by omega]
  have hs7_mem_s3 : ∀ w, s7.getMem w = s3.getMem w := by
    intro w; rw [hs7_eq, getMem_setPC', getMem_setReg', hs6_eq, getMem_setPC', getMem_setReg']
    simp [s5, s4, getMem_setPC', getMem_setReg']
  have hcoset := execute_cosetTreeSub (submission.image .commit) 142 scratchC0 scratchMT0 32 107 s7 true
    commit_hasVcrLibBasic (by omega) (by omega)
    (by rw [hs7_eq, setPC_pc'])
    (by rw [hs7_eq]; simp only [getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true])
    (by decide)
    (by rw [hs7_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
            hs6_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide)]
        simp [s5, s4, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne'])
    (by rw [hs7_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
            hs6_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide)]
        simp [s5, getReg_setPC', getReg_setReg_eq'])
    (by rw [hs7_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
            hs6_eq, getReg_setPC', getReg_setReg_eq' _ _ _ (by decide)])
    (by rw [hs7_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
            hs6_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide)]
        simp only [s5, s4, getReg_setPC', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true]
        rw [hs3_post.reg_pres .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs2j_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
            hs2_reg .x21 (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x21 (by decide) (by decide) (by decide), hx21])
    (by unfold scratchC0; omega) (by unfold scratchMT0; omega)
    (by unfold scratchCompress scratchC0; omega)
    (by unfold scratchC0 scratchMT0; omega)
    (by unfold scratchMT0 MEMORY_BYTES; omega)
  rcases hcoset with ⟨s8Of, hs8_post, hs8_ex⟩
  -- Show `cosetTreeOracle (fun i => readDigest s7 (scratchC0 + 32 * i)) 32 = cosetTreeOracle c0 32`
  have hcode_eq : cosetTreeOracle (fun i => readDigest s7 (scratchC0 + 32 * i)) 32 =
      cosetTreeOracle c0 32 := by
    have hleaf_eq : ∀ st cnt h0, st + cnt ≤ 32 →
        cosetLeafOracle (fun i => readDigest s7 (scratchC0 + 32 * i)) 32 st cnt h0 =
        cosetLeafOracle c0 32 st cnt h0 := by
      intro st cnt; induction cnt generalizing st with
      | zero => intro _ _; rfl
      | succ cnt' ihc =>
        intro h0 hbd
        simp only [cosetLeafOracle]
        have hlo : readDigest s7 (scratchC0 + 32 * st) = c0 st := by
          rw [readDigest_congr s7 s3 _ (fun k _ => hs7_mem_s3 _), hs3_post.code_eq st (by omega)]
          simp [c0, show st < 64 by omega]
        have hhi : readDigest s7 (scratchC0 + 32 * (st + 32)) = c0 (st + 32) := by
          rw [readDigest_congr s7 s3 _ (fun k _ => hs7_mem_s3 _), hs3_post.code_eq (st + 32) (by omega)]
          simp [c0, show st + 32 < 64 by omega]
        rw [hlo, hhi]
        exact congrArg (fun k => _ >>= k) (funext fun ans => ihc (st + 1) _ (by omega))
    unfold cosetTreeOracle; rw [hleaf_eq 0 32 (fun _ => 0) (by omega)]
  rw [hcode_eq] at hs8_post hs8_ex
  -- 4. Copy MT_top[1] -> x26 + halt true (107..122: 16 steps)
  let s9Of : (Nat → Digest) → MachineState := fun mt =>
    ((s8Of mt).setReg .x7 (BitVec.ofNat 64 (scratchMT0 + 32))).setPC (BitVec.ofNat 64 (0x1000 + 4 * 112))
  let s10Of : (Nat → Digest) → MachineState := fun mt =>
    copyDigestState (s9Of mt) (scratchMT0 + 32) commitRootAddr 0 0 112
  let finOf : (Nat → Digest) → MachineState := fun mt =>
    cmHaltPrepInstrs.foldl execInstrBr (s10Of mt)
  have htail : ∀ mt ∈ support (cosetTreeOracle c0 32),
      execute (submission.image .commit) (16 + fuel) (s8Of mt) true =
        pure ⟨.success, finOf mt, 16, 0⟩ ∧
      readDigest (finOf mt) commitRootAddr = mt 1 ∧
      (∀ w : Word, commitTrapdoorAddr ≤ w.toNat → (finOf mt).getMem w = s.getMem w) := by
    intro mt hmt
    have hp := hs8_post mt hmt
    have hx26_8 : (s8Of mt).getReg .x26 = BitVec.ofNat 64 commitRootAddr := by
      rw [hp.regs .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide),
          hs7_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
          hs6_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide)]
      simp only [s5, s4, getReg_setPC', getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hs3_post.reg_pres .x26 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs2j_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide),
          hs2_reg .x26 (by decide) (by decide) (by decide) (by decide),
          hs1_reg .x26 (by decide) (by decide) (by decide), hx26]
    have hli7 := execute_li (submission.image .commit) 107 .x7 (scratchMT0 + 32) (s8Of mt) true (by decide)
      (hasSlice_commitMain 107 _ (by decide) (by decide)) hp.pc
    have hli7' : execute _ 5 (s8Of mt) true = pure ⟨.unfinished, s9Of mt, 5, 0⟩ := hli7
    have hcp := execute_copyDigest (submission.image .commit) 112 .x7 .x26 0 0
      (scratchMT0 + 32) commitRootAddr (s9Of mt) true
      (hasSlice_commitMain 112 _ (by decide) (by decide))
      (by simp [s9Of, setPC_pc'])
      (by simp [s9Of, getReg_setPC', getReg_setReg_eq'])
      (by simp [s9Of, getReg_setPC', getReg_setReg_ne', hx26_8])
      (by decide) (by decide) (by omega) (by omega)
      (by unfold scratchMT0; omega) (by unfold commitRootAddr; omega)
      (by omega) (by omega)
      (by unfold scratchMT0 MEMORY_BYTES; omega)
      (by unfold commitRootAddr MEMORY_BYTES; omega)
      (by unfold scratchMT0 commitRootAddr; omega)
    have hcp' : execute _ 8 (s9Of mt) true = pure ⟨.unfinished, s10Of mt, 8, 0⟩ := hcp
    have hhp := execute_linear_block (submission.image .commit) 120 cmHaltPrepInstrs (s10Of mt) true
      (hasSlice_commitMain 120 _ (by decide) (by decide))
      (by simp [s10Of, copyDigestState, setPC_pc']) cmHaltPrep_lin (fun k hk => by
        have : k = 0 ∨ k = 1 := by simp [cmHaltPrepInstrs] at hk; omega
        rcases this with rfl | rfl <;> rfl)
    change execute _ 2 (s10Of mt) true = pure ⟨.unfinished, finOf mt, 2, 0⟩ at hhp
    have hf_halt : fetch (submission.image .commit) (finOf mt) = some (.base .ECALL) :=
      fetch_of_hasSlice (hasSlice_commitMain 122 [.ECALL] (by decide) (by decide)) (finOf mt) 0 (by decide)
        (by simp [finOf, cmHaltPrepInstrs, execInstrBr, setPC_pc', s10Of, copyDigestState, pc_add_four])
    have hhalt : execute (submission.image .commit) (1 + fuel) (finOf mt) true =
        pure ⟨.success, finOf mt, 1, 0⟩ := by
      have hx5_fin : (finOf mt).getReg .x5 = 1#64 := by
        simp [finOf, cmHaltPrepInstrs, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
              getReg_x0', signExtend12_ofNat_lt]
      have hx10_fin : (finOf mt).getReg .x10 = 0#64 := by
        simp [finOf, cmHaltPrepInstrs, execInstrBr, getReg_setPC', getReg_setReg_eq',
              getReg_x0', signExtend12_ofNat_lt]
      rw [show 1 + fuel = fuel + 1 by omega]
      unfold execute
      simp [hf_halt, hx5_fin, hx10_fin]
    have hfin_mem : (finOf mt).mem = (s10Of mt).mem := by
      simp [finOf, cmHaltPrepInstrs, execInstrBr, setPC_mem', setReg_mem']
    refine ⟨?_, ?_, ?_⟩
    · rw [show 16 + fuel = 5 + (8 + (2 + (1 + fuel))) by omega,
          execute_compose_pure hli7', execute_compose_pure hcp', execute_compose_pure hhp, hhalt]
      simp only [pure_bind, Execution.charge]
    · rw [readDigest_congr (finOf mt) (s10Of mt) _ (fun k _ => by simp [MachineState.getMem, hfin_mem])]
      simp only [s10Of, copyDigestState, Nat.add_zero]
      rw [readDigest_congr _ (setDigestWords (s9Of mt) commitRootAddr (readDigest (s9Of mt) (scratchMT0 + 32))) _
            (fun k _ => by simp [getMem_setPC', getMem_setReg']),
          readDigest_setDigestWords_eq _ _ _ (by unfold commitRootAddr; omega),
          readDigest_congr (s9Of mt) (s8Of mt) _ (fun k _ => by simp [s9Of, getMem_setPC', getMem_setReg'])]
      simpa using hp.heapMem 1 (by omega) (by omega)
    · intro w hw
      rw [show (finOf mt).getMem w = (s10Of mt).getMem w by simp [MachineState.getMem, hfin_mem]]
      rw [copyDigestState_getMem_of_outside (s9Of mt) _ _ 0 0 112 w (by unfold commitRootAddr; omega)
            (Or.inr (by unfold commitRootAddr commitTrapdoorAddr at *; omega))]
      simp only [s9Of, getMem_setPC', getMem_setReg']
      rw [hp.mem w
            (fun j hj heq => by
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchCompress; omega)] at this
              unfold scratchCompress commitTrapdoorAddr at *; omega)
            (fun u hu1 hu2 j hj heq => by
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchMT0; omega)] at this
              unfold scratchMT0 commitTrapdoorAddr at *; omega),
          hs7_mem_s3 w,
          hs3_post.mem_pres w (by
            intro hwr
            rcases hwr with ⟨_, h2⟩ | ⟨_, h2⟩ | h2 | h2 | h2
            · unfold scratchC0 commitTrapdoorAddr at *; omega
            · unfold scratchState offTmpA commitTrapdoorAddr at *; omega
            · have := congrArg BitVec.toNat h2
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedRA; omega)] at this
              unfold scratchState offSavedRA commitTrapdoorAddr at *; omega
            · have := congrArg BitVec.toNat h2
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedL; omega)] at this
              unfold scratchState offSavedL commitTrapdoorAddr at *; omega
            · have := congrArg BitVec.toNat h2
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedR; omega)] at this
              unfold scratchState offSavedR commitTrapdoorAddr at *; omega),
          hs2j_eq, getMem_setPC', getMem_setReg',
          hs2_mem w (Or.inr (by unfold scratchY0 commitTrapdoorAddr at *; omega))]
      simp [MachineState.getMem, hs1_mem]
  refine ⟨finOf, fun mt hmt => (htail mt hmt).2, ?_⟩
  have hpre : execute (submission.image .commit) (3 + (208 + (1 + (bfEncode0StepCount + (5 + (5 + (1 + 1))))))) s true =
      pure ⟨.unfinished, s7, 3 + (208 + (1 + (bfEncode0StepCount + (5 + (5 + (1 + 1)))))), 0⟩ := by
    rw [execute_compose_pure hci, execute_compose_pure hcaps, execute_compose_pure hjb, ← hs2j_def]
    simp only [instructionCycles, cmJalBfeInstr]
    rw [execute_compose_pure hbfe, execute_compose_pure hli14', execute_compose_pure hli15',
        execute_compose_pure h16, ← hs6_def]
    simp only [instructionCycles, cmSet16Instr]
    rw [hjc, ← hs7_def]
    simp only [pure_bind, Execution.charge, instructionCycles, cmJalCosetInstr]
  have hmid : execute (submission.image .commit)
      ((3 + (208 + (1 + (bfEncode0StepCount + (5 + (5 + (1 + 1))))))) + cosetTreeStepCount 32) s true =
      (do
        let mt ← cosetTreeOracle c0 32
        pure ⟨.unfinished, s8Of mt,
          (3 + (208 + (1 + (bfEncode0StepCount + (5 + (5 + (1 + 1))))))) + cosetTreeCycleCount 32, 63⟩) := by
    rw [execute_compose_pure hpre, hs8_ex]
    simp only [bind_assoc, pure_bind, Execution.charge, cosetTreeCallCount, Nat.add_zero]
  have hmidu : ∀ r ∈ support (execute (submission.image .commit)
      ((3 + (208 + (1 + (bfEncode0StepCount + (5 + (5 + (1 + 1))))))) + cosetTreeStepCount 32) s true),
      r.exit = .unfinished := by
    rw [hmid]; intro r hr; simp at hr; rcases hr with ⟨_, _, hr⟩; rw [← hr]
  rw [show 834176 + fuel =
        ((3 + (208 + (1 + (bfEncode0StepCount + (5 + (5 + (1 + 1))))))) + cosetTreeStepCount 32) + (16 + fuel) by
        unfold bfEncode0StepCount cosetTreeStepCount; omega,
      execute_compose_bind hmidu, hmid]
  simp only [bind_assoc, pure_bind]
  apply bind_congr_of_forall_mem_support
  intro mt hmt
  rw [(htail mt hmt).1]
  simp only [pure_bind, Execution.charge, Nat.add_zero]
  rw [show 3 + (208 + (1 + (bfEncode0StepCount + (5 + (5 + (1 + 1)))))) + cosetTreeCycleCount 32 + 16 = 834617 by
        unfold bfEncode0StepCount cosetTreeCycleCount COMPRESSION_CYCLES; omega]

/-! ## Section 5: Complete `commit` Execution, Resources, and `CommittedState` -/

/-- Pure `OracleComp World` model of `commit` after the `2^24` salts have been sampled. -/
noncomputable def commitBodyOracle (message : Message) (answer : BitVec (256 * LENGTH)) :
    OracleComp World ((Nat → Digest) × (Nat → Digest) × (Nat → Digest)) := do
  let msgBlocks : Nat → Nat → Digest := fun i b =>
    if hi : i < LENGTH then (message ⟨i, hi⟩).extractLsb' (256 * b) 256 else 0
  let salts : Nat → Digest := fun i => answer.extractLsb' (256 * i) 256
  let leaves ← commitLeavesOracle msgBlocks salts 0 LENGTH (fun _ => 0)
  let heap0 : Nat → Digest := fun u => if LENGTH ≤ u then leaves (u - LENGTH) else 0
  let heap ← commitParentsOracle (LENGTH - 1) (LENGTH - 16) heap0
  let y : Fin 16 → GF256 := fun i => ⟨heap (16 + i.val)⟩
  let c0 : Nat → Digest := fun i => if hi : i < 64 then (bfEncode 0 y ⟨i, hi⟩).bits else 0
  let mt ← cosetTreeOracle c0 32
  pure (leaves, heap, mt)

/-- Cryptographic postcondition satisfied by every honest `commit` final state under `oracle`. -/
def CommittedState (oracle : Oracle) (message : Message) (s : MachineState) : Prop :=
  readDigest s commitRootAddr =
    cosetTreeRoot oracle.compression 0 (by decide)
      (bfEncode 0 (fun i : Fin 16 => ⟨readDigest s (commitTrapdoorAddr + 32 * (16 + i.val))⟩)) ∧
  (∀ p, 16 ≤ p → p < LENGTH →
    readDigest s (commitTrapdoorAddr + 32 * p) =
      combine oracle.compression
        (readDigest s (commitTrapdoorAddr + 32 * (2 * p)))
        (readDigest s (commitTrapdoorAddr + 32 * (2 * p + 1)))) ∧
  (∀ i : Index,
    readDigest s (commitTrapdoorAddr + 32 * (LENGTH + i.val)) =
      leafDigest oracle.compression (readDigest s (commitSaltAddr + 32 * i.val)) (message i))

/-- Initial message block `b < 8` of leaf `i < LENGTH` in `submission.initialState .commit message`. -/
private theorem commit_initial_msgBlock (message : Message) (i : Nat) (hi : i < LENGTH)
    (b : Nat) (hb : b < 8) :
    readDigest (submission.initialState .commit message) (commitMsgAddr + 256 * i + 32 * b) =
      (message ⟨i, hi⟩).extractLsb' (256 * b) 256 := by
  have hL : LENGTH = 2 ^ 24 := rfl
  rw [← readBuffer_32_eq_readDigest _ _ (by unfold commitMsgAddr; omega)]
  have hbytes : ∀ j < 32,
      (submission.initialState .commit message).getByte
        (BitVec.ofNat 64 (commitMsgAddr + 256 * i + 32 * b + j)) =
      (message ⟨i, hi⟩).extractLsb' (8 * (32 * b + j)) 8 := by
    intro j hj
    rw [initial_input_byte submission .commit message _ (by unfold commitMsgAddr; omega)]
    unfold inputByte
    have hmem : commitMsgAddr ≤ commitMsgAddr + 256 * i + 32 * b + j ∧
        commitMsgAddr + 256 * i + 32 * b + j < commitMsgAddr + LENGTH * (LEAF_SIZE / 8) := by
      unfold commitMsgAddr LEAF_SIZE; omega
    have hsub : commitMsgAddr + 256 * i + 32 * b + j - commitMsgAddr = 256 * i + (32 * b + j) := by omega
    have hfind : (submission.inputBuffers .commit message).find?
        (fun buffer => decide (buffer.address ≤ commitMsgAddr + 256 * i + 32 * b + j ∧
          commitMsgAddr + 256 * i + 32 * b + j < buffer.address + buffer.length)) =
        some (messageBuffer commitMsgAddr message) := by
      simp only [Submission.inputBuffers, commit_layout_eq.1, List.find?_cons, messageBuffer,
        decide_eq_true hmem]
    rw [hfind]
    simp only [hsub, messageBuffer, LEAF_SIZE]
    have hdiv : (256 * i + (32 * b + j)) / 256 = i := by omega
    have hmod : (256 * i + (32 * b + j)) % 256 = 32 * b + j := by omega
    simp only [show 2048 / 8 = 256 by decide, hdiv, hmod, hi, ↓reduceDIte]
  simpa [show 8 * (32 * b) = 256 * b by ring] using
    read_serialized_slice (submission.initialState .commit message) (message ⟨i, hi⟩)
      (commitMsgAddr + 256 * i + 32 * b) (32 * b) 32 hbytes

private theorem getMem_eq_of_readBuffer_8 (s1 s2 : MachineState) (addr : Nat)
    (hA : addr % 8 = 0) (_hB : addr + 8 ≤ 2 ^ 64)
    (h : readBuffer s1 addr 8 = readBuffer s2 addr 8) :
    s1.getMem (BitVec.ofNat 64 addr) = s2.getMem (BitVec.ofNat 64 addr) := by
  have h1 := read_digest_word s1 addr 0 hA (by decide)
  have h2 := read_digest_word s2 addr 0 hA (by decide)
  have hs1 := read_buffer_slice s1 addr 32 0 8 (by decide)
  have hs2 := read_buffer_slice s2 addr 32 0 8 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at h1 h2 hs1 hs2
  have eq1 : s1.getMem (BitVec.ofNat 64 addr) = readBuffer s1 addr 8 := h1.symm.trans hs1
  have eq2 : s2.getMem (BitVec.ofNat 64 addr) = readBuffer s2 addr 8 := h2.symm.trans hs2
  rw [eq1, h, eq2]

private theorem readBuffer_mem_congr (s1 s2 : MachineState) (h : s1.mem = s2.mem) (addr len : Nat) :
    readBuffer s1 addr len = readBuffer s2 addr len := by
  simp [readBuffer, MachineState.getByte, MachineState.getMem, h]

private theorem commit_arith_cy1 :
    2 + (17 * (LENGTH - 16) + 834617) = 17 * LENGTH + 834347 := by
  unfold LENGTH LOG_LENGTH; omega

private theorem commit_arith_ca1 :
    0 + (LENGTH - 16 + 63) = LENGTH + 47 := by
  unfold LENGTH LOG_LENGTH; omega

private theorem commit_arith_st (fuel : Nat) :
    169 * LENGTH + 834018 + fuel = 159 * LENGTH + (2 + (10 * (LENGTH - 16) + (834176 + fuel))) := by
  unfold LENGTH LOG_LENGTH; omega

private theorem commit_arith_cy2 :
    215 * LENGTH + (17 * LENGTH + 834347) = 232 * LENGTH + 834347 := by
  unfold LENGTH LOG_LENGTH; omega

private theorem commit_arith_ca2 :
    8 * LENGTH + (LENGTH + 47) = 9 * LENGTH + 47 := by
  unfold LENGTH LOG_LENGTH; omega

private theorem commit_init_regs (message : Message) :
    (submission.initialState .commit message).getReg .x2 = BitVec.ofNat 64 (dataBase (submission.image .commit)) ∧
    (submission.initialState .commit message).getReg .x10 = BitVec.ofNat 64 commitMsgAddr ∧
    (submission.initialState .commit message).getReg .x11 = BitVec.ofNat 64 commitRootAddr ∧
    (submission.initialState .commit message).getReg .x12 = BitVec.ofNat 64 commitTrapdoorAddr := by
  unfold Submission.initialState
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [MachineState.getReg, MachineState.setReg, beq_iff_eq, reduceCtorEq, ↓reduceIte]
  · simp only [MachineState.getReg, MachineState.setReg, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    exact congrArg (BitVec.ofNat 64) commit_layout_eq.1
  · simp only [MachineState.getReg, MachineState.setReg, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    exact congrArg (BitVec.ofNat 64) commit_layout_eq.2.1
  · simp only [MachineState.getReg, MachineState.setReg, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    exact congrArg (BitVec.ofNat 64) commit_layout_eq.2.2.1

private theorem commit_salt_addr_bv :
    BitVec.ofNat 64 commitTrapdoorAddr + BitVec.ofNat 64 (64 * LENGTH) = BitVec.ofNat 64 commitSaltAddr := by
  decide

private theorem commit_leaf_addr_bv :
    BitVec.ofNat 64 commitTrapdoorAddr + BitVec.ofNat 64 (32 * LENGTH) = BitVec.ofNat 64 commitLeafAddr := by
  decide

private theorem commitSetupState_regs (init : MachineState) :
    (commitSetupState init).getReg .x2 = init.getReg .x2 ∧
    (commitSetupState init).getReg .x3 = BitVec.ofNat 64 scratchState ∧
    (commitSetupState init).getReg .x8 = init.getReg .x10 ∧
    (commitSetupState init).getReg .x9 = init.getReg .x12 ∧
    (commitSetupState init).getReg .x18 = init.getReg .x12 + BitVec.ofNat 64 (64 * LENGTH) ∧
    (commitSetupState init).getReg .x19 = BitVec.ofNat 64 LENGTH ∧
    (commitSetupState init).getReg .x23 = init.getReg .x12 + BitVec.ofNat 64 (32 * LENGTH) ∧
    (commitSetupState init).getReg .x26 = init.getReg .x11 ∧
    (commitSetupState init).mem = init.mem :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem writeBits_salt_twiddle (s0 : MachineState) (answer : BitVec (256 * LENGTH))
    (k : Nat) (hk : k < 60) :
    (writeBits s0 (BitVec.ofNat 64 commitSaltAddr) answer).getMem
      (BitVec.ofNat 64 (dataBase (submission.image .commit) + 8 * k)) =
    s0.getMem (BitVec.ofNat 64 (dataBase (submission.image .commit) + 8 * k)) := by
  have hL : LENGTH = 2 ^ 24 := rfl
  have hdb : dataBase (submission.image .commit) = 2 ^ 36 - 480 := dataBase_submission .commit
  have hrb := write_bits_read_outside s0 answer
    commitSaltAddr (dataBase (submission.image .commit) + 8 * k) 8
    (by unfold commitSaltAddr; omega) (by rw [hdb]; omega)
    (Or.inr (by rw [hdb]; unfold commitSaltAddr; omega))
  exact getMem_eq_of_readBuffer_8 _ s0 _ (by rw [hdb]; omega) (by rw [hdb]; omega) hrb

private theorem writeBits_salt_msg (s0 : MachineState) (answer : BitVec (256 * LENGTH))
    (i b : Nat) (hi : i < LENGTH) (hb : b < 8) :
    readDigest (writeBits s0 (BitVec.ofNat 64 commitSaltAddr) answer) (commitMsgAddr + 256 * i + 32 * b) =
      readDigest s0 (commitMsgAddr + 256 * i + 32 * b) := by
  have hL : LENGTH = 2 ^ 24 := rfl
  rw [← readBuffer_32_eq_readDigest _ _ (by unfold commitMsgAddr; omega),
      write_bits_read_outside s0 answer commitSaltAddr (commitMsgAddr + 256 * i + 32 * b) 32
        (by unfold commitSaltAddr; omega) (by unfold commitMsgAddr; omega)
        (Or.inl (by unfold commitMsgAddr commitSaltAddr; omega)),
      readBuffer_32_eq_readDigest _ _ (by unfold commitMsgAddr; omega)]

private theorem writeBits_salt_digest (s0 : MachineState) (answer : BitVec (256 * LENGTH))
    (i : Nat) (hi : i < LENGTH) :
    readDigest (writeBits s0 (BitVec.ofNat 64 commitSaltAddr) answer) (commitSaltAddr + 32 * i) =
      answer.extractLsb' (256 * i) 256 := by
  have hL : LENGTH = 2 ^ 24 := rfl
  rw [← readBuffer_32_eq_readDigest _ _ (by unfold commitSaltAddr; omega),
      write_bits_digest s0 commitSaltAddr (32 * i) answer (by omega) (by omega),
      show 8 * (32 * i) = 256 * i by ring]

/-- After the `RANDOM` syscall, `commitReadyState` holds the exact sampled salts and original message. -/
private theorem commitReadyState_props (message : Message) (answer : BitVec (256 * LENGTH)) :
    (commitReadyState message answer).pc = BitVec.ofNat 64 (0x1000 + 4 * 45) ∧
    (commitReadyState message answer).getReg .x3 = BitVec.ofNat 64 scratchState ∧
    (commitReadyState message answer).getReg .x8 = BitVec.ofNat 64 commitMsgAddr ∧
    (commitReadyState message answer).getReg .x9 = BitVec.ofNat 64 commitTrapdoorAddr ∧
    (commitReadyState message answer).getReg .x18 = BitVec.ofNat 64 commitSaltAddr ∧
    (commitReadyState message answer).getReg .x19 = BitVec.ofNat 64 LENGTH ∧
    (commitReadyState message answer).getReg .x20 = 0#64 ∧
    (commitReadyState message answer).getReg .x21 = BitVec.ofNat 64 scratchCompress ∧
    (commitReadyState message answer).getReg .x23 = BitVec.ofNat 64 commitLeafAddr ∧
    (commitReadyState message answer).getReg .x26 = BitVec.ofNat 64 commitRootAddr ∧
    HasTwiddles (submission.image .commit) (commitReadyState message answer) ∧
    (∀ i (hi : i < LENGTH), ∀ b < 8,
      readDigest (commitReadyState message answer) (commitMsgAddr + 256 * i + 32 * b) =
        (message ⟨i, hi⟩).extractLsb' (256 * b) 256) ∧
    (∀ i < LENGTH,
      readDigest (commitReadyState message answer) (commitSaltAddr + 32 * i) =
        answer.extractLsb' (256 * i) 256) := by
  obtain ⟨init, hinit_def⟩ : ∃ s, s = submission.initialState .commit message := ⟨_, rfl⟩
  obtain ⟨setup, hsetup_def⟩ : ∃ s, s = commitSetupState init := ⟨_, rfl⟩
  obtain ⟨sw, hsw_def⟩ : ∃ s, s = writeBits setup (BitVec.ofNat 64 commitSaltAddr) answer := ⟨_, rfl⟩
  have hinit_regs : init.getReg .x2 = BitVec.ofNat 64 (dataBase (submission.image .commit)) ∧
      init.getReg .x10 = BitVec.ofNat 64 commitMsgAddr ∧
      init.getReg .x11 = BitVec.ofNat 64 commitRootAddr ∧
      init.getReg .x12 = BitVec.ofNat 64 commitTrapdoorAddr := by
    rw [hinit_def]; exact commit_init_regs message
  have hsr := commitSetupState_regs init
  have hready_eq : commitReadyState message answer =
      ((sw.setReg .x21 (BitVec.ofNat 64 scratchCompress)).setReg .x20 0#64).setPC
        (BitVec.ofNat 64 (0x1000 + 4 * 45)) := by
    rw [hsw_def, hsetup_def, hinit_def]; rfl
  have hwb_reg : ∀ r : Reg, sw.getReg r = setup.getReg r := by
    intro r; rw [hsw_def]; exact writeBits_register _ _ _ r
  have htw0 : HasTwiddles (submission.image .commit) init := by
    rw [hinit_def]; exact hasTwiddles_initialState .commit message trivial
  have hready_reg : ∀ r : Reg, r ≠ .x20 → r ≠ .x21 →
      (commitReadyState message answer).getReg r = setup.getReg r := by
    intro r h20 h21
    rw [hready_eq, getReg_setPC', getReg_setReg_ne' _ _ h20, getReg_setReg_ne' _ _ h21, hwb_reg]
  have hsetup_mem : setup.mem = init.mem := by rw [hsetup_def]; exact hsr.2.2.2.2.2.2.2.2
  refine ⟨by rw [hready_eq, setPC_pc'], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hready_reg .x3 (by decide) (by decide), hsetup_def, hsr.2.1]
  · rw [hready_reg .x8 (by decide) (by decide), hsetup_def, hsr.2.2.1, hinit_regs.2.1]
  · rw [hready_reg .x9 (by decide) (by decide), hsetup_def, hsr.2.2.2.1, hinit_regs.2.2.2]
  · rw [hready_reg .x18 (by decide) (by decide), hsetup_def, hsr.2.2.2.2.1, hinit_regs.2.2.2, commit_salt_addr_bv]
  · rw [hready_reg .x19 (by decide) (by decide), hsetup_def, hsr.2.2.2.2.2.1]
  · rw [hready_eq, getReg_setPC', getReg_setReg_eq' _ _ _ (by decide)]
  · rw [hready_eq, getReg_setPC', getReg_setReg_ne' _ _ (by decide), getReg_setReg_eq' _ _ _ (by decide)]
  · rw [hready_reg .x23 (by decide) (by decide), hsetup_def, hsr.2.2.2.2.2.2.1, hinit_regs.2.2.2, commit_leaf_addr_bv]
  · rw [hready_reg .x26 (by decide) (by decide), hsetup_def, hsr.2.2.2.2.2.2.2.1, hinit_regs.2.2.1]
  · refine ⟨by rw [hready_reg .x2 (by decide) (by decide), hsetup_def, hsr.1, hinit_regs.1], fun k hk => ?_⟩
    rw [hready_eq, getMem_setPC', getMem_setReg', getMem_setReg', hsw_def,
        writeBits_salt_twiddle setup answer k hk]
    rw [show setup.getMem (BitVec.ofNat 64 (dataBase (submission.image .commit) + 8 * k)) =
          init.getMem (BitVec.ofNat 64 (dataBase (submission.image .commit) + 8 * k)) by
        simp only [MachineState.getMem, hsetup_mem]]
    exact htw0.2 k hk
  · intro i hi b hb
    rw [hready_eq, readDigest_congr _ sw _ (fun k _ => by rw [getMem_setPC', getMem_setReg', getMem_setReg']),
        hsw_def, writeBits_salt_msg setup answer i b hi hb,
        readDigest_congr setup init _ (fun k _ => by simp only [MachineState.getMem, hsetup_mem]),
        hinit_def]
    exact commit_initial_msgBlock message i hi b hb
  · intro i hi
    rw [hready_eq, readDigest_congr _ sw _ (fun k _ => by rw [getMem_setPC', getMem_setReg', getMem_setReg']),
        hsw_def]
    exact writeBits_salt_digest setup answer i hi

private theorem execute_commit_after_random_gen (message : Message) (answer : BitVec (256 * LENGTH))
    (fuel : Nat) (s0 : MachineState)
    (hpc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 45))
    (hx3 : s0.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx8 : s0.getReg .x8 = BitVec.ofNat 64 commitMsgAddr)
    (hx9 : s0.getReg .x9 = BitVec.ofNat 64 commitTrapdoorAddr)
    (hx18 : s0.getReg .x18 = BitVec.ofNat 64 commitSaltAddr)
    (hx19 : s0.getReg .x19 = BitVec.ofNat 64 LENGTH)
    (hx20 : s0.getReg .x20 = 0#64)
    (hx21 : s0.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx23 : s0.getReg .x23 = BitVec.ofNat 64 commitLeafAddr)
    (hx26 : s0.getReg .x26 = BitVec.ofNat 64 commitRootAddr)
    (htw : HasTwiddles (submission.image .commit) s0)
    (hmsg : ∀ i (hi : i < LENGTH), ∀ b < 8,
      readDigest s0 (commitMsgAddr + 256 * i + 32 * b) = (message ⟨i, hi⟩).extractLsb' (256 * b) 256)
    (hsalt : ∀ i < LENGTH,
      readDigest s0 (commitSaltAddr + 32 * i) = answer.extractLsb' (256 * i) 256) :
    ∃ finOf : ((Nat → Digest) × (Nat → Digest) × (Nat → Digest)) → MachineState,
      (∀ res ∈ support (commitBodyOracle message answer),
        readDigest (finOf res) commitRootAddr = res.2.2 1 ∧
        (∀ u, 16 ≤ u → u < 2 * LENGTH → readDigest (finOf res) (commitTrapdoorAddr + 32 * u) = res.2.1 u) ∧
        (∀ i < LENGTH, readDigest (finOf res) (commitSaltAddr + 32 * i) = answer.extractLsb' (256 * i) 256)) ∧
      execute (submission.image .commit) (169 * LENGTH + 834018 + fuel) s0 true =
        (do
          let res ← commitBodyOracle message answer
          pure ⟨.success, finOf res, 232 * LENGTH + 834347, 9 * LENGTH + 47⟩) := by
  have hL : LENGTH = 2 ^ 24 := rfl
  have hdb : dataBase (submission.image .commit) = 2 ^ 36 - 480 := dataBase_submission .commit
  let msgBlocks : Nat → Nat → Digest := fun i b =>
    if hi : i < LENGTH then (message ⟨i, hi⟩).extractLsb' (256 * b) 256 else 0
  let salts : Nat → Digest := fun i => answer.extractLsb' (256 * i) 256
  -- 1. Leaves (159 * LENGTH steps, 215 * LENGTH cycles, 8 * LENGTH calls)
  rcases execute_commit_leaves msgBlocks salts LENGTH 0 (by omega) (Nat.zero_add _)
    s0 (fun _ => 0) hpc (by simpa using hx8) (by simpa using hx18) hx19 hx20 hx21
    (by simpa using hx23)
    (fun i _ hi b hb => by simp only [msgBlocks, hi, ↓reduceDIte]; exact hmsg i hi b hb)
    (fun i _ hi => hsalt i hi)
    (fun i hi => by omega) with ⟨s1Of, hs1_post, hs1_ex⟩
  -- 2. For each `leaves` in support: parInit (2) + parents (10*(LENGTH-16)) + upper (834176 + fuel)
  have hrest : ∀ leaves ∈ support (commitLeavesOracle msgBlocks salts 0 LENGTH (fun _ => 0)),
      let heap0 : Nat → Digest := fun u => if LENGTH ≤ u then leaves (u - LENGTH) else 0
      ∃ finOfL : ((Nat → Digest) × (Nat → Digest)) → MachineState,
        (∀ heap ∈ support (commitParentsOracle (LENGTH - 1) (LENGTH - 16) heap0),
          let y : Fin 16 → GF256 := fun i => ⟨heap (16 + i.val)⟩
          let c0 : Nat → Digest := fun i => if hi : i < 64 then (bfEncode 0 y ⟨i, hi⟩).bits else 0
          ∀ mt ∈ support (cosetTreeOracle c0 32),
            readDigest (finOfL (heap, mt)) commitRootAddr = mt 1 ∧
            (∀ u, 16 ≤ u → u < 2 * LENGTH → readDigest (finOfL (heap, mt)) (commitTrapdoorAddr + 32 * u) = heap u) ∧
            (∀ i < LENGTH, readDigest (finOfL (heap, mt)) (commitSaltAddr + 32 * i) = answer.extractLsb' (256 * i) 256)) ∧
        execute (submission.image .commit) (2 + (10 * (LENGTH - 16) + (834176 + fuel))) (s1Of leaves) true =
          (do
            let heap ← commitParentsOracle (LENGTH - 1) (LENGTH - 16) heap0
            let y : Fin 16 → GF256 := fun i => ⟨heap (16 + i.val)⟩
            let c0 : Nat → Digest := fun i => if hi : i < 64 then (bfEncode 0 y ⟨i, hi⟩).bits else 0
            let mt ← cosetTreeOracle c0 32
            pure ⟨.success, finOfL (heap, mt), 17 * LENGTH + 834347, LENGTH + 47⟩) := by
    intro leaves hleaves
    dsimp only
    have hp1 := hs1_post leaves hleaves
    have hpi := execute_linear_block (submission.image .commit) 66 cmParInitInstrs (s1Of leaves) true
      (hasSlice_commitMain 66 _ (by decide) (by decide)) hp1.1 cmParInit_lin (fun k hk => by
        have : k = 0 ∨ k = 1 := by simp [cmParInitInstrs] at hk; omega
        rcases this with rfl | rfl <;> rfl)
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cmParInitInstrs.foldl execInstrBr (s1Of leaves) := ⟨_, rfl⟩
    rw [← hs2_def] at hpi; change execute _ 2 (s1Of leaves) true = pure ⟨.unfinished, s2, 2, 0⟩ at hpi
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 68) := by
      simp only [hs2_def, cmParInitInstrs, List.foldl, execInstrBr, setPC_pc', hp1.1, pc_add_four]
    have hs2_mem : s2.mem = (s1Of leaves).mem := by
      simp only [hs2_def, cmParInitInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
    have hs2_reg : ∀ r : Reg, r ≠ .x19 → r ≠ .x20 → s2.getReg r = (s1Of leaves).getReg r := by
      intro r h19 h20
      simp only [hs2_def, cmParInitInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h19, h20, not_false_eq_true]
    have hs2_x19 : s2.getReg .x19 = BitVec.ofNat 64 15 := by
      simp only [hs2_def, cmParInitInstrs, List.foldl, execInstrBr, getReg_setPC',
        getReg_x0', signExtend12_ofNat_lt 15 (by omega), getReg_setReg_eq', BitVec.zero_add]; rfl
    have hs2_x20 : s2.getReg .x20 = BitVec.ofNat 64 (LENGTH - 1) := by
      have hx19_s1 : (s1Of leaves).getReg .x19 = BitVec.ofNat 64 LENGTH := by
        rw [hp1.2.2.1 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx19]
      simp only [hs2_def, cmParInitInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hx19_s1, se12_neg1]
      rw [← sub_eq_add_neg, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
          bv_ofNat_sub LENGTH 1 (by omega) (by omega)]
    have hs2_x9 : s2.getReg .x9 = BitVec.ofNat 64 commitTrapdoorAddr := by
      rw [hs2_reg .x9 (by decide) (by decide),
          hp1.2.2.1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx9]
    let heap0 : Nat → Digest := fun u => if LENGTH ≤ u then leaves (u - LENGTH) else 0
    rcases execute_commit_parents (LENGTH - 16) (LENGTH - 1) (by omega) (by omega) (by omega)
      s2 heap0 hs2_pc hs2_x9 hs2_x19 hs2_x20
      (fun u hu1 hu2 => by
        have hge : LENGTH ≤ u := by omega
        simp only [heap0, hge, ↓reduceIte]
        rw [readDigest_congr s2 (s1Of leaves) _ (fun k _ => by simp [MachineState.getMem, hs2_mem]),
            show commitTrapdoorAddr + 32 * u = commitLeafAddr + 32 * (u - LENGTH) by
              have := commit_layout_eq.2.2.2.1; omega]
        exact hp1.2.1 (u - LENGTH) (by omega)) with ⟨s3Of, hs3_post, hs3_ex⟩
    have hup : ∀ heap ∈ support (commitParentsOracle (LENGTH - 1) (LENGTH - 16) heap0),
        let y : Fin 16 → GF256 := fun i => ⟨heap (16 + i.val)⟩
        let c0 : Nat → Digest := fun i => if hi : i < 64 then (bfEncode 0 y ⟨i, hi⟩).bits else 0
        ∃ endOf : (Nat → Digest) → MachineState,
          (∀ mt ∈ support (cosetTreeOracle c0 32),
            readDigest (endOf mt) commitRootAddr = mt 1 ∧
            (∀ u, 16 ≤ u → u < 2 * LENGTH → readDigest (endOf mt) (commitTrapdoorAddr + 32 * u) = heap u) ∧
            (∀ i < LENGTH, readDigest (endOf mt) (commitSaltAddr + 32 * i) = answer.extractLsb' (256 * i) 256)) ∧
          execute (submission.image .commit) (834176 + fuel) (s3Of heap) true =
            (do let mt ← cosetTreeOracle c0 32; pure ⟨.success, endOf mt, 834617, 63⟩) := by
      intro heap hheap; dsimp only
      have hp3 := hs3_post heap hheap
      have hs3_reg_s0 : ∀ r : Reg, r = .x2 ∨ r = .x3 ∨ r = .x9 ∨ r = .x21 ∨ r = .x26 →
          (s3Of heap).getReg r = s0.getReg r := by
        intro r hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;>
          rw [hp3.2.2.1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs2_reg _ (by decide) (by decide),
              hp1.2.2.1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hs3_tw : HasTwiddles (submission.image .commit) (s3Of heap) := by
        refine ⟨by rw [hs3_reg_s0 .x2 (Or.inl rfl), htw.1], fun k hk => ?_⟩
        let w := BitVec.ofNat 64 (dataBase (submission.image .commit) + 8 * k)
        have hwa_toNat : w.toNat = dataBase (submission.image .commit) + 8 * k := by
          dsimp [w]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hdb]; omega)]
        rw [hp3.2.2.2 w (Or.inr (by rw [hwa_toNat, hdb]; unfold commitTrapdoorAddr; omega)),
            show s2.getMem w = (s1Of leaves).getMem w by simp [MachineState.getMem, hs2_mem],
            hp1.2.2.2 w
              (Or.inr (by rw [hwa_toNat, hdb]; unfold scratchCompress; omega))
              (Or.inr (by rw [hwa_toNat, hdb]; unfold commitLeafAddr; omega))]
        exact htw.2 k hk
      rcases execute_commit_upper (s3Of heap) fuel hs3_tw hp3.1
        (by rw [hs3_reg_s0 .x3 (Or.inr (Or.inl rfl)), hx3])
        (by rw [hs3_reg_s0 .x9 (Or.inr (Or.inr (Or.inl rfl))), hx9])
        (by rw [hs3_reg_s0 .x21 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hx21])
        (by rw [hs3_reg_s0 .x26 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hx26]) with
        ⟨endOf, hend, hex⟩
      have hy_eq : (fun i : Fin 16 => (⟨readDigest (s3Of heap) (commitTrapdoorAddr + 32 * (16 + i.val))⟩ : GF256)) =
          (fun i : Fin 16 => (⟨heap (16 + i.val)⟩ : GF256)) := by
        funext i; exact congrArg GF256.mk (hp3.2.1 (16 + i.val) (by omega) (by omega))
      rw [hy_eq] at hend hex
      refine ⟨endOf, fun mt hmt => ?_, hex⟩
      have he := hend mt hmt
      refine ⟨he.1, fun u hu1 hu2 => ?_, fun i hi => ?_⟩
      · rw [readDigest_congr (endOf mt) (s3Of heap) _ (fun k hk => he.2 _ (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitTrapdoorAddr; omega)]
              omega))]
        exact hp3.2.1 u hu1 hu2
      · rw [readDigest_congr (endOf mt) (s3Of heap) _ (fun k hk => he.2 _ (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitSaltAddr; omega)]
              unfold commitSaltAddr commitTrapdoorAddr; omega)),
            readDigest_congr (s3Of heap) s2 _ (fun k hk => hp3.2.2.2 _ (Or.inr (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitSaltAddr; omega)]
              unfold commitSaltAddr commitTrapdoorAddr; omega))),
            readDigest_congr s2 (s1Of leaves) _ (fun k _ => by simp [MachineState.getMem, hs2_mem]),
            readDigest_congr (s1Of leaves) s0 _ (fun k hk => hp1.2.2.2 _
              (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitSaltAddr; omega)]
                          unfold commitSaltAddr scratchCompress; omega))
              (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold commitSaltAddr; omega)]
                          unfold commitSaltAddr commitLeafAddr; omega)))]
        exact hsalt i hi
    classical
    let finOfL : ((Nat → Digest) × (Nat → Digest)) → MachineState := fun p =>
      if hh : p.1 ∈ support (commitParentsOracle (LENGTH - 1) (LENGTH - 16) heap0) then
        (hup p.1 hh).choose p.2
      else s0
    refine ⟨finOfL, ?_, ?_⟩
    · intro heap hh mt hmt
      have hspec := (hup heap hh).choose_spec.1 mt hmt
      dsimp only [finOfL]
      rw [dif_pos hh]
      exact hspec
    · have hs3_unf : ∀ r ∈ support (execute (submission.image .commit) (10 * (LENGTH - 16)) s2 true),
          r.exit = .unfinished := by
        intro r hr; rw [hs3_ex] at hr
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, rfl⟩; rfl
      rw [execute_compose_pure hpi, execute_compose_bind hs3_unf, hs3_ex]
      simp only [bind_assoc, pure_bind]
      apply bind_congr_of_forall_mem_support
      intro heap hh
      rw [(hup heap hh).choose_spec.2]
      simp only [bind_assoc, pure_bind, Execution.charge]
      apply bind_congr_of_forall_mem_support
      intro mt _
      dsimp only [finOfL]
      rw [dif_pos hh, commit_arith_cy1, commit_arith_ca1]
  classical
  let finOf : ((Nat → Digest) × (Nat → Digest) × (Nat → Digest)) → MachineState := fun p =>
    if hl : p.1 ∈ support (commitLeavesOracle msgBlocks salts 0 LENGTH (fun _ => 0)) then
      (hrest p.1 hl).choose (p.2.1, p.2.2)
    else s0
  refine ⟨finOf, ?_, ?_⟩
  · intro res hres
    simp only [commitBodyOracle, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨leaves, hleaves, heap, hheap, mt, hmt, hEq⟩
    subst hEq
    have hspec := (hrest leaves hleaves).choose_spec.1 heap hheap mt hmt
    dsimp only [finOf]
    rw [dif_pos hleaves]
    exact hspec
  · have hs1_unf : ∀ r ∈ support (execute (submission.image .commit) (159 * LENGTH) s0 true),
        r.exit = .unfinished := by
      intro r hr; rw [hs1_ex] at hr
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨_, _, rfl⟩; rfl
    rw [commit_arith_st fuel, execute_compose_bind hs1_unf, hs1_ex]
    simp only [commitBodyOracle, bind_assoc, pure_bind]
    apply bind_congr_of_forall_mem_support
    intro leaves hl
    rw [(hrest leaves hl).choose_spec.2]
    simp only [bind_assoc, pure_bind, Execution.charge]
    apply bind_congr_of_forall_mem_support
    intro heap _
    apply bind_congr_of_forall_mem_support
    intro mt _
    dsimp only [finOf]
    rw [dif_pos hl, commit_arith_cy2, commit_arith_ca2]

/-- Complete execution of `commit` after the `RANDOM` syscall (`169 * LENGTH + 834018 + fuel` steps). -/
theorem execute_commit_after_random (message : Message) (answer : BitVec (256 * LENGTH)) (fuel : Nat) :
    ∃ finOf : ((Nat → Digest) × (Nat → Digest) × (Nat → Digest)) → MachineState,
      (∀ res ∈ support (commitBodyOracle message answer),
        readDigest (finOf res) commitRootAddr = res.2.2 1 ∧
        (∀ u, 16 ≤ u → u < 2 * LENGTH → readDigest (finOf res) (commitTrapdoorAddr + 32 * u) = res.2.1 u) ∧
        (∀ i < LENGTH, readDigest (finOf res) (commitSaltAddr + 32 * i) = answer.extractLsb' (256 * i) 256)) ∧
      execute (submission.image .commit) (169 * LENGTH + 834018 + fuel)
        (commitReadyState message answer) true =
        (do
          let res ← commitBodyOracle message answer
          pure ⟨.success, finOf res, 232 * LENGTH + 834347, 9 * LENGTH + 47⟩) := by
  have hp := commitReadyState_props message answer
  exact execute_commit_after_random_gen message answer fuel (commitReadyState message answer)
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2

private theorem submission_run_commit_eq (s : Submission) (message : Message) :
    s.run .commit message =
      execute (s.image .commit) (s.steps .commit) (s.initialState .commit message) true := rfl

/-- Full end-to-end execution refinement of `submission.run .commit message`. -/
theorem commit_execution (message : Message) :
    ∃ finOf : BitVec (256 * LENGTH) → ((Nat → Digest) × (Nat → Digest) × (Nat → Digest)) → MachineState,
      (∀ answer, ∀ res ∈ support (commitBodyOracle message answer),
        readDigest (finOf answer res) commitRootAddr = res.2.2 1 ∧
        (∀ u, 16 ≤ u → u < 2 * LENGTH → readDigest (finOf answer res) (commitTrapdoorAddr + 32 * u) = res.2.1 u) ∧
        (∀ i < LENGTH, readDigest (finOf answer res) (commitSaltAddr + 32 * i) = answer.extractLsb' (256 * i) 256)) ∧
      submission.run .commit message =
        (do
          let answer ← liftM ($ᵗ BitVec (256 * LENGTH) : ProbComp (BitVec (256 * LENGTH)))
          let res ← commitBodyOracle message answer
          pure ⟨.success, finOf answer res, commitTotalCycles, commitTotalCalls⟩) := by
  have hsteps : submission.steps .commit = 45 + (169 * LENGTH + 834018 + (343 * LENGTH + 1263089)) := by
    show 512 * LENGTH + 2097152 = _
    unfold LENGTH; omega
  have hper : ∀ answer : BitVec (256 * LENGTH),
      ∃ f : ((Nat → Digest) × (Nat → Digest) × (Nat → Digest)) → MachineState,
        (∀ res ∈ support (commitBodyOracle message answer),
          readDigest (f res) commitRootAddr = res.2.2 1 ∧
          (∀ u, 16 ≤ u → u < 2 * LENGTH → readDigest (f res) (commitTrapdoorAddr + 32 * u) = res.2.1 u) ∧
          (∀ i < LENGTH, readDigest (f res) (commitSaltAddr + 32 * i) = answer.extractLsb' (256 * i) 256)) ∧
        execute (submission.image .commit) (169 * LENGTH + 834018 + (343 * LENGTH + 1263089))
          (commitReadyState message answer) true =
          (do let res ← commitBodyOracle message answer
              pure ⟨.success, f res, 232 * LENGTH + 834347, 9 * LENGTH + 47⟩) :=
    fun answer => execute_commit_after_random message answer (343 * LENGTH + 1263089)
  classical
  refine ⟨fun answer => (hper answer).choose, fun answer => (hper answer).choose_spec.1, ?_⟩
  rw [submission_run_commit_eq submission message, hsteps, execute_commit_prefix]
  apply congrArg (fun k => liftM ($ᵗ BitVec (256 * LENGTH)) >>= k)
  funext answer
  rw [(hper answer).choose_spec.2]
  simp only [bind_assoc, pure_bind, Execution.charge]
  apply bind_congr_of_forall_mem_support
  intro res _
  rw [show 45 + 4 * LENGTH + (232 * LENGTH + 834347) = commitTotalCycles by unfold commitTotalCycles LENGTH LOG_LENGTH; omega,
      show 0 + (9 * LENGTH + 47) = commitTotalCalls by unfold commitTotalCalls LENGTH LOG_LENGTH; omega]

/-- Every execution in the support of `submission.run .commit message` succeeds with exact cycles and calls. -/
theorem commit_input_resources (message : Message) (result : Execution)
    (reached : result ∈ support (submission.run .commit message)) :
    result.exit = .success ∧ result.cycles = commitTotalCycles ∧ result.oracleCalls = commitTotalCalls := by
  rcases commit_execution message with ⟨finOf, _, hex⟩
  rw [hex] at reached
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  rcases reached with ⟨_, _, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

/-! ## Section 6: Deterministic Evaluation Under a Fixed Compression Oracle (`CommittedState`) -/

private theorem simulateQ_world_compress_bind (oracle : Oracle) {α : Type}
    (x : BitVec COMPRESSION_INPUT_LENGTH) (k : Digest → OracleComp World α) :
    simulateQ oracle.world ((World.query (.inr (.inl x)) : OracleComp World Digest) >>= k) =
      simulateQ oracle.world (k (oracle.compression x)) :=
  (simulateQ_bind oracle.world (World.query (.inr (.inl x))) k).trans <| by
    have hq : simulateQ oracle.world (World.query (.inr (.inl x))) =
        (pure (oracle.compression x) : ProbComp (World.Range (.inr (.inl x)))) := by
      rw [simulateQ_spec_query]; rfl
    rw [hq]; exact pure_bind _ _

private theorem leafOracle_simulate (oracle : Oracle) (m : Nat) (acc : Digest) (blocks : Nat → Digest) (st : Nat) :
    simulateQ oracle.world (leafOracle m acc blocks st) =
      pure ((List.range m).foldl (fun a k => combine oracle.compression a (blocks (st + k))) acc) := by
  induction m generalizing acc st with
  | zero => simp [leafOracle]
  | succ m' ih =>
    rw [leafOracle]
    refine (simulateQ_world_compress_bind oracle (blocks st ++ acc) _).trans ?_
    refine (ih (combine oracle.compression acc (blocks st)) (st + 1)).trans ?_
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    apply congrArg pure
    have hfn : (fun a k => combine oracle.compression a (blocks (st + 1 + k))) =
        (fun a k => combine oracle.compression a (blocks (st + (k + 1)))) := by
      funext a k; congr 2; omega
    simp only [Nat.add_zero, hfn]

private theorem commitLeavesOracle_simulate (oracle : Oracle) (msgBlocks : Nat → Nat → Digest)
    (salts : Nat → Digest) (count start : Nat) (leaves : Nat → Digest) :
    simulateQ oracle.world (commitLeavesOracle msgBlocks salts start count leaves) =
      pure (fun u =>
        if start ≤ u ∧ u < start + count then
          (List.range 8).foldl (fun a b => combine oracle.compression a (msgBlocks u b)) (salts u)
        else leaves u) := by
  induction count generalizing start leaves with
  | zero =>
    simp only [commitLeavesOracle, simulateQ_pure]
    congr 1; funext u
    have hnot : ¬ (start ≤ u ∧ u < start + 0) := by omega
    rw [if_neg hnot]
  | succ c ih =>
    simp only [commitLeavesOracle, simulateQ_bind, leafOracle_simulate, pure_bind]
    rw [ih (start + 1) _]
    congr 1; funext u
    by_cases h1 : start + 1 ≤ u ∧ u < start + 1 + c
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      by_cases h2 : u = start
      · subst h2; rw [if_pos rfl, if_pos (by omega)]
        simp only [Nat.zero_add]
      · rw [if_neg h2, if_neg (by omega)]

/-- Deterministic bottom Merkle heap under fixed `oracle`, `message`, and `salts`. -/
def commitHeapDet (oracle : Oracle) (message : Message) (salts : Nat → Digest) : Nat → Digest :=
  fun u =>
    if hi : LENGTH ≤ u ∧ u < 2 * LENGTH then
      leafDigest oracle.compression (salts (u - LENGTH)) (message ⟨u - LENGTH, by omega⟩)
    else if h16 : 16 ≤ u ∧ u < LENGTH then
      combine oracle.compression
        (commitHeapDet oracle message salts (2 * u))
        (commitHeapDet oracle message salts (2 * u + 1))
    else 0
termination_by u => 2 * LENGTH - u

private theorem commitHeapDet_leaf (oracle : Oracle) (message : Message) (salts : Nat → Digest)
    (i : Nat) (hi : i < LENGTH) :
    commitHeapDet oracle message salts (LENGTH + i) =
      leafDigest oracle.compression (salts i) (message ⟨i, hi⟩) := by
  rw [commitHeapDet]
  have h1 : LENGTH ≤ LENGTH + i ∧ LENGTH + i < 2 * LENGTH := by omega
  simp [h1]

private theorem commitHeapDet_parent (oracle : Oracle) (message : Message) (salts : Nat → Digest)
    (u : Nat) (hu1 : 16 ≤ u) (hu2 : u < LENGTH) :
    commitHeapDet oracle message salts u =
      combine oracle.compression
        (commitHeapDet oracle message salts (2 * u))
        (commitHeapDet oracle message salts (2 * u + 1)) := by
  rw [commitHeapDet]
  have h1 : ¬ (LENGTH ≤ u ∧ u < 2 * LENGTH) := by omega
  have h2 : 16 ≤ u ∧ u < LENGTH := ⟨hu1, hu2⟩
  simp [h1, h2]

private theorem commitParentsOracle_simulate (oracle : Oracle) (count start : Nat) (heap : Nat → Digest)
    (hstart : start < LENGTH) (hlo : 16 + count = start + 1)
    (det : Nat → Digest)
    (hdet_above : ∀ u, start < u → u < 2 * LENGTH → heap u = det u)
    (hdet_parent : ∀ u, 16 ≤ u → u < LENGTH →
      det u = combine oracle.compression (det (2 * u)) (det (2 * u + 1))) :
    ∃ heap', simulateQ oracle.world (commitParentsOracle start count heap) = pure heap' ∧
      ∀ u, 16 ≤ u → u < 2 * LENGTH → heap' u = det u := by
  induction count generalizing start heap with
  | zero =>
    refine ⟨heap, by simp [commitParentsOracle], fun u hu1 hu2 => hdet_above u (by omega) hu2⟩
  | succ c ih =>
    have h2u : 2 * start < 2 * LENGTH := by omega
    have h2u1 : 2 * start + 1 < 2 * LENGTH := by omega
    have hs_eq : combine oracle.compression (heap (2 * start)) (heap (2 * start + 1)) = det start := by
      rw [hdet_above (2 * start) (by omega) h2u, hdet_above (2 * start + 1) (by omega) h2u1]
      exact (hdet_parent start (by omega) hstart).symm
    cases c with
    | zero =>
      refine ⟨fun u => if u = start then combine oracle.compression (heap (2 * start)) (heap (2 * start + 1)) else heap u, ?_, fun u hu1 hu2 => ?_⟩
      · rw [commitParentsOracle]
        exact (simulateQ_world_compress_bind oracle (heap (2 * start + 1) ++ heap (2 * start)) _).trans
          (simulateQ_pure _ _)
      · dsimp only
        by_cases hus : u = start
        · rw [hus, if_pos rfl]; exact hs_eq
        · rw [if_neg hus]; exact hdet_above u (by omega) hu2
    | succ c' =>
      rcases ih (start - 1) (fun u => if u = start then combine oracle.compression (heap (2 * start)) (heap (2 * start + 1)) else heap u)
        (by omega) (by omega)
        (fun u hu1 hu2 => by
          by_cases hus : u = start
          · rw [hus, if_pos rfl, hs_eq]
          · rw [if_neg hus]; exact hdet_above u (by omega) hu2) with ⟨heap', hsim', hdet'⟩
      refine ⟨heap', ?_, hdet'⟩
      rw [commitParentsOracle]
      exact (simulateQ_world_compress_bind oracle (heap (2 * start + 1) ++ heap (2 * start)) _).trans hsim'

private theorem cosetTreeOracle_simulate (oracle : Oracle) (c : Fin (bfCodeLen 0) → GF256)
    (c0 : Nat → Digest) (hc : ∀ i (hi : i < bfCodeLen 0), c0 i = (c ⟨i, hi⟩).bits) :
    ∃ mt, simulateQ oracle.world (cosetTreeOracle c0 32) = pure mt ∧
      mt 1 = cosetTreeRoot oracle.compression 0 (by decide) c := by
  have hcomp : ∀ x, oracle.world (.inr (.inl x)) = pure (oracle.compression x) := fun _ => rfl
  rcases cosetTreeOracle_eq_cosetNode oracle.world oracle.compression hcomp 0 (by decide) c c0 hc with
    ⟨mt, hmt_node, hmt_sim⟩
  exact ⟨mt, hmt_sim, by simpa [cosetTreeRoot] using hmt_node 1 (by decide) (by decide)⟩

private theorem oracle_run_fst_eq_simulateQ (oracle : Oracle) {α : Type} (comp : OracleComp World α) :
    Prod.fst <$> oracle.run comp = simulateQ oracle.world comp :=
  QueryImpl.fst_map_run_withCost oracle.world
    (fun query => Multiplicative.ofAdd (Oracle.callCost query)) comp

private theorem support_simulateQ_subset (oracle : Oracle) {α : Type}
    (comp : OracleComp World α) {x : α}
    (hx : x ∈ support (simulateQ oracle.world comp)) : x ∈ support comp := by
  induction comp using OracleComp.inductionOn generalizing x with
  | pure a =>
    simpa [simulateQ_pure] using hx
  | query_bind q k ih =>
    rw [simulateQ_bind] at hx
    simp only [mem_support_bind_iff] at hx
    rcases hx with ⟨a, _, hk⟩
    exact (mem_support_bind_iff _ _ _).mpr ⟨a, mem_support_query q a, ih a hk⟩

private theorem submission_run_commit_counted (oracle : Oracle) (s : Submission)
    (message : Message) (res : Execution × Nat)
    (hres : res ∈ support (oracle.run (s.run .commit message))) :
    res.1.oracleCalls = res.2 := by
  unfold Submission.run at hres
  exact execute_counted_with_coins oracle (s.image .commit) (s.steps .commit)
    (s.initialState .commit message) true res hres

private theorem mem_support_sim_bind {α β : Type} (oracle : Oracle)
    {comp : OracleComp World β} {c1 : OracleComp World α} {c2 : α → OracleComp World β}
    (heq : comp = c1 >>= c2) {y : β}
    (hy : y ∈ support (simulateQ oracle.world comp)) :
    ∃ x : α, y ∈ support (simulateQ oracle.world (c2 x)) := by
  subst heq
  rw [simulateQ_bind, mem_support_bind_iff] at hy
  exact let ⟨x, _, hx⟩ := hy; ⟨x, hx⟩

theorem commitBodyOracle_simulate (oracle : Oracle) (message : Message)
    (answer : BitVec (256 * LENGTH)) :
    let salts : Nat → Digest := fun i => answer.extractLsb' (256 * i) 256
    let det := commitHeapDet oracle message salts
    let c0 := bfEncode 0 (fun i : Fin 16 => ⟨det (16 + i.val)⟩)
    ∃ leaves heap mt,
      simulateQ oracle.world (commitBodyOracle message answer) = pure (leaves, heap, mt) ∧
      (∀ u, 16 ≤ u → u < 2 * LENGTH → heap u = det u) ∧
      mt 1 = cosetTreeRoot oracle.compression 0 (by decide) c0 := by
  have hL : LENGTH = 2 ^ 24 := rfl
  dsimp only [commitBodyOracle]
  let msgBlocks : Nat → Nat → Digest := fun i b =>
    if hi : i < LENGTH then (message ⟨i, hi⟩).extractLsb' (256 * b) 256 else 0
  let salts : Nat → Digest := fun i => answer.extractLsb' (256 * i) 256
  let det := commitHeapDet oracle message salts
  rw [simulateQ_bind, commitLeavesOracle_simulate, pure_bind]
  let leaves : Nat → Digest := fun u =>
    if 0 ≤ u ∧ u < 0 + LENGTH then
      (List.range 8).foldl (fun a b => combine oracle.compression a (msgBlocks u b)) (salts u)
    else 0
  let heap0 : Nat → Digest := fun u => if LENGTH ≤ u then leaves (u - LENGTH) else 0
  have hheap0_det : ∀ u, LENGTH - 1 < u → u < 2 * LENGTH → heap0 u = det u := by
    intro u hu1 hu2
    have hge : LENGTH ≤ u := by omega
    have hsub : u - LENGTH < LENGTH := by omega
    have hlu : u = LENGTH + (u - LENGTH) := by omega
    dsimp only [det]
    rw [hlu, commitHeapDet_leaf oracle message salts (u - LENGTH) hsub]
    simp only [heap0, show LENGTH ≤ LENGTH + (u - LENGTH) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, leaves, Nat.zero_le, Nat.zero_add, hsub, and_self,
      leafDigest, msgBlocks, ↓reduceDIte]
  rcases commitParentsOracle_simulate oracle (LENGTH - 16) (LENGTH - 1) heap0
    (by omega) (by omega)
    det hheap0_det (fun u hu1 hu2 => commitHeapDet_parent oracle message salts u hu1 hu2) with
    ⟨heap, hheap_sim, hheap_det⟩
  rw [simulateQ_bind, hheap_sim, pure_bind]
  let y : Fin 16 → GF256 := fun i => ⟨heap (16 + i.val)⟩
  let c0f : Nat → Digest := fun i => if hi : i < 64 then (bfEncode 0 y ⟨i, hi⟩).bits else 0
  have hy_det : y = (fun i : Fin 16 => ⟨det (16 + i.val)⟩) := by
    funext i
    exact congrArg GF256.mk (hheap_det (16 + i.val) (by omega) (by omega))
  rcases cosetTreeOracle_simulate oracle (bfEncode 0 (fun i : Fin 16 => ⟨det (16 + i.val)⟩)) c0f
    (fun i hi => by
      have hi64 : i < 64 := hi
      simp only [c0f, hi64, ↓reduceDIte, hy_det]) with ⟨mt, hmt_sim, hmt_root⟩
  rw [simulateQ_bind, hmt_sim, pure_bind, simulateQ_pure]
  exact ⟨leaves, heap, mt, rfl, hheap_det, hmt_root⟩

set_option linter.constructorNameAsVariable false in
/-- Under any fixed `oracle`, every final state in the support of `oracle.run (submission.run .commit message)`
satisfies `CommittedState oracle message` and reports exact cycles and oracle calls. -/
theorem commit_oracle_committed (oracle : Oracle) (message : Message)
    (res : Execution × Nat)
    (hres : res ∈ support (oracle.run (submission.run .commit message))) :
    res.1.exit = .success ∧
    res.1.cycles = commitTotalCycles ∧
    res.1.oracleCalls = commitTotalCalls ∧
    res.2 = commitTotalCalls ∧
    CommittedState oracle message res.1.state := by
  rcases commit_execution message with ⟨finOf, hpost, hex⟩
  have hL : LENGTH = 2 ^ 24 := rfl
  have hmem_world : res.1 ∈ support (simulateQ oracle.world (submission.run .commit message)) := by
    rw [← oracle_run_fst_eq_simulateQ, support_map]
    exact ⟨res, hres, rfl⟩
  have hres_supp : res.1 ∈ support (submission.run .commit message) :=
    support_simulateQ_subset oracle (submission.run .commit message) hmem_world
  have hres_basic := commit_input_resources message res.1 hres_supp
  have hcost : res.2 = commitTotalCalls := by
    have hcnt := submission_run_commit_counted oracle submission message res hres
    omega
  refine ⟨hres_basic.1, hres_basic.2.1, hres_basic.2.2, hcost, ?_⟩
  rcases mem_support_sim_bind oracle hex hmem_world with ⟨answer, hbody_mem⟩
  rcases commitBodyOracle_simulate oracle message answer with ⟨leaves, heap, mt, hbody_sim, hheap_det, hmt_root⟩
  rw [simulateQ_bind, hbody_sim, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hbody_mem
  have hmem_body : (leaves, heap, mt) ∈ support (commitBodyOracle message answer) :=
    support_simulateQ_subset oracle (commitBodyOracle message answer)
      (by rw [hbody_sim]; exact Set.mem_singleton _)
  have hfp := hpost answer (leaves, heap, mt) hmem_body
  have hst : res.1.state = finOf answer (leaves, heap, mt) := congrArg Execution.state hbody_mem
  rw [hst]
  have hsalts : ∀ i < LENGTH, readDigest (finOf answer (leaves, heap, mt)) (commitSaltAddr + 32 * i) =
      answer.extractLsb' (256 * i) 256 := hfp.2.2
  have hheaps : ∀ u, 16 ≤ u → u < 2 * LENGTH →
      readDigest (finOf answer (leaves, heap, mt)) (commitTrapdoorAddr + 32 * u) =
        commitHeapDet oracle message (fun i => answer.extractLsb' (256 * i) 256) u := by
    intro u hu1 hu2
    rw [hfp.2.1 u hu1 hu2]; exact hheap_det u hu1 hu2
  refine ⟨?_, ?_, ?_⟩
  · rw [hfp.1]; dsimp only; rw [hmt_root]
    exact congrArg (cosetTreeRoot oracle.compression 0 (by decide))
      (congrArg (bfEncode 0)
        (funext fun i => congrArg GF256.mk (hheaps (16 + i.val) (by omega) (by omega)).symm))
  · intro p hp1 hp2
    rw [hheaps p hp1 (by omega), hheaps (2 * p) (by omega) (by omega),
        hheaps (2 * p + 1) (by omega) (by omega)]
    exact commitHeapDet_parent oracle message _ p hp1 hp2
  · intro i
    rw [hheaps (LENGTH + i.val) (by omega) (by omega),
        hsalts i.val i.isLt]
    exact commitHeapDet_leaf oracle message _ i.val i.isLt

end CommitGolfCandidate

