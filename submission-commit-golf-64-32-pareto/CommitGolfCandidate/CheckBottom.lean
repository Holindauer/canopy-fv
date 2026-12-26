import CommitGolfCandidate.CheckChunks
import CommitGolfCandidate.Rv64Helpers

/-!
# RV64IM Verification of `checkCode` Shared Bottom Loop (`871..909`)

Proves exact deterministic refinement under `simulateQ impl` for:
1. `sim_execute_climb_x20`: `climb-proof` (`1299..1336`) preserving `x20 = idx / 2 ^ depth`.
2. `execute_check_bottom_loop`: starting at `check-bottom` (`pc = 871`) with `rem > 0`
   positions (`∀ k < rem, (readWord64 s (idxA + 8 * k)).toNat < 2 ^ 24`),
   `scratchY0[c] = caps c` (`c : Fin 16`), `x24 = idxA`, `x8 = valA`, `x25 = proofA`,
   `x27 = rem`, `x21 = scratchCompress`:
   - If every bottom record verifies (`climbPath compress leaf pos sibs = caps ⟨pos / 2^20, _⟩`),
     halts `.success` with `28 * rem` oracle calls.
   - If any bottom record fails, halts `.failure` with `≤ 28 * rem` oracle calls.
-/

namespace CommitGolfCandidate.CheckBottom

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.VcrMacrosExtra CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubFull CommitGolfCandidate.ImageSlices
open CommitGolfCandidate.CanopyVCRSpec CommitGolfCandidate.OpeningSlices
open CommitGolfCandidate.Rv64Helpers CommitGolfCandidate.CheckSlices
open CommitGolfCandidate.CheckChunks

/-! ## 1. Branch, Memory & Pure Composition Helpers -/

abbrev readWord64 (s : MachineState) (addr : Nat) : Word :=
  s.getMem (BitVec.ofNat 64 addr)

private theorem exec_comp_pure (n1 n2 : Nat) (s0 s1 s2 : MachineState) (ex : Exit) (c1 c2 : Nat)
    (h1 : execute (submission.image .check) n1 s0 false = pure ⟨.unfinished, s1, c1, 0⟩)
    (h2 : execute (submission.image .check) n2 s1 false = pure ⟨ex, s2, c2, 0⟩) :
    execute (submission.image .check) (n1 + n2) s0 false = pure ⟨ex, s2, c1 + c2, 0⟩ := by
  rw [execute_add, h1, pure_bind]
  change (execute (submission.image .check) n2 s1 false >>= fun e => pure (e.charge c1 0)) = _
  rw [h2, pure_bind]; rfl

private theorem execBr_BEQ_mem (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BEQ r1 r2 imm)).mem = s.mem := by
  simp only [execInstrBr]; split <;> rfl
private theorem execBr_BEQ_reg (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ r1 r2 imm)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split <;> rfl
private theorem execBr_BEQ_pc_t (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1 == s.getReg r2) = true) :
    (execInstrBr s (.BEQ r1 r2 imm)).pc = s.pc + signExtend13 imm := by
  simp only [execInstrBr, h, ↓reduceIte, setPC_pc']
private theorem execBr_BEQ_pc_f (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1 == s.getReg r2) = false) :
    (execInstrBr s (.BEQ r1 r2 imm)).pc = s.pc + 4 := by
  simp only [execInstrBr, h, Bool.false_eq_true, ↓reduceIte, setPC_pc']
private theorem execBr_BNE_mem (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 imm)).mem = s.mem := by
  simp only [execInstrBr]; split <;> rfl
private theorem execBr_BNE_reg (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE r1 r2 imm)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split <;> rfl
private theorem execBr_BNE_pc_t (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1 != s.getReg r2) = true) :
    (execInstrBr s (.BNE r1 r2 imm)).pc = s.pc + signExtend13 imm := by
  simp only [execInstrBr, h, ↓reduceIte, setPC_pc']
private theorem execBr_BNE_pc_f (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13)
    (h : (s.getReg r1 != s.getReg r2) = false) :
    (execInstrBr s (.BNE r1 r2 imm)).pc = s.pc + 4 := by
  simp only [execInstrBr, h, Bool.false_eq_true, ↓reduceIte, setPC_pc']

/-! ## 2. `climb-proof` (`1299..1336`) Tracking `x20 = idx / 2 ^ depth` -/

private def clAndi : Instr := .ANDI .x7 .x20 1#12
private def clBeq  : Instr := .BEQ .x7 .x0 72#13
private def clJal  : Instr := .JAL .x0 36#21
private def clTail : List Instr :=
  [.ADDI .x25 .x25 32#12, .SRLI .x20 .x20 1#6, .ADDI .x29 .x29 (BitVec.ofNat 12 4095)]
private def clBne  : Instr := .BNE .x29 .x0 (BitVec.ofNat 13 (8192 - 144))
private def clRet  : Instr := .JALR .x0 .x1 0#12

private def climbLit : List Instr :=
  [clAndi, clBeq] ++
  copyDigestInstrs .x21 .x21 0 32 ++
  copyDigestInstrs .x25 .x21 0 0 ++
  [clJal] ++
  copyDigestInstrs .x25 .x21 0 32 ++
  compressScratchInstrs ++
  clTail ++
  [clBne, clRet]

set_option maxRecDepth 65536 in
private theorem climbProofInstrs_eq_lit : climbProofInstrs = climbLit := by decide

private theorem check_hasClimbLit : HasSlice (submission.image .check) 1299 climbLit := by
  have h := check_hasClimbProof
  unfold HasClimbProof at h
  rw [climbProofInstrs_eq_lit] at h
  exact h

private theorem cl_sub (off : Nat) (sub : List Instr)
    (hle : off + sub.length ≤ climbLit.length)
    (heq : (climbLit.drop off).take sub.length = sub) :
    HasSlice (submission.image .check) (1299 + off) sub :=
  hasSlice_extract check_hasClimbLit off hle heq

private theorem cl_fetch (off : Nat) (i : Instr) (s : MachineState)
    (hlt : off < climbLit.length)
    (heq : climbLit[off]'hlt = i)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * (1299 + off))) :
    fetch (submission.image .check) s = some (.base i) := by
  have hf := fetch_of_hasSlice check_hasClimbLit s off hlt hpc
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, heq] at hf
  exact hf

private theorem sim_execute_compressScratch_any {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (image : Image) (baseIdx bufAddr : Nat) (s : MachineState)
    (hslice : HasSlice image baseIdx compressScratchInstrs)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 bufAddr)
    (hbufA : bufAddr % 8 = 0) (hbufB : bufAddr + 64 ≤ MEMORY_BYTES) :
    let d := combine compress (readDigest s bufAddr) (readDigest s (bufAddr + 32))
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 6)) ∧
      readDigest s' bufAddr = d ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word, (w.toNat < bufAddr ∨ bufAddr + 32 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute image 6 s false) =
        pure ⟨.unfinished, s', 5 + COMPRESSION_CYCLES, 1⟩ := by
  intro d
  have hex := execute_compressScratch image baseIdx bufAddr s false hslice hpc hx21 hbufA (by omega)
  refine ⟨compressScratchNext s baseIdx bufAddr d, rfl, ?_, ?_, ?_, ?_⟩
  · have h1 := readDigest_setDigestWords_eq s bufAddr d (by unfold MEMORY_BYTES at hbufB; omega)
    have h2 : readDigest (compressScratchNext s baseIdx bufAddr d) bufAddr =
        readDigest (setDigestWords s bufAddr d) bufAddr :=
      readDigest_congr _ _ _ (fun _ _ => by simp only [compressScratchNext, MachineState.getMem,
        MachineState.setPC, MachineState.setReg])
    rw [h2, h1]
  · intro r h5 h10 h11 h12 h13
    have hr1 : (compressScratchNext s baseIdx bufAddr d).getReg r =
        (setDigestWords s bufAddr d).getReg r := by
      simp only [compressScratchNext, getReg_setPC', getReg_setReg_ne',
        ne_eq, h5, h10, h11, h12, h13, not_false_eq_true]
    rw [hr1, setDigestWords_getReg]
  · intro w hw
    have hm : (compressScratchNext s baseIdx bufAddr d).getMem w =
        (setDigestWords s bufAddr d).getMem w := by
      simp only [compressScratchNext, MachineState.getMem, MachineState.setPC, MachineState.setReg]
    rw [hm]
    exact setDigestWords_getMem_outside s bufAddr d w (fun j hj heq => by
      have hlt : bufAddr + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at hbufB; omega
      have htn : w.toNat = bufAddr + 8 * j := by
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega)
  · rw [hex]
    exact (sim_world_compress_bind impl compress hcomp _ _).trans (simulateQ_pure _ _)

private theorem sim_execute_climb_step {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (bufAddr sibPtr idx depth : Nat) (s : MachineState)
    (hdepth : 0 < depth) (hdepthLt : depth < 2 ^ 64) (hidxLt : idx < 2 ^ 64)
    (hbufA : bufAddr % 8 = 0) (hbufB : bufAddr + 64 ≤ MEMORY_BYTES)
    (hsibA : sibPtr % 8 = 0) (hsibB : sibPtr + 32 ≤ MEMORY_BYTES)
    (hdisj : sibPtr + 32 ≤ bufAddr ∨ bufAddr + 64 ≤ sibPtr)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 1299))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 idx)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 bufAddr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 sibPtr)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 depth) :
    let cur := readDigest s bufAddr
    let sib := readDigest s sibPtr
    let nxt := if idx % 2 = 0 then combine compress cur sib else combine compress sib cur
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if depth = 1 then 1336 else 1299)) ∧
      s'.getReg .x20 = BitVec.ofNat 64 (idx / 2) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (sibPtr + 32) ∧
      s'.getReg .x29 = BitVec.ofNat 64 (depth - 1) ∧
      readDigest s' bufAddr = nxt ∧
      (∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
        reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x20 → reg ≠ .x25 → reg ≠ .x29 →
        s'.getReg reg = s.getReg reg) ∧
      (∀ w : Word, (w.toNat < bufAddr ∨ bufAddr + 64 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .check) (climbLevelSteps idx) s false) =
        pure ⟨.unfinished, s', climbLevelCycles idx, 1⟩ := by
  intro cur sib nxt
  -- 1299: ANDI x7 x20 1
  have hf0 := cl_fetch 0 clAndi s (by decide) (by decide) hpc
  have h0 := execute_step_base _ s false clAndi hf0 rfl rfl
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = execInstrBr s clAndi := ⟨_, rfl⟩
  rw [← hs1_def] at h0
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 1300) := by
    rw [hs1_def]; simp only [clAndi, execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    rw [hs1_def]; simp only [clAndi, execInstrBr]; rw [setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x7 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1_def]; simp only [clAndi, execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 (idx % 2) := by
    rw [hs1_def]; simp only [clAndi, execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hx20, signExtend12_ofNat_lt 1 (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hidxLt, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx % 2 < 2 ^ 64),
        show (1 : Nat) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  -- 1300: BEQ x7 x0 +72 (to 1318 if idx%2=0 else 1301)
  have hf1 := cl_fetch 1 clBeq s1 (by decide) (by decide) hs1_pc
  have h1 := execute_step_base _ s1 false clBeq hf1 rfl rfl
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = execInstrBr s1 clBeq := ⟨_, rfl⟩
  rw [← hs2_def] at h1
  have h01 : execute (submission.image .check) 2 s false = pure ⟨.unfinished, s2, 2, 0⟩ :=
    exec_comp_pure 1 1 s s1 s2 .unfinished 1 1 h0 h1
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; unfold clBeq; rw [execBr_BEQ_mem, hs1_mem]
  have hs2_reg : ∀ r : Reg, r ≠ .x7 → s2.getReg r = s.getReg r := fun r hr => by
    rw [hs2_def]; unfold clBeq; rw [execBr_BEQ_reg, hs1_reg r hr]
  -- Branch to reach 1326 (`compressScratch`) with `bufAddr` holding `(left, right)`
  have hreach_comp :
      ∃ sc,
        sc.pc = BitVec.ofNat 64 (0x1000 + 4 * 1326) ∧
        readDigest sc bufAddr = (if idx % 2 = 0 then cur else sib) ∧
        readDigest sc (bufAddr + 32) = (if idx % 2 = 0 then sib else cur) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → sc.getReg r = s.getReg r) ∧
        (∀ w : Word, (w.toNat < bufAddr ∨ bufAddr + 64 ≤ w.toNat) → sc.getMem w = s.getMem w) ∧
        execute (submission.image .check) (if idx % 2 = 0 then 10 else 19) s false =
          pure ⟨.unfinished, sc, if idx % 2 = 0 then 10 else 19, 0⟩ := by
    by_cases hpar : idx % 2 = 0
    · have hbeq : (s1.getReg .x7 == s1.getReg .x0) = true := by
        rw [hs1_x7, hpar, getReg_x0']; rfl
      have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 1318) := by
        rw [hs2_def]; unfold clBeq; rw [execBr_BEQ_pc_t s1 .x7 .x0 72#13 hbeq, hs1_pc]; decide
      -- 1318..1325: copyDigest x25 x21 0 32
      rcases execute_copyDigest_post (submission.image .check) 1318 .x25 .x21 0 32 sibPtr bufAddr s2
        (cl_sub 19 _ (by decide) (by decide)) hs2_pc
        (by rw [hs2_reg .x25 (by decide), hx25]) (by rw [hs2_reg .x21 (by decide), hx21])
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
        (by decide) (by decide) (by omega) (by omega)
        (by rcases hdisj with h | h; { left; omega }; { right; left; omega }) with
        ⟨sc, hsc_pc, hsc_rd, hsc_reg, hsc_mem, hsc_ex⟩
      have htot : execute (submission.image .check) 10 s false = pure ⟨.unfinished, sc, 10, 0⟩ :=
        exec_comp_pure 2 8 s s2 sc .unfinished 2 8 h01 hsc_ex
      refine ⟨sc, hsc_pc, ?_, ?_, ?_, ?_, by simp only [hpar, ↓reduceIte]; exact htot⟩
      · simp only [hpar, ↓reduceIte]
        have hpres : readDigest sc bufAddr = readDigest s2 bufAddr :=
          readDigest_congr sc s2 _ (fun j hj => hsc_mem _ (by
            left
            have hlt : bufAddr + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at hbufB; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega))
        rw [hpres, readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]
      · simp only [hpar, ↓reduceIte]
        rw [hsc_rd, Nat.add_zero]
        exact readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])
      · intro r h6 h7; rw [hsc_reg r h6, hs2_reg r h7]
      · intro w hw
        have h1 : sc.getMem w = s2.getMem w := hsc_mem w (by omega)
        rw [h1]; simp only [MachineState.getMem, hs2_mem]
    · have hmod1 : idx % 2 = 1 := by omega
      have hbeq : (s1.getReg .x7 == s1.getReg .x0) = false := by
        rw [hs1_x7, hmod1, getReg_x0']; rfl
      have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 1301) := by
        rw [hs2_def]; unfold clBeq; rw [execBr_BEQ_pc_f s1 .x7 .x0 72#13 hbeq, hs1_pc]; decide
      -- 1301..1308: copyDigest x21 x21 0 32 (cur -> bufAddr + 32)
      rcases execute_copyDigest_post (submission.image .check) 1301 .x21 .x21 0 32 bufAddr bufAddr s2
        (cl_sub 2 _ (by decide) (by decide)) hs2_pc
        (by rw [hs2_reg .x21 (by decide), hx21]) (by rw [hs2_reg .x21 (by decide), hx21])
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
        (by decide) (by decide) (by omega) (by omega) (by left; omega) with
        ⟨s3, hs3_pc, hs3_rd, hs3_reg, hs3_mem, hs3_ex⟩
      -- 1309..1316: copyDigest x25 x21 0 0 (sib -> bufAddr)
      rcases execute_copyDigest_post (submission.image .check) 1309 .x25 .x21 0 0 sibPtr bufAddr s3
        (cl_sub 10 _ (by decide) (by decide)) hs3_pc
        (by rw [hs3_reg .x25 (by decide), hs2_reg .x25 (by decide), hx25])
        (by rw [hs3_reg .x21 (by decide), hs2_reg .x21 (by decide), hx21])
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
        (by decide) (by decide) (by omega) (by omega)
        (by rcases hdisj with h | h; { left; omega }; { right; left; omega }) with
        ⟨s4, hs4_pc, hs4_rd, hs4_reg, hs4_mem, hs4_ex⟩
      -- 1317: JAL x0 +36 -> 1326
      have hf18 := cl_fetch 18 clJal s4 (by decide) (by decide) hs4_pc
      have h18 := execute_step_base _ s4 false clJal hf18 rfl rfl
      obtain ⟨sc, hsc_def⟩ : ∃ sc, sc = execInstrBr s4 clJal := ⟨_, rfl⟩
      rw [← hsc_def] at h18
      have hsc_pc : sc.pc = BitVec.ofNat 64 (0x1000 + 4 * 1326) := by
        rw [hsc_def]; simp only [clJal, execInstrBr, setPC_pc', hs4_pc]; decide
      have hsc_mem : sc.mem = s4.mem := by
        rw [hsc_def]; simp only [clJal, execInstrBr]; rw [setPC_mem', setReg_mem']
      have hsc_reg : ∀ r : Reg, sc.getReg r = s4.getReg r := fun r => by
        rw [hsc_def]; simp only [clJal, execInstrBr, getReg_setPC']
        cases r <;> rfl
      have htot : execute (submission.image .check) 19 s false = pure ⟨.unfinished, sc, 19, 0⟩ := by
        have h10 := exec_comp_pure 2 8 s s2 s3 .unfinished 2 8 h01 hs3_ex
        have h18a := exec_comp_pure 10 8 s s3 s4 .unfinished 10 8 h10 hs4_ex
        exact exec_comp_pure 18 1 s s4 sc .unfinished 18 1 h18a h18
      refine ⟨sc, hsc_pc, ?_, ?_, ?_, ?_, by simp only [hpar, ↓reduceIte]; exact htot⟩
      · simp only [hpar, ↓reduceIte]
        rw [readDigest_congr sc s4 _ (fun _ _ => by simp only [MachineState.getMem, hsc_mem])]
        rw [show bufAddr = bufAddr + 0 from (Nat.add_zero _).symm, hs4_rd, Nat.add_zero]
        have hpres : readDigest s3 sibPtr = readDigest s2 sibPtr :=
          readDigest_congr s3 s2 _ (fun j hj => hs3_mem _ (by
            have hlt : sibPtr + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at hsibB; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
            rcases hdisj with h | h; { left; omega }; { right; omega }))
        rw [hpres, readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])]
      · simp only [hpar, ↓reduceIte]
        rw [readDigest_congr sc s4 _ (fun _ _ => by simp only [MachineState.getMem, hsc_mem])]
        have hpres : readDigest s4 (bufAddr + 32) = readDigest s3 (bufAddr + 32) :=
          readDigest_congr s4 s3 _ (fun j hj => hs4_mem _ (by
            right
            have hlt : bufAddr + 32 + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at hbufB; omega
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega))
        rw [hpres, hs3_rd, Nat.add_zero]
        exact readDigest_congr s2 s _ (fun _ _ => by simp only [MachineState.getMem, hs2_mem])
      · intro r h6 h7; rw [hsc_reg r, hs4_reg r h6, hs3_reg r h6, hs2_reg r h7]
      · intro w hw
        have h1 : sc.getMem w = s4.getMem w := by simp only [MachineState.getMem, hsc_mem]
        have h2 : s4.getMem w = s3.getMem w := hs4_mem w (by simp only [Nat.add_zero]; omega)
        have h3 : s3.getMem w = s2.getMem w := hs3_mem w (by omega)
        rw [h1, h2, h3]; simp only [MachineState.getMem, hs2_mem]
  rcases hreach_comp with ⟨sc, hsc_pc, hsc_lo, hsc_hi, hsc_reg, hsc_mem, hsc_ex⟩
  -- 1326..1331: compressScratch (6 steps, 5 + COMPRESSION_CYCLES, 1 call)
  rcases sim_execute_compressScratch_any impl compress hcomp (submission.image .check) 1326 bufAddr sc
    (cl_sub 27 _ (by decide) (by decide)) hsc_pc
    (by rw [hsc_reg .x21 (by decide) (by decide), hx21]) hbufA hbufB with
    ⟨sd, hsd_pc, hsd_rd, hsd_reg, hsd_mem, hsd_ex⟩
  have hsd_rd_nxt : readDigest sd bufAddr = nxt := by
    rw [hsd_rd, hsc_lo, hsc_hi]
    by_cases hpar : idx % 2 = 0 <;> simp only [nxt, hpar, ↓reduceIte, combine] <;> rfl
  -- 1332..1334: ADDI x25 x25 32; SRLI x20 x20 1; ADDI x29 x29 -1
  have htail := execute_linear_block _ 1332 clTail sd false
    (cl_sub 33 _ (by decide) (by decide)) hsd_pc
    (by intro i hi; simp only [clTail, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro j hj; simp only [clTail, List.length_cons, List.length_nil] at hj
        interval_cases j <;> rfl)
  obtain ⟨se, hse_def⟩ : ∃ se, se = clTail.foldl execInstrBr sd := ⟨_, rfl⟩
  rw [show clTail.length = 3 from rfl, ← hse_def] at htail
  have hse_pc : se.pc = BitVec.ofNat 64 (0x1000 + 4 * 1335) := by
    simp only [hse_def, clTail, List.foldl, execInstrBr, setPC_pc', hsd_pc, pc_add_four]
  have hse_mem : se.mem = sd.mem := by
    simp only [hse_def, clTail, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hsd_x25 : sd.getReg .x25 = BitVec.ofNat 64 sibPtr := by
    rw [hsd_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide),
        hsc_reg .x25 (by decide) (by decide), hx25]
  have hsd_x20 : sd.getReg .x20 = BitVec.ofNat 64 idx := by
    rw [hsd_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide),
        hsc_reg .x20 (by decide) (by decide), hx20]
  have hsd_x29 : sd.getReg .x29 = BitVec.ofNat 64 depth := by
    rw [hsd_reg .x29 (by decide) (by decide) (by decide) (by decide) (by decide),
        hsc_reg .x29 (by decide) (by decide), hx29]
  have hse_x25 : se.getReg .x25 = BitVec.ofNat 64 (sibPtr + 32) := by
    simp only [hse_def, clTail, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hsd_x25,
      signExtend12_ofNat_lt 32 (by omega), add_ofNat_eq]
  have hse_x20 : se.getReg .x20 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hse_def, clTail, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hsd_x20,
      show (1#6 : BitVec 6).toNat = 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hidxLt, Nat.mod_eq_of_lt (show idx / 2 < 2 ^ 64 by omega),
        Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hse_x29 : se.getReg .x29 = BitVec.ofNat 64 (depth - 1) := by
    have hneg1 : signExtend12 (BitVec.ofNat 12 4095) = (-1#64 : Word) := by decide
    simp only [hse_def, clTail, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hsd_x29, hneg1]
    rw [← sub_eq_add_neg, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdepthLt, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (show depth - 1 < 2 ^ 64 by omega)]
    omega
  have hse_reg : ∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
      reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x20 → reg ≠ .x25 → reg ≠ .x29 →
      se.getReg reg = s.getReg reg := by
    intro reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29
    have h1 : se.getReg reg = sd.getReg reg := by
      simp only [hse_def, clTail, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h20, h25, h29, not_false_eq_true]
    rw [h1, hsd_reg reg h5 h10 h11 h12 h13, hsc_reg reg h6 h7]
  -- 1335: BNE x29 x0 -144 (back to 1299 if depth ≠ 1 else 1336)
  have hf36 := cl_fetch 36 clBne se (by decide) (by decide) hse_pc
  have h36 := execute_step_base _ se false clBne hf36 rfl rfl
  obtain ⟨sf, hsf_def⟩ : ∃ sf, sf = execInstrBr se clBne := ⟨_, rfl⟩
  rw [← hsf_def] at h36
  have hsf_mem : sf.mem = sd.mem := by rw [hsf_def]; unfold clBne; rw [execBr_BNE_mem, hse_mem]
  have hsf_reg_all : ∀ r : Reg, sf.getReg r = se.getReg r := fun r => by
    rw [hsf_def]; unfold clBne; rw [execBr_BNE_reg]
  have hsf_pc : sf.pc = BitVec.ofNat 64 (0x1000 + 4 * (if depth = 1 then 1336 else 1299)) := by
    by_cases hd1 : depth = 1
    · have hbne : (se.getReg .x29 != se.getReg .x0) = false := by
        rw [hse_x29, hd1, getReg_x0']; rfl
      simp only [hd1, ↓reduceIte]
      rw [hsf_def]; unfold clBne; rw [execBr_BNE_pc_f se .x29 .x0 _ hbne, hse_pc]; decide
    · have hbne : (se.getReg .x29 != se.getReg .x0) = true := by
        rw [hse_x29, getReg_x0']; apply bne_iff_ne.mpr; intro heq
        have h := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show depth - 1 < 2 ^ 64 by omega),
          Nat.zero_mod] at h
        omega
      simp only [hd1, ↓reduceIte]
      rw [hsf_def]; unfold clBne; rw [execBr_BNE_pc_t se .x29 .x0 _ hbne, hse_pc]; decide
  -- Compose execution
  have h34 : execute (submission.image .check) 4 sd false = pure ⟨.unfinished, sf, 4, 0⟩ :=
    exec_comp_pure 3 1 sd se sf .unfinished 3 1 htail h36
  have hsim_tot : simulateQ impl (execute (submission.image .check) (climbLevelSteps idx) s false) =
      pure ⟨.unfinished, sf, climbLevelCycles idx, 1⟩ := by
    have hsplit : climbLevelSteps idx = ((if idx % 2 = 0 then 10 else 19) + 6) + 4 := by
      unfold climbLevelSteps; split <;> omega
    have hcsplit : climbLevelCycles idx = ((if idx % 2 = 0 then 10 else 19) + (5 + COMPRESSION_CYCLES)) + 4 := by
      unfold climbLevelCycles; split <;> omega
    rw [hsplit, hcsplit]
    have hsc_sim : simulateQ impl (execute (submission.image .check)
        (if idx % 2 = 0 then 10 else 19) s false) =
        pure ⟨.unfinished, sc, if idx % 2 = 0 then 10 else 19, 0⟩ := by
      rw [hsc_ex]; simp only [simulateQ_pure]
    have h12 : simulateQ impl (execute (submission.image .check)
        ((if idx % 2 = 0 then 10 else 19) + 6) s false) =
        pure ⟨.unfinished, sd, (if idx % 2 = 0 then 10 else 19) + (5 + COMPRESSION_CYCLES), 1⟩ := by
      rw [sim_execute_compose impl _ _ 6 s sc _ 0 hsc_sim, hsd_ex]
      simp only [map_pure, Execution.charge, Nat.zero_add]
    rw [sim_execute_compose impl _ _ 4 s sd _ 1 h12, h34]
    simp only [simulateQ_pure, map_pure, Execution.charge, Nat.add_zero]
  refine ⟨sf, hsf_pc, by rw [hsf_reg_all, hse_x20], by rw [hsf_reg_all, hse_x25],
    by rw [hsf_reg_all, hse_x29], ?_, ?_, ?_, hsim_tot⟩
  · rw [readDigest_congr sf sd _ (fun _ _ => by simp only [MachineState.getMem, hsf_mem])]
    exact hsd_rd_nxt
  · intro reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29
    rw [hsf_reg_all, hse_reg reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29]
  · intro w hw
    have h1 : sf.getMem w = sd.getMem w := by simp only [MachineState.getMem, hsf_mem]
    have h2 : sd.getMem w = sc.getMem w := hsd_mem w (by omega)
    rw [h1, h2, hsc_mem w hw]

/-- Full `climb-proof` (`1299..1336`) returning `x20 = idx / 2 ^ depth` as well as the climbed root. -/
theorem sim_execute_climb_x20 {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (bufAddr sibBase idx depth retIdx : Nat) (s : MachineState)
    (hdepth : 0 < depth) (hdepthLt : depth < 2 ^ 64) (hidxLt : idx < 2 ^ 64)
    (hbufA : bufAddr % 8 = 0) (hbufB : bufAddr + 64 ≤ MEMORY_BYTES)
    (hsibA : sibBase % 8 = 0) (hsibB : sibBase + 32 * depth ≤ MEMORY_BYTES)
    (hdisj : sibBase + 32 * depth ≤ bufAddr ∨ bufAddr + 64 ≤ sibBase)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 1299))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (_hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 idx)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 bufAddr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 sibBase)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 depth) :
    let cur := readDigest s bufAddr
    let sibs := (List.range depth).map (fun d => readDigest s (sibBase + 32 * d))
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx) ∧
      readDigest s' bufAddr = climbPath compress cur idx sibs ∧
      s'.getReg .x20 = BitVec.ofNat 64 (idx / 2 ^ depth) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (sibBase + 32 * depth) ∧
      (∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
        reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x20 → reg ≠ .x25 → reg ≠ .x29 →
        s'.getReg reg = s.getReg reg) ∧
      (∀ w : Word, (w.toNat < bufAddr ∨ bufAddr + 64 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .check) (climbSteps idx depth) s false) =
        pure ⟨.unfinished, s', climbCycles idx depth, depth⟩ := by
  intro cur sibs
  have hloop : ∀ (d sibPtr idx' : Nat) (s0 : MachineState),
      0 < d → d < 2 ^ 64 → idx' < 2 ^ 64 →
      sibPtr % 8 = 0 → sibPtr + 32 * d ≤ MEMORY_BYTES →
      (sibPtr + 32 * d ≤ bufAddr ∨ bufAddr + 64 ≤ sibPtr) →
      s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 1299) →
      s0.getReg .x20 = BitVec.ofNat 64 idx' →
      s0.getReg .x21 = BitVec.ofNat 64 bufAddr →
      s0.getReg .x25 = BitVec.ofNat 64 sibPtr →
      s0.getReg .x29 = BitVec.ofNat 64 d →
      ∃ se,
        se.pc = BitVec.ofNat 64 (0x1000 + 4 * 1336) ∧
        readDigest se bufAddr = climbPath compress (readDigest s0 bufAddr) idx'
          ((List.range d).map (fun k => readDigest s0 (sibPtr + 32 * k))) ∧
        se.getReg .x20 = BitVec.ofNat 64 (idx' / 2 ^ d) ∧
        se.getReg .x25 = BitVec.ofNat 64 (sibPtr + 32 * d) ∧
        (∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
          reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x20 → reg ≠ .x25 → reg ≠ .x29 →
          se.getReg reg = s0.getReg reg) ∧
        (∀ w : Word, (w.toNat < bufAddr ∨ bufAddr + 64 ≤ w.toNat) → se.getMem w = s0.getMem w) ∧
        simulateQ impl (execute (submission.image .check) (climbSteps idx' d - 1) s0 false) =
          pure ⟨.unfinished, se, climbCycles idx' d - 1, d⟩ := by
    intro d
    induction d with
    | zero => intro _ _ _ hd; omega
    | succ d' ih =>
      intro sibPtr idx' s0 _ hdLt hiLt hsA' hsB' hdj' hpc' hx20' hx21' hx25' hx29'
      rcases sim_execute_climb_step impl compress hcomp bufAddr sibPtr idx' (d' + 1) s0
        (by omega) hdLt hiLt hbufA hbufB hsA' (by omega)
        (by rcases hdj' with h | h; { left; omega }; { right; omega })
        hpc' hx20' hx21' hx25' hx29' with
        ⟨s1, hs1_pc, hs1_x20, hs1_x25, hs1_x29, hs1_rd, hs1_reg, hs1_mem, hs1_ex⟩
      cases d' with
      | zero =>
        simp only [↓reduceIte] at hs1_pc
        refine ⟨s1, hs1_pc, ?_, ?_, ?_, hs1_reg, hs1_mem, ?_⟩
        · simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
            Nat.mul_zero, Nat.add_zero, climbPath]
          by_cases hpar : idx' % 2 = 0
          · simp only [hpar, ↓reduceIte] at hs1_rd ⊢; exact hs1_rd
          · have hmod1 : idx' % 2 = 1 := by omega
            simp only [hmod1, ↓reduceIte] at hs1_rd ⊢; exact hs1_rd
        · rw [Nat.pow_one]; exact hs1_x20
        · rw [Nat.mul_one]; exact hs1_x25
        · simp only [climbSteps, climbCycles, Nat.add_sub_cancel]; exact hs1_ex
      | succ d'' =>
        have hnot1 : d'' + 1 + 1 ≠ 1 := by omega
        simp only [hnot1, ↓reduceIte, Nat.add_sub_cancel] at hs1_pc hs1_x29
        rcases ih (sibPtr + 32) (idx' / 2) s1 (by omega) (by omega) (by omega)
          (by omega) (by omega) (by rcases hdj' with h | h; { left; omega }; { right; omega })
          hs1_pc hs1_x20
          (by rw [hs1_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hx21'])
          hs1_x25 hs1_x29 with
          ⟨se, hse_pc, hse_rd, hse_x20, hse_x25, hse_reg, hse_mem, hse_ex⟩
        refine ⟨se, hse_pc, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hmap : ((List.range (d'' + 1 + 1)).map (fun k => readDigest s0 (sibPtr + 32 * k))) =
              readDigest s0 sibPtr ::
                ((List.range (d'' + 1)).map (fun k => readDigest s1 (sibPtr + 32 + 32 * k))) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [Nat.mul_zero, Nat.add_zero]
            apply congrArg (List.cons _)
            apply List.map_congr_left
            intro k hk
            rw [List.mem_range] at hk
            simp only [Function.comp_apply]
            rw [show sibPtr + 32 * (k + 1) = sibPtr + 32 + 32 * k by omega]
            symm
            exact readDigest_congr s1 s0 _ (fun j hj => hs1_mem _ (by
              have hlt : sibPtr + 32 + 32 * k + 8 * j < 2 ^ 64 := by
                unfold MEMORY_BYTES at hsB'; omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
              rcases hdj' with h | h; { left; omega }; { right; omega }))
          rw [hmap, climbPath, hse_rd, hs1_rd]
          by_cases hpar : idx' % 2 = 0
          · simp only [hpar, ↓reduceIte]; rfl
          · have hmod1 : idx' % 2 = 1 := by omega
            simp only [hmod1, ↓reduceIte]; rfl
        · rw [hse_x20, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
        · rw [hse_x25, show sibPtr + 32 + 32 * (d'' + 1) = sibPtr + 32 * (d'' + 1 + 1) by omega]
        · intro reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29
          rw [hse_reg reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29,
              hs1_reg reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29]
        · intro w hw; rw [hse_mem w hw, hs1_mem w hw]
        · have hst_pos : 1 ≤ climbSteps (idx' / 2) (d'' + 1) := by
            unfold climbSteps climbLevelSteps; split <;> omega
          have hcy_pos : 1 ≤ climbCycles (idx' / 2) (d'' + 1) := by
            unfold climbCycles climbLevelCycles; split <;> omega
          have hst_eq : climbSteps idx' (d'' + 1 + 1) - 1 =
              climbLevelSteps idx' + (climbSteps (idx' / 2) (d'' + 1) - 1) := by
            change climbLevelSteps idx' + climbSteps (idx' / 2) (d'' + 1) - 1 = _
            omega
          have hcy_eq : climbCycles idx' (d'' + 1 + 1) - 1 =
              climbLevelCycles idx' + (climbCycles (idx' / 2) (d'' + 1) - 1) := by
            change climbLevelCycles idx' + climbCycles (idx' / 2) (d'' + 1) - 1 = _
            omega
          rw [hst_eq, hcy_eq, sim_execute_compose impl _ _ _ _ _ _ _ hs1_ex, hse_ex]
          simp only [map_pure, Execution.charge]
          rw [show 1 + (d'' + 1) = d'' + 1 + 1 by omega]
  rcases hloop depth sibBase idx s hdepth hdepthLt hidxLt hsibA hsibB hdisj
    hpc hx20 hx21 hx25 hx29 with ⟨se, hse_pc, hse_rd, hse_x20, hse_x25, hse_reg, hse_mem, hse_ex⟩
  -- 1336: JALR x0 x1 0
  have hf37 := cl_fetch 37 clRet se (by decide) (by decide) hse_pc
  have h37 := execute_step_base _ se false clRet hf37 rfl rfl
  obtain ⟨sf, hsf_def⟩ : ∃ sf, sf = execInstrBr se clRet := ⟨_, rfl⟩
  rw [← hsf_def] at h37
  have hse_x1 : se.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
    rw [hse_reg .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), hx1]
  have hsf_pc : sf.pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx) := by
    rw [hsf_def]; simp only [clRet, execInstrBr, setPC_pc', hse_x1,
      signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq, Nat.add_zero]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.testBit_zero, show (0x1000 + 4 * retIdx) % 2 = 0 by omega,
        show (0 : Nat) ≠ 1 by decide, decide_false, Bool.and_false, Bool.false_and]
    · have h1 : Nat.testBit 1 i = false := by
        cases h : i with
        | zero => exact absurd h hi0
        | succ k => simp [Nat.testBit_succ]
      simp only [hi, decide_true, Bool.true_and, h1, Bool.and_false, Bool.not_false, Bool.and_true]
  have hsf_mem : sf.mem = se.mem := by
    rw [hsf_def]; simp only [clRet, execInstrBr]; rw [setPC_mem', setReg_mem']
  have hsf_reg : ∀ r : Reg, sf.getReg r = se.getReg r := fun r => by
    rw [hsf_def]; simp only [clRet, execInstrBr, getReg_setPC']
    cases r <;> rfl
  have hst_pos : 1 ≤ climbSteps idx depth := by
    cases depth with
    | zero => omega
    | succ d' => unfold climbSteps climbLevelSteps; split <;> omega
  have hcy_pos : 1 ≤ climbCycles idx depth := by
    cases depth with
    | zero => omega
    | succ d' => unfold climbCycles climbLevelCycles; split <;> omega
  have hsim_all : simulateQ impl (execute (submission.image .check) (climbSteps idx depth) s false) =
      pure ⟨.unfinished, sf, climbCycles idx depth, depth⟩ := by
    rw [show climbSteps idx depth = (climbSteps idx depth - 1) + 1 by omega,
        sim_execute_compose impl _ _ 1 s se _ depth hse_ex, h37]
    simp only [simulateQ_pure, map_pure, Execution.charge, Nat.add_zero,
      show instructionCycles (Instruction.base clRet) = 1 from rfl]
    rw [show climbCycles idx depth - 1 + 1 = climbCycles idx depth by omega]
  refine ⟨sf, hsf_pc, ?_, by rw [hsf_reg, hse_x20], by rw [hsf_reg, hse_x25], ?_, ?_, hsim_all⟩
  · rw [readDigest_congr sf se _ (fun _ _ => by simp only [MachineState.getMem, hsf_mem])]
    exact hse_rd
  · intro reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29
    rw [hsf_reg, hse_reg reg h5 h6 h7 h10 h11 h12 h13 h20 h25 h29]
  · intro w hw
    have h1 : sf.getMem w = se.getMem w := by simp only [MachineState.getMem, hsf_mem]
    rw [h1, hse_mem w hw]

/-! ## 3. Bottom Verification Predicate and Single Iteration (`871..903`) -/

/-- Bottom record verification condition for the `k`-th queried position (`pos < 2^24`). -/
def bottomRecordOk (compress : Compression) (s : MachineState) (caps : Fin 16 → Digest)
    (idxA valA proofA k : Nat) : Prop :=
  let pos := (readWord64 s (idxA + 8 * k)).toNat
  let brec := readBottomRecord s (proofA + 672 * k)
  let leaf := leafPure compress 8 brec.1 (fun b => readDigest s (valA + 256 * k + 32 * b)) 0
  ∃ hlt : pos / 2 ^ 20 < 16,
    climbPath compress leaf pos brec.2 = caps ⟨pos / 2 ^ 20, hlt⟩

def bottomIterSteps (pos : Nat) : Nat :=
  11 + leafStepCount + 5 + climbSteps pos 20 + 2 + 12 + 3

def bottomIterCycles (pos : Nat) : Nat :=
  11 + leafCycleCount + 5 + climbCycles pos 20 + 2 + 12 + 3

theorem bottomIterSteps_le (pos : Nat) : bottomIterSteps pos ≤ 760 := by
  have hcl : ∀ d p, climbSteps p d ≤ 29 * d + 1 := by
    intro d; induction d with
    | zero => intro p; unfold climbSteps; omega
    | succ d' ih =>
      intro p; unfold climbSteps climbLevelSteps
      have := ih (p / 2); split <;> omega
  have h20 := hcl 20 pos
  unfold bottomIterSteps leafStepCount; omega

theorem bottomIterCycles_le (pos : Nat) : bottomIterCycles pos ≤ 1000 := by
  have hcl : ∀ d p, climbCycles p d ≤ 36 * d + 1 := by
    intro d; induction d with
    | zero => intro p; unfold climbCycles; omega
    | succ d' ih =>
      intro p; unfold climbCycles climbLevelCycles COMPRESSION_CYCLES
      have := ih (p / 2); split <;> omega
  have h20 := hcl 20 pos
  unfold bottomIterCycles leafCycleCount COMPRESSION_CYCLES; omega

theorem execute_check_bottom_iter {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (s : MachineState) (fuel : Nat) (caps : Fin 16 → Digest)
    (idxPtr valPtr proofPtr rem : Nat)
    (hremPos : 0 < rem) (hremLt : rem < 2 ^ 64)
    (hidxA : idxPtr % 8 = 0) (hidxB : idxPtr + 8 ≤ MEMORY_BYTES)
    (hidxHi : scratchCompress + 64 ≤ idxPtr)
    (hvalA : valPtr % 8 = 0) (hvalB : valPtr + 256 ≤ MEMORY_BYTES)
    (hvalHi : scratchCompress + 64 ≤ valPtr)
    (hprA : proofPtr % 8 = 0) (hprB : proofPtr + 672 ≤ MEMORY_BYTES)
    (hprHi : scratchCompress + 64 ≤ proofPtr)
    (hposLt : (readWord64 s idxPtr).toNat < 2 ^ 24)
    (hcaps : ∀ c : Fin 16, readDigest s (scratchY0 + 32 * c.val) = caps c)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 871))
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 idxPtr)
    (hx8  : s.getReg .x8  = BitVec.ofNat 64 valPtr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 proofPtr)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 rem)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress) :
    (climbPath compress
        (leafPure compress 8 (readBottomRecord s proofPtr).1
          (fun b => readDigest s (valPtr + 32 * b)) 0)
        (readWord64 s idxPtr).toNat (readBottomRecord s proofPtr).2 ≠
      caps ⟨(readWord64 s idxPtr).toNat / 2 ^ 20, by omega⟩ →
      ∃ s' cy, cy ≤ bottomIterCycles (readWord64 s idxPtr).toNat + 15 ∧
        simulateQ impl (execute (submission.image .check)
          (bottomIterSteps (readWord64 s idxPtr).toNat + 15 + fuel) s false) =
          pure ⟨.failure, s', cy, 28⟩) ∧
    (climbPath compress
        (leafPure compress 8 (readBottomRecord s proofPtr).1
          (fun b => readDigest s (valPtr + 32 * b)) 0)
        (readWord64 s idxPtr).toNat (readBottomRecord s proofPtr).2 =
      caps ⟨(readWord64 s idxPtr).toNat / 2 ^ 20, by omega⟩ →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if rem = 1 then 904 else 871)) ∧
        s'.getReg .x24 = BitVec.ofNat 64 (idxPtr + 8) ∧
        s'.getReg .x8  = BitVec.ofNat 64 (valPtr + 256) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (proofPtr + 672) ∧
        s'.getReg .x27 = BitVec.ofNat 64 (rem - 1) ∧
        s'.getReg .x21 = BitVec.ofNat 64 scratchCompress ∧
        (∀ c : Fin 16, readDigest s' (scratchY0 + 32 * c.val) = caps c) ∧
        (∀ w : Word, scratchCompress + 64 ≤ w.toNat → s'.getMem w = s.getMem w) ∧
        simulateQ impl (execute (submission.image .check)
          (bottomIterSteps (readWord64 s idxPtr).toNat) s false) =
          pure ⟨.unfinished, s', bottomIterCycles (readWord64 s idxPtr).toNat, 28⟩) := by
  obtain ⟨pos, hpos_eq⟩ : ∃ p, p = (readWord64 s idxPtr).toNat := ⟨_, rfl⟩
  obtain ⟨brec, hbrec_eq⟩ : ∃ b, b = readBottomRecord s proofPtr := ⟨_, rfl⟩
  obtain ⟨leaf, hleaf_eq⟩ : ∃ l, l = leafPure compress 8 brec.1
      (fun b => readDigest s (valPtr + 32 * b)) 0 := ⟨_, rfl⟩
  rw [← hpos_eq] at hposLt
  simp only [← hpos_eq, ← hbrec_eq, ← hleaf_eq]
  let capIdx : Fin 16 := ⟨pos / 2 ^ 20, by omega⟩
  -- 871: LD x20 x24 0
  have hf871 := check_fetch_of_chunk hasSlice_chunkBottom 0 (.LD .x20 .x24 0#12) s
    (by decide) (by decide) hpc
  have hv871 : memoryArgumentsValid s (.LD .x20 .x24 0#12) = true := by
    change accessValid (s.getReg .x24 + signExtend12 0#12) 8 = true
    have hlt : idxPtr < 2 ^ 64 := by unfold MEMORY_BYTES at hidxB; omega
    rw [hx24, signExtend12_ofNat_lt 0 (by omega), add_ofNat_eq, Nat.add_zero]
    exact accessValid_eight _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hidxA)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hidxB)
  have h871 := execute_step_base _ s false (.LD .x20 .x24 0#12) hf871 rfl hv871
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = execInstrBr s (.LD .x20 .x24 0#12) := ⟨_, rfl⟩
  rw [← hs1_def] at h871
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 872) := by
    rw [hs1_def]; simp only [execInstrBr, setPC_pc', hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by
    rw [hs1_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x20 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have hs1_x20 : s1.getReg .x20 = BitVec.ofNat 64 pos := by
    rw [hs1_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hx24, signExtend12_ofNat_lt 0 (by omega),
      add_ofNat_eq, Nat.add_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pos < 2 ^ 64 by omega), hpos_eq]
  -- 872..879: copyDigest x25 x21 0 0 (salt -> scratchCompress)
  have hprDisj : scratchCompress + 64 ≤ proofPtr := hprHi
  rcases execute_copyDigest_post (submission.image .check) 872 .x25 .x21 0 0
    proofPtr scratchCompress s1
    (check_slice_of_chunk hasSlice_chunkBottom 1 (by decide) (by decide)) hs1_pc
    (by rw [hs1_reg .x25 (by decide), hx25]) (by rw [hs1_reg .x21 (by decide), hx21])
    (by decide) (by decide) (by decide) (by decide) (by omega) (by unfold scratchCompress; omega)
    (by decide) (by decide) (by omega) (by unfold scratchCompress MEMORY_BYTES; omega)
    (by right; left; omega) with
    ⟨s2, hs2_pc, hs2_rd, hs2_reg, hs2_mem, hs2_ex⟩
  -- 880: ADDI x25 x25 32; 881: JAL x1 -> 912 (leaf, ret = 882)
  have hf880 := check_fetch_of_chunk hasSlice_chunkBottom 9 (.ADDI .x25 .x25 0x20#12) s2
    (by decide) (by decide) hs2_pc
  have h880 := execute_step_base _ s2 false (.ADDI .x25 .x25 0x20#12) hf880 rfl rfl
  obtain ⟨s2a, hs2a_def⟩ : ∃ s2a, s2a = execInstrBr s2 (.ADDI .x25 .x25 0x20#12) := ⟨_, rfl⟩
  rw [← hs2a_def] at h880
  have hs2a_pc : s2a.pc = BitVec.ofNat 64 (0x1000 + 4 * 881) := by
    rw [hs2a_def]; simp only [execInstrBr, setPC_pc', hs2_pc, pc_add_four]
  have hs2a_mem : s2a.mem = s2.mem := by
    rw [hs2a_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem']
  have hs2a_reg : ∀ r : Reg, r ≠ .x25 → s2a.getReg r = s2.getReg r := fun r hr => by
    rw [hs2a_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have hs2a_x25 : s2a.getReg .x25 = BitVec.ofNat 64 (proofPtr + 32) := by
    rw [hs2a_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hs2_reg .x25 (by decide),
      hs1_reg .x25 (by decide), hx25, signExtend12_ofNat_lt 0x20 (by omega), add_ofNat_eq]
  have hf881 := check_fetch_of_chunk hasSlice_chunkBottom 10 (.JAL .x1 0x7c#21) s2a
    (by decide) (by decide) hs2a_pc
  have h881 := execute_step_base _ s2a false (.JAL .x1 0x7c#21) hf881 rfl rfl
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = execInstrBr s2a (.JAL .x1 0x7c#21) := ⟨_, rfl⟩
  rw [← hs3_def] at h881
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 912) := by
    rw [hs3_def]; simp only [execInstrBr, setPC_pc', hs2a_pc]; decide
  have hs3_x1 : s3.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 882) := by
    rw [hs3_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hs2a_pc, pc_add_four]
  have hs3_mem : s3.mem = s2.mem := by
    rw [hs3_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem', hs2a_mem]
  have hs3_reg : ∀ r : Reg, r ≠ .x1 → s3.getReg r = s2a.getReg r := fun r hr => by
    rw [hs3_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have h11 : execute (submission.image .check) 11 s false = pure ⟨.unfinished, s3, 11, 0⟩ := by
    have h9 := exec_comp_pure 1 8 s s1 s2 .unfinished 1 8 h871 hs2_ex
    have h10 := exec_comp_pure 9 1 s s2 s2a .unfinished 9 1 h9 h880
    exact exec_comp_pure 10 1 s s2a s3 .unfinished 10 1 h10 h881
  -- 912: leaf subroutine (leafStepCount, leafCycleCount, 8 calls)
  have hvalDisj : valPtr + 256 ≤ scratchCompress ∨ scratchCompress + 64 ≤ valPtr :=
    Or.inr hvalHi
  rcases sim_execute_leafSubroutine impl compress hcomp (submission.image .check) 912 valPtr 882 s3
    check_hasLeafSub hs3_pc hs3_x1 (by decide)
    (by rw [hs3_reg .x21 (by decide), hs2a_reg .x21 (by decide), hs2_reg .x21 (by decide),
            hs1_reg .x21 (by decide), hx21])
    (by rw [hs3_reg .x8 (by decide), hs2a_reg .x8 (by decide), hs2_reg .x8 (by decide),
            hs1_reg .x8 (by decide), hx8])
    hvalA hvalB hvalDisj with ⟨s4, hs4_post, hs4_ex⟩
  have hs3_salt : readDigest s3 scratchCompress = brec.1 := by
    rw [readDigest_congr s3 s2 _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem])]
    have h := hs2_rd; simp only [Nat.add_zero] at h
    rw [h, readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem]), hbrec_eq]; rfl
  have hs3_blocks : ∀ b < 8, readDigest s3 (valPtr + 32 * b) = readDigest s (valPtr + 32 * b) := by
    intro b hb
    rw [readDigest_congr s3 s2 _ (fun _ _ => by simp only [MachineState.getMem, hs3_mem])]
    have hpres : readDigest s2 (valPtr + 32 * b) = readDigest s1 (valPtr + 32 * b) :=
      readDigest_congr s2 s1 _ (fun j hj => hs2_mem _ (by
        right
        have hlt : valPtr + 32 * b + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at hvalB; omega
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.add_zero]
        omega))
    rw [hpres, readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem])]
  have hs4_leaf : readDigest s4 scratchCompress = leaf := by
    rw [hs4_post.digest_eq, hs3_salt, hleaf_eq]
    have hcongr : ∀ n acc f g st, (∀ i, st ≤ i → i < st + n → f i = g i) →
        leafPure compress n acc f st = leafPure compress n acc g st := by
      intro n; induction n with
      | zero => intro _ _ _ _ _; rfl
      | succ n' ih =>
        intro acc f g st hfg
        simp only [leafPure, hfg st (le_refl _) (by omega)]
        exact ih _ f g (st + 1) (fun i hi1 hi2 => hfg i (by omega) (by omega))
    exact hcongr 8 brec.1 _ _ 0 (fun i _ hi => hs3_blocks i hi)
  -- 882..886: li x29 20; BEQ x29 x0 +8 (not taken); JAL x1 -> 1299 (climb-proof, ret = 887)
  let li20 : List Instr := [.ADDI .x29 .x0 0#12, .SLLI .x29 .x29 0xb#6, .ADDI .x29 .x29 0x14#12]
  have h882 := execute_linear_block _ 882 li20 s4 false
    (check_slice_of_chunk hasSlice_chunkBottom 11 (by decide) (by decide)) hs4_post.pc_eq
    (by intro i hi; simp only [li20, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl)
    (by intro j hj; simp only [li20, List.length_cons, List.length_nil] at hj
        interval_cases j <;> rfl)
  obtain ⟨s4a, hs4a_def⟩ : ∃ s4a, s4a = li20.foldl execInstrBr s4 := ⟨_, rfl⟩
  rw [show li20.length = 3 from rfl, ← hs4a_def] at h882
  have hs4a_pc : s4a.pc = BitVec.ofNat 64 (0x1000 + 4 * 885) := by
    simp only [hs4a_def, li20, List.foldl, execInstrBr, setPC_pc', hs4_post.pc_eq, pc_add_four]
  have hs4a_mem : s4a.mem = s4.mem := by
    simp only [hs4a_def, li20, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs4a_x29 : s4a.getReg .x29 = BitVec.ofNat 64 20 := by
    simp only [hs4a_def, li20, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have hs4a_reg : ∀ r : Reg, r ≠ .x29 → s4a.getReg r = s4.getReg r := fun r hr => by
    simp only [hs4a_def, li20, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, hr, not_false_eq_true]
  -- 885: BEQ x29 x0 +8 (false since 20 ≠ 0)
  have hf885 := check_fetch_of_chunk hasSlice_chunkBottom 14 (.BEQ .x29 .x0 8#13) s4a
    (by decide) (by decide) hs4a_pc
  have h885 := execute_step_base _ s4a false (.BEQ .x29 .x0 8#13) hf885 rfl rfl
  obtain ⟨s4b, hs4b_def⟩ : ∃ s4b, s4b = execInstrBr s4a (.BEQ .x29 .x0 8#13) := ⟨_, rfl⟩
  rw [← hs4b_def] at h885
  have hbeq20 : (s4a.getReg .x29 == s4a.getReg .x0) = false := by
    rw [hs4a_x29, getReg_x0']; rfl
  have hs4b_pc : s4b.pc = BitVec.ofNat 64 (0x1000 + 4 * 886) := by
    rw [hs4b_def, execBr_BEQ_pc_f s4a .x29 .x0 8#13 hbeq20, hs4a_pc]; decide
  have hs4b_mem : s4b.mem = s4.mem := by rw [hs4b_def, execBr_BEQ_mem, hs4a_mem]
  have hs4b_reg : ∀ r : Reg, s4b.getReg r = s4a.getReg r := fun r => by
    rw [hs4b_def, execBr_BEQ_reg]
  -- 886: JAL x1 -> 1299 (climb-proof, ret = 887)
  have hf886 := check_fetch_of_chunk hasSlice_chunkBottom 15 (.JAL .x1 0x674#21) s4b
    (by decide) (by decide) hs4b_pc
  have h886 := execute_step_base _ s4b false (.JAL .x1 0x674#21) hf886 rfl rfl
  obtain ⟨s4c, hs4c_def⟩ : ∃ s4c, s4c = execInstrBr s4b (.JAL .x1 0x674#21) := ⟨_, rfl⟩
  rw [← hs4c_def] at h886
  have hs4c_pc : s4c.pc = BitVec.ofNat 64 (0x1000 + 4 * 1299) := by
    rw [hs4c_def]; simp only [execInstrBr, setPC_pc', hs4b_pc]; decide
  have hs4c_x1 : s4c.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 887) := by
    rw [hs4c_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hs4b_pc, pc_add_four]
  have hs4c_mem : s4c.mem = s4.mem := by
    rw [hs4c_def]; simp only [execInstrBr]; rw [setPC_mem', setReg_mem', hs4b_mem]
  have hs4c_reg : ∀ r : Reg, r ≠ .x1 → s4c.getReg r = s4a.getReg r := fun r hr => by
    rw [hs4c_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr, hs4b_reg]
  have h5 : execute (submission.image .check) 5 s4 false = pure ⟨.unfinished, s4c, 5, 0⟩ := by
    have h4a := exec_comp_pure 3 1 s4 s4a s4b .unfinished 3 1 h882 h885
    exact exec_comp_pure 4 1 s4 s4b s4c .unfinished 4 1 h4a h886
  -- 1299: climb-proof (20 levels, 20 calls, preserves x20 = pos / 2^20!)
  have hs4_reg_hi : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x10 → r ≠ .x11 →
      r ≠ .x12 → r ≠ .x13 → r ≠ .x28 → s4.getReg r = s3.getReg r :=
    hs4_post.reg_pres
  rcases sim_execute_climb_x20 impl compress hcomp scratchCompress (proofPtr + 32) pos 20 887 s4c
    (by decide) (by decide) (by omega)
    (by unfold scratchCompress; decide) (by unfold scratchCompress MEMORY_BYTES; omega)
    (by omega) (by omega) (by right; omega)
    hs4c_pc hs4c_x1 (by decide)
    (by rw [hs4c_reg .x20 (by decide), hs4a_reg .x20 (by decide),
            hs4_reg_hi .x20 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide),
            hs3_reg .x20 (by decide), hs2a_reg .x20 (by decide),
            hs2_reg .x20 (by decide), hs1_x20])
    (by rw [hs4c_reg .x21 (by decide), hs4a_reg .x21 (by decide),
            hs4_reg_hi .x21 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide),
            hs3_reg .x21 (by decide), hs2a_reg .x21 (by decide),
            hs2_reg .x21 (by decide), hs1_reg .x21 (by decide), hx21])
    (by rw [hs4c_reg .x25 (by decide), hs4a_reg .x25 (by decide),
            hs4_reg_hi .x25 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide),
            hs3_reg .x25 (by decide), hs2a_x25])
    (by rw [hs4c_reg .x29 (by decide), hs4a_x29]) with
    ⟨s5, hs5_pc, hs5_rd, hs5_x20, hs5_x25, hs5_reg, hs5_mem, hs5_ex⟩
  -- Memory above scratchCompress + 64 is untouched from s to s5!
  have hs5_mem_hi : ∀ w : Word, scratchCompress + 64 ≤ w.toNat → s5.getMem w = s.getMem w := by
    intro w hw
    have h1 : s5.getMem w = s4c.getMem w := hs5_mem w (by right; exact hw)
    have h2 : s4c.getMem w = s4.getMem w := by simp only [MachineState.getMem, hs4c_mem]
    have h3 : s4.getMem w = s3.getMem w := hs4_post.mem_pres w (by right; exact hw)
    have h4 : s3.getMem w = s2.getMem w := by simp only [MachineState.getMem, hs3_mem]
    have h5 : s2.getMem w = s1.getMem w := hs2_mem w (by right; simp only [Nat.add_zero]; omega)
    have h6 : s1.getMem w = s.getMem w := by simp only [MachineState.getMem, hs1_mem]
    rw [h1, h2, h3, h4, h5, h6]
  have hs4c_leaf : readDigest s4c scratchCompress = leaf := by
    rw [readDigest_congr s4c s4 _ (fun _ _ => by simp only [MachineState.getMem, hs4c_mem])]
    exact hs4_leaf
  have hs4c_sibs : (List.range 20).map (fun d => readDigest s4c (proofPtr + 32 + 32 * d)) = brec.2 := by
    rw [hbrec_eq]; unfold readBottomRecord vcrBottomDepth
    dsimp only
    apply List.map_congr_left
    intro d hd; rw [List.mem_range] at hd
    apply readDigest_congr
    intro j hj
    let w : Word := BitVec.ofNat 64 (proofPtr + 32 + 32 * d + 8 * j)
    have hlt : proofPtr + 32 + 32 * d + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at hprB; omega
    have hwn : w.toNat = proofPtr + 32 + 32 * d + 8 * j := by
      simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hhi : scratchCompress + 64 ≤ w.toNat := by rw [hwn]; omega
    have h2 : s4c.getMem w = s4.getMem w := by simp only [MachineState.getMem, hs4c_mem]
    have h3 : s4.getMem w = s3.getMem w := hs4_post.mem_pres w (by right; exact hhi)
    have h4 : s3.getMem w = s2.getMem w := by simp only [MachineState.getMem, hs3_mem]
    have h5 : s2.getMem w = s1.getMem w := hs2_mem w (by right; simp only [Nat.add_zero]; omega)
    have h6 : s1.getMem w = s.getMem w := by simp only [MachineState.getMem, hs1_mem]
    exact h2.trans (h3.trans (h4.trans (h5.trans h6)))
  have hs5_climbed : readDigest s5 scratchCompress = climbPath compress leaf pos brec.2 := by
    rw [hs5_rd, hs4c_leaf, hs4c_sibs]
  -- 887..888: SLLI x6 x20 5; ADDI x22 x6 0x200 (x22 = scratchY0 + 32 * (pos / 2^20))
  let capAddr2 : List Instr := [.SLLI .x6 .x20 5#6, .ADDI .x22 .x6 0x200#12]
  have h887 := execute_linear_block _ 887 capAddr2 s5 false
    (check_slice_of_chunk hasSlice_chunkBottom 16 (by decide) (by decide)) hs5_pc
    (by intro i hi; simp only [capAddr2, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl)
    (by intro j hj; simp only [capAddr2, List.length_cons, List.length_nil] at hj
        interval_cases j <;> rfl)
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = capAddr2.foldl execInstrBr s5 := ⟨_, rfl⟩
  rw [show capAddr2.length = 2 from rfl, ← hs6_def] at h887
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 889) := by
    simp only [hs6_def, capAddr2, List.foldl, execInstrBr, setPC_pc', hs5_pc, pc_add_four]
  have hs6_mem : s6.mem = s5.mem := by
    simp only [hs6_def, capAddr2, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs6_reg : ∀ r : Reg, r ≠ .x6 → r ≠ .x22 → s6.getReg r = s5.getReg r := fun r h6 h22 => by
    simp only [hs6_def, capAddr2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
      ne_eq, h6, h22, not_false_eq_true]
  have hs6_x22 : s6.getReg .x22 = BitVec.ofNat 64 (scratchY0 + 32 * capIdx.val) := by
    simp only [hs6_def, capAddr2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
      ne_eq, reduceCtorEq, not_false_eq_true, hs5_x20]
    have hshl : (BitVec.ofNat 64 (pos / 2 ^ 20)) <<< (5#6 : BitVec 6).toNat =
        BitVec.ofNat 64 (32 * (pos / 2 ^ 20)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show pos / 2 ^ 20 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 32 * (pos / 2 ^ 20) < 2 ^ 64 by omega),
        show (5#6 : BitVec 6).toNat = 5 from rfl, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hshl, signExtend12_ofNat_lt 0x200 (by omega), add_ofNat_eq,
        show 32 * (pos / 2 ^ 20) + 0x200 = scratchY0 + 32 * (pos / 2 ^ 20) by unfold scratchY0; omega]
  have hs6_x21 : s6.getReg .x21 = BitVec.ofNat 64 scratchCompress := by
    rw [hs6_reg .x21 (by decide) (by decide),
        hs5_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        hs4c_reg .x21 (by decide), hs4a_reg .x21 (by decide),
        hs4_reg_hi .x21 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide),
        hs3_reg .x21 (by decide), hs2a_reg .x21 (by decide),
        hs2_reg .x21 (by decide), hs1_reg .x21 (by decide), hx21]
  have hs6_climbed : readDigest s6 scratchCompress = climbPath compress leaf pos brec.2 := by
    rw [readDigest_congr s6 s5 _ (fun _ _ => by simp only [MachineState.getMem, hs6_mem])]
    exact hs5_climbed
  have hs6_caps : ∀ c : Fin 16, readDigest s6 (scratchY0 + 32 * c.val) = caps c := by
    intro c
    have hpres : readDigest s6 (scratchY0 + 32 * c.val) = readDigest s (scratchY0 + 32 * c.val) := by
      apply readDigest_congr; intro j hj
      let w : Word := BitVec.ofNat 64 (scratchY0 + 32 * c.val + 8 * j)
      have hlt : scratchY0 + 32 * c.val + 8 * j < 2 ^ 64 := by unfold scratchY0; omega
      have hwn : w.toNat = scratchY0 + 32 * c.val + 8 * j := by
        simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have h1 : s6.getMem w = s5.getMem w := by simp only [MachineState.getMem, hs6_mem]
      rw [h1, hs5_mem_hi w (by rw [hwn]; unfold scratchCompress scratchY0; omega)]
    exact hpres.trans (hcaps c)
  -- Compose execution 871..889 (28 oracle calls)
  have hsim6 : simulateQ impl (execute (submission.image .check)
      (11 + leafStepCount + 5 + climbSteps pos 20 + 2) s false) =
      pure ⟨.unfinished, s6, 11 + leafCycleCount + 5 + climbCycles pos 20 + 2, 28⟩ := by
    have h11s : simulateQ impl (execute (submission.image .check) 11 s false) =
        pure ⟨.unfinished, s3, 11, 0⟩ := by rw [h11]; simp only [simulateQ_pure]
    have ha : simulateQ impl (execute (submission.image .check) (11 + leafStepCount) s false) =
        pure ⟨.unfinished, s4, 11 + leafCycleCount, 8⟩ := by
      rw [sim_execute_compose impl _ _ _ _ _ _ _ h11s, hs4_ex]
      simp only [map_pure, Execution.charge, Nat.zero_add]
    have hb : simulateQ impl (execute (submission.image .check) (11 + leafStepCount + 5) s false) =
        pure ⟨.unfinished, s4c, 11 + leafCycleCount + 5, 8⟩ := by
      rw [sim_execute_compose impl _ _ _ _ _ _ _ ha, h5]
      simp only [simulateQ_pure, map_pure, Execution.charge, Nat.add_zero]
    have hc : simulateQ impl (execute (submission.image .check)
        (11 + leafStepCount + 5 + climbSteps pos 20) s false) =
        pure ⟨.unfinished, s5, 11 + leafCycleCount + 5 + climbCycles pos 20, 28⟩ := by
      rw [sim_execute_compose impl _ _ _ _ _ _ _ hb, hs5_ex]
      simp only [map_pure, Execution.charge]
    rw [sim_execute_compose impl _ _ _ _ _ _ _ hc, h887]
    simp only [simulateQ_pure, map_pure, Execution.charge, Nat.add_zero]
  -- 889..900: cmpDigestOrReject x21 x22 0 0
  let imms : Fin 4 → BitVec 13 := ![0x40#13, 0x34#13, 0x28#13, 0x1c#13]
  have hcmp_sl : HasSlice (submission.image .check) 889 (cmpDigestInstrs .x21 .x22 0 0 imms) :=
    check_slice_of_chunk hasSlice_chunkBottom 18 (by decide) (by decide)
  constructor
  · -- Mismatch → reject!
    intro hne
    have hcmp := execute_check_cmpDigest 889 .x21 .x22 0 0
      scratchCompress (scratchY0 + 32 * capIdx.val) imms s6 fuel hcmp_sl
      hs6_pc hs6_x21 hs6_x22 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by unfold scratchCompress; decide)
      (by unfold scratchY0; omega) (by decide) (by decide)
      (by unfold scratchCompress MEMORY_BYTES; omega)
      (by unfold scratchY0 MEMORY_BYTES; omega)
      (by intro k; fin_cases k <;> decide)
    have hne_rd : readDigest s6 (scratchCompress + 0) ≠
        readDigest s6 (scratchY0 + 32 * capIdx.val + 0) := by
      rw [Nat.add_zero, Nat.add_zero, hs6_climbed, hs6_caps capIdx]; exact hne
    rcases hcmp.2 hne_rd with ⟨s7, cy7, hcy7, hex7⟩
    have hsim7 : simulateQ impl (execute (submission.image .check) (15 + fuel) s6 false) =
        pure ⟨.failure, s7, cy7, 0⟩ := by rw [hex7]; simp only [simulateQ_pure]
    have htot := sim_execute_compose_fail impl _ _ (15 + fuel) s s6 s7 _ cy7 28 0 hsim6 hsim7
    have htot2 := sim_execute_done_add impl _ _ 15 s s7 .failure _ _ (by decide) htot
    have hfeq : 11 + leafStepCount + 5 + climbSteps pos 20 + 2 + (15 + fuel) + 15 =
        bottomIterSteps pos + 15 + fuel := by unfold bottomIterSteps; omega
    rw [hfeq] at htot2
    refine ⟨s7, _, ?_, htot2⟩
    unfold bottomIterCycles; omega
  · -- Match → 901..903 loop epilogue!
    intro heq
    have hcmp := execute_check_cmpDigest 889 .x21 .x22 0 0
      scratchCompress (scratchY0 + 32 * capIdx.val) imms s6 0 hcmp_sl
      hs6_pc hs6_x21 hs6_x22 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by unfold scratchCompress; decide)
      (by unfold scratchY0; omega) (by decide) (by decide)
      (by unfold scratchCompress MEMORY_BYTES; omega)
      (by unfold scratchY0 MEMORY_BYTES; omega)
      (by intro k; fin_cases k <;> decide)
    have heq_rd : readDigest s6 (scratchCompress + 0) =
        readDigest s6 (scratchY0 + 32 * capIdx.val + 0) := by
      rw [Nat.add_zero, Nat.add_zero, hs6_climbed, hs6_caps capIdx]; exact heq
    rcases hcmp.1 heq_rd with ⟨s7, hs7_pc, hs7_mem, hs7_reg, hs7_ex⟩
    -- 901..902: ADDI x24 x24 8; ADDI x27 x27 -1
    let step2 : List Instr := [.ADDI .x24 .x24 8#12, .ADDI .x27 .x27 0xfff#12]
    have h901 := execute_linear_block _ 901 step2 s7 false
      (check_slice_of_chunk hasSlice_chunkBottom 30 (by decide) (by decide)) hs7_pc
      (by intro i hi; simp only [step2, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> rfl)
      (by intro j hj; simp only [step2, List.length_cons, List.length_nil] at hj
          interval_cases j <;> rfl)
    obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = step2.foldl execInstrBr s7 := ⟨_, rfl⟩
    rw [show step2.length = 2 from rfl, ← hs8_def] at h901
    have hs8_pc : s8.pc = BitVec.ofNat 64 (0x1000 + 4 * 903) := by
      simp only [hs8_def, step2, List.foldl, execInstrBr, setPC_pc', hs7_pc, pc_add_four]
    have hs8_mem : s8.mem = s5.mem := by
      simp only [hs8_def, step2, List.foldl, execInstrBr, setPC_mem', setReg_mem', hs7_mem, hs6_mem]
    have hs7_x24 : s7.getReg .x24 = BitVec.ofNat 64 idxPtr := by
      rw [hs7_reg .x24 (by decide) (by decide), hs6_reg .x24 (by decide) (by decide),
          hs5_reg .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4c_reg .x24 (by decide), hs4a_reg .x24 (by decide),
          hs4_reg_hi .x24 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide),
          hs3_reg .x24 (by decide), hs2a_reg .x24 (by decide),
          hs2_reg .x24 (by decide), hs1_reg .x24 (by decide), hx24]
    have hs7_x27 : s7.getReg .x27 = BitVec.ofNat 64 rem := by
      rw [hs7_reg .x27 (by decide) (by decide), hs6_reg .x27 (by decide) (by decide),
          hs5_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4c_reg .x27 (by decide), hs4a_reg .x27 (by decide),
          hs4_reg_hi .x27 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide),
          hs3_reg .x27 (by decide), hs2a_reg .x27 (by decide),
          hs2_reg .x27 (by decide), hs1_reg .x27 (by decide), hx27]
    have hs8_x24 : s8.getReg .x24 = BitVec.ofNat 64 (idxPtr + 8) := by
      simp only [hs8_def, step2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs7_x24,
        signExtend12_ofNat_lt 8 (by omega), add_ofNat_eq]
    have hs8_x27 : s8.getReg .x27 = BitVec.ofNat 64 (rem - 1) := by
      have hneg1 : signExtend12 0xfff#12 = (-1#64 : Word) := by decide
      simp only [hs8_def, step2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq',
        getReg_setReg_ne', ne_eq, reduceCtorEq, not_false_eq_true, hs7_x27, hneg1]
      rw [← sub_eq_add_neg, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hremLt, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (show rem - 1 < 2 ^ 64 by omega)]
      omega
    have hs8_reg_other : ∀ r : Reg, r ≠ .x24 → r ≠ .x27 → s8.getReg r = s7.getReg r := fun r h24 h27 => by
      simp only [hs8_def, step2, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne',
        ne_eq, h24, h27, not_false_eq_true]
    -- 903: BNE x27 x0 0x1f80#13 (-128 -> 871 if rem ≠ 1 else 904)
    have hf903 := check_fetch_of_chunk hasSlice_chunkBottom 32 (.BNE .x27 .x0 0x1f80#13) s8
      (by decide) (by decide) hs8_pc
    have h903 := execute_step_base _ s8 false (.BNE .x27 .x0 0x1f80#13) hf903 rfl rfl
    obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = execInstrBr s8 (.BNE .x27 .x0 0x1f80#13) := ⟨_, rfl⟩
    rw [← hs9_def] at h903
    have hs9_mem : s9.mem = s5.mem := by rw [hs9_def, execBr_BNE_mem, hs8_mem]
    have hs9_reg : ∀ r : Reg, s9.getReg r = s8.getReg r := fun r => by rw [hs9_def, execBr_BNE_reg]
    have hs9_pc : s9.pc = BitVec.ofNat 64 (0x1000 + 4 * (if rem = 1 then 904 else 871)) := by
      by_cases hr1 : rem = 1
      · have hbne : (s8.getReg .x27 != s8.getReg .x0) = false := by
          rw [hs8_x27, hr1, getReg_x0']; rfl
        simp only [hr1, ↓reduceIte]
        rw [hs9_def, execBr_BNE_pc_f s8 .x27 .x0 0x1f80#13 hbne, hs8_pc]; decide
      · have hbne : (s8.getReg .x27 != s8.getReg .x0) = true := by
          rw [hs8_x27, getReg_x0']; apply bne_iff_ne.mpr; intro heq
          have h := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rem - 1 < 2 ^ 64 by omega),
            Nat.zero_mod] at h
          omega
        simp only [hr1, ↓reduceIte]
        rw [hs9_def, execBr_BNE_pc_t s8 .x27 .x0 0x1f80#13 hbne, hs8_pc]; decide
    have htail15 : execute (submission.image .check) 15 s6 false = pure ⟨.unfinished, s9, 15, 0⟩ := by
      have h14 := exec_comp_pure 12 2 s6 s7 s8 .unfinished 12 2 hs7_ex h901
      exact exec_comp_pure 14 1 s6 s8 s9 .unfinished 14 1 h14 h903
    have hsim_all : simulateQ impl (execute (submission.image .check) (bottomIterSteps pos) s false) =
        pure ⟨.unfinished, s9, bottomIterCycles pos, 28⟩ := by
      unfold bottomIterSteps bottomIterCycles
      rw [show 11 + leafStepCount + 5 + climbSteps pos 20 + 2 + 12 + 3 =
            (11 + leafStepCount + 5 + climbSteps pos 20 + 2) + 15 by omega,
          sim_execute_compose impl _ _ 15 s s6 _ 28 hsim6, htail15]
      simp only [simulateQ_pure, map_pure, Execution.charge, Nat.add_zero]
    refine ⟨s9, hs9_pc, by rw [hs9_reg, hs8_x24], ?_, ?_, by rw [hs9_reg, hs8_x27], ?_, ?_, ?_, hsim_all⟩
    · rw [hs9_reg, hs8_reg_other .x8 (by decide) (by decide), hs7_reg .x8 (by decide) (by decide),
          hs6_reg .x8 (by decide) (by decide),
          hs5_reg .x8 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4c_reg .x8 (by decide), hs4a_reg .x8 (by decide), hs4_post.x8_eq]
    · rw [hs9_reg, hs8_reg_other .x25 (by decide) (by decide), hs7_reg .x25 (by decide) (by decide),
          hs6_reg .x25 (by decide) (by decide), hs5_x25,
          show proofPtr + 32 + 32 * 20 = proofPtr + 672 by omega]
    · rw [hs9_reg, hs8_reg_other .x21 (by decide) (by decide), hs7_reg .x21 (by decide) (by decide),
          hs6_x21]
    · intro c
      rw [readDigest_congr s9 s6 _ (fun _ _ => by simp only [MachineState.getMem, hs9_mem, hs6_mem])]
      exact hs6_caps c
    · intro w hw
      have h1 : s9.getMem w = s5.getMem w := by simp only [MachineState.getMem, hs9_mem]
      rw [h1, hs5_mem_hi w hw]

/-! ## 4. Full Bottom Loop + Accept (`871..909`) -/

set_option maxRecDepth 2048 in
theorem execute_check_bottom_loop {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (caps : Fin 16 → Digest) :
    ∀ (rem idxA valA proofA fuel : Nat) (s : MachineState),
      0 < rem → rem < 2 ^ 64 →
      idxA % 8 = 0 → idxA + 8 * rem ≤ MEMORY_BYTES → scratchCompress + 64 ≤ idxA →
      valA % 8 = 0 → valA + 256 * rem ≤ MEMORY_BYTES → scratchCompress + 64 ≤ valA →
      proofA % 8 = 0 → proofA + 672 * rem ≤ MEMORY_BYTES → scratchCompress + 64 ≤ proofA →
      (∀ k < rem, (readWord64 s (idxA + 8 * k)).toNat < 2 ^ 24) →
      (∀ c : Fin 16, readDigest s (scratchY0 + 32 * c.val) = caps c) →
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 871) →
      s.getReg .x24 = BitVec.ofNat 64 idxA →
      s.getReg .x8  = BitVec.ofNat 64 valA →
      s.getReg .x25 = BitVec.ofNat 64 proofA →
      s.getReg .x27 = BitVec.ofNat 64 rem →
      s.getReg .x21 = BitVec.ofNat 64 scratchCompress →
      ((∀ k < rem, bottomRecordOk compress s caps idxA valA proofA k) →
        ∃ s' cy, cy ≤ 1000 * rem + 3 ∧
          simulateQ impl (execute (submission.image .check) (760 * rem + 3 + fuel) s false) =
            pure ⟨.success, s', cy, 28 * rem⟩) ∧
      ((∃ k < rem, ¬ bottomRecordOk compress s caps idxA valA proofA k) →
        ∃ s' cy oc, cy ≤ 1000 * rem + 15 ∧ oc ≤ 28 * rem ∧
          simulateQ impl (execute (submission.image .check) (760 * rem + 15 + fuel) s false) =
            pure ⟨.failure, s', cy, oc⟩) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ hpos; omega
  | succ rem' ih =>
    intro idxA valA proofA fuel s _ hremLt hidxA hidxB hidxHi hvalA hvalB hvalHi hprA hprB hprHi
      hposAll hcaps hpc hx24 hx8 hx25 hx27 hx21
    have hpos0 : (readWord64 s idxA).toNat < 2 ^ 24 := by
      have h := hposAll 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at h; exact h
    have hidxB0 : idxA + 8 ≤ MEMORY_BYTES := by omega
    have hvalB0 : valA + 256 ≤ MEMORY_BYTES := by omega
    have hprB0  : proofA + 672 ≤ MEMORY_BYTES := by omega
    obtain ⟨pos0, hpos0_eq⟩ : ∃ p, p = (readWord64 s idxA).toNat := ⟨_, rfl⟩
    obtain ⟨rec0, hrec0_eq⟩ : ∃ r, r = readBottomRecord s proofA := ⟨_, rfl⟩
    obtain ⟨leaf0, hleaf0_eq⟩ : ∃ l, l = leafPure compress 8 rec0.1
        (fun b => readDigest s (valA + 32 * b)) 0 := ⟨_, rfl⟩
    have hpos0Lt : pos0 < 2 ^ 24 := hpos0_eq ▸ hpos0
    let capIdx0 : Fin 16 := ⟨pos0 / 2 ^ 20, by omega⟩
    have hst_le := bottomIterSteps_le pos0
    have hcy_le := bottomIterCycles_le pos0
    have hok0_iff : bottomRecordOk compress s caps idxA valA proofA 0 ↔
        climbPath compress leaf0 pos0 rec0.2 = caps capIdx0 := by
      unfold bottomRecordOk
      simp only [Nat.mul_zero, Nat.add_zero, ← hpos0_eq, ← hrec0_eq, ← hleaf0_eq]
      constructor
      · rintro ⟨hlt, heq⟩; exact heq
      · intro heq; exact ⟨by omega, heq⟩
    have hiter := execute_check_bottom_iter impl compress hcomp s
      (760 * rem' + (760 - bottomIterSteps pos0) + fuel) caps idxA valA proofA (rem' + 1)
      (by omega) hremLt hidxA hidxB0 hidxHi hvalA hvalB0 hvalHi hprA hprB0 hprHi
      hpos0 hcaps hpc hx24 hx8 hx25 hx27 hx21
    simp only [← hpos0_eq, ← hrec0_eq, ← hleaf0_eq] at hiter
    constructor
    · -- All records ok → .success!
      intro hall
      have h0eq : climbPath compress leaf0 pos0 rec0.2 = caps capIdx0 :=
        hok0_iff.mp (hall 0 (by omega))
      rcases hiter.2 h0eq with
        ⟨s1, hs1_pc, hs1_x24, hs1_x8, hs1_x25, hs1_x27, hs1_x21, hs1_caps, hs1_mem, hs1_ex⟩
      cases rem' with
      | zero =>
        simp only [↓reduceIte] at hs1_pc
        rcases execute_check_accept s1 (760 - bottomIterSteps pos0 + fuel) hs1_pc with ⟨s2, _, hacc⟩
        have hacc_sim : simulateQ impl (execute (submission.image .check)
            (3 + (760 - bottomIterSteps pos0 + fuel)) s1 false) = pure ⟨.success, s2, 3, 0⟩ := by
          rw [hacc]; simp only [simulateQ_pure]
        have htot := sim_execute_compose impl _ (bottomIterSteps pos0)
          (3 + (760 - bottomIterSteps pos0 + fuel)) s s1 (bottomIterCycles pos0) 28 hs1_ex
        rw [hacc_sim, map_pure] at htot
        simp only [Execution.charge, Nat.add_zero] at htot
        have hfeq : bottomIterSteps pos0 + (3 + (760 - bottomIterSteps pos0 + fuel)) =
            760 * 1 + 3 + fuel := by omega
        rw [hfeq] at htot
        exact ⟨s2, bottomIterCycles pos0 + 3, by omega, htot⟩
      | succ rem'' =>
        have hnot1 : rem'' + 1 + 1 ≠ 1 := by omega
        simp only [hnot1, ↓reduceIte, Nat.add_sub_cancel] at hs1_pc hs1_x27
        have hrw64 : ∀ a, scratchCompress + 64 ≤ a → a + 8 ≤ MEMORY_BYTES →
            readWord64 s1 a = readWord64 s a := by
          intro a hlo haB
          have hlt : a < 2 ^ 64 := by unfold MEMORY_BYTES at haB; omega
          exact hs1_mem _ (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
        have hrd_hi : ∀ a, scratchCompress + 64 ≤ a → a + 32 ≤ MEMORY_BYTES →
            readDigest s1 a = readDigest s a := by
          intro a hlo haB
          apply readDigest_congr; intro j hj
          have hlt : a + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at haB; omega
          exact hs1_mem _ (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
        have hpos_next : ∀ k < rem'' + 1, (readWord64 s1 (idxA + 8 + 8 * k)).toNat < 2 ^ 24 := by
          intro k hk
          rw [hrw64 (idxA + 8 + 8 * k) (by omega) (by omega),
              show idxA + 8 + 8 * k = idxA + 8 * (k + 1) by omega]
          exact hposAll (k + 1) (by omega)
        have hok_next : ∀ k < rem'' + 1,
            bottomRecordOk compress s1 caps (idxA + 8) (valA + 256) (proofA + 672) k := by
          intro k hk
          have hkp := hall (k + 1) (by omega)
          dsimp only [bottomRecordOk] at hkp ⊢
          have h1 : readWord64 s1 (idxA + 8 + 8 * k) = readWord64 s (idxA + 8 * (k + 1)) := by
            rw [hrw64 _ (by omega) (by omega),
                show idxA + 8 + 8 * k = idxA + 8 * (k + 1) by omega]
          have h2 : readBottomRecord s1 (proofA + 672 + 672 * k) =
              readBottomRecord s (proofA + 672 * (k + 1)) := by
            unfold readBottomRecord vcrBottomDepth
            rw [show proofA + 672 + 672 * k = proofA + 672 * (k + 1) by omega]
            refine Prod.ext (hrd_hi _ (by omega) (by omega)) ?_
            dsimp only
            apply List.map_congr_left; intro d hd; rw [List.mem_range] at hd
            exact hrd_hi _ (by omega) (by omega)
          have hcongr : ∀ n acc f g st, (∀ i, st ≤ i → i < st + n → f i = g i) →
              leafPure compress n acc f st = leafPure compress n acc g st := by
            intro n; induction n with
            | zero => intro _ _ _ _ _; rfl
            | succ n' ih' =>
              intro acc f g st hfg
              simp only [leafPure, hfg st (le_refl _) (by omega)]
              exact ih' _ f g (st + 1) (fun i hi1 hi2 => hfg i (by omega) (by omega))
          have h3 : leafPure compress 8 (readBottomRecord s1 (proofA + 672 + 672 * k)).1
              (fun b => readDigest s1 (valA + 256 + 256 * k + 32 * b)) 0 =
              leafPure compress 8 (readBottomRecord s (proofA + 672 * (k + 1))).1
              (fun b => readDigest s (valA + 256 * (k + 1) + 32 * b)) 0 := by
            rw [h2]
            exact hcongr 8 _ _ _ 0 (fun b _ hb => by
              rw [show valA + 256 + 256 * k + 32 * b = valA + 256 * (k + 1) + 32 * b by omega]
              exact hrd_hi _ (by omega) (by omega))
          rw [h3]; simp only [h1, h2]; exact hkp
        rcases (ih (idxA + 8) (valA + 256) (proofA + 672) (760 - bottomIterSteps pos0 + fuel) s1
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          hpos_next hs1_caps hs1_pc hs1_x24 hs1_x8 hs1_x25 hs1_x27 hs1_x21).1 hok_next with
          ⟨s2, cy2, hcy2, hex2⟩
        have htot := sim_execute_compose impl _ (bottomIterSteps pos0)
          (760 * (rem'' + 1) + 3 + (760 - bottomIterSteps pos0 + fuel)) s s1
          (bottomIterCycles pos0) 28 hs1_ex
        rw [hex2, map_pure] at htot
        simp only [Execution.charge] at htot
        have hfeq : bottomIterSteps pos0 + (760 * (rem'' + 1) + 3 + (760 - bottomIterSteps pos0 + fuel)) =
            760 * (rem'' + 1 + 1) + 3 + fuel := by omega
        have hoceq : 28 + 28 * (rem'' + 1) = 28 * (rem'' + 1 + 1) := by omega
        rw [hfeq, hoceq] at htot
        exact ⟨s2, bottomIterCycles pos0 + cy2, by omega, htot⟩
    · -- Some record fails → .failure!
      rintro ⟨kBad, hkBadLt, hkBadNot⟩
      by_cases h0ok : climbPath compress leaf0 pos0 rec0.2 = caps capIdx0
      · -- Record 0 succeeded, so kBad ≥ 1 and rem' ≥ 1!
        have hkPos : 0 < kBad := by
          by_contra hz
          have hk0 : kBad = 0 := by omega
          subst hk0; exact hkBadNot (hok0_iff.mpr h0ok)
        cases rem' with
        | zero => omega
        | succ rem'' =>
          rcases hiter.2 h0ok with
            ⟨s1, hs1_pc, hs1_x24, hs1_x8, hs1_x25, hs1_x27, hs1_x21, hs1_caps, hs1_mem, hs1_ex⟩
          have hnot1 : rem'' + 1 + 1 ≠ 1 := by omega
          simp only [hnot1, ↓reduceIte, Nat.add_sub_cancel] at hs1_pc hs1_x27
          have hrw64 : ∀ a, scratchCompress + 64 ≤ a → a + 8 ≤ MEMORY_BYTES →
              readWord64 s1 a = readWord64 s a := by
            intro a hlo haB
            have hlt : a < 2 ^ 64 := by unfold MEMORY_BYTES at haB; omega
            exact hs1_mem _ (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
          have hrd_hi : ∀ a, scratchCompress + 64 ≤ a → a + 32 ≤ MEMORY_BYTES →
              readDigest s1 a = readDigest s a := by
            intro a hlo haB
            apply readDigest_congr; intro j hj
            have hlt : a + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at haB; omega
            exact hs1_mem _ (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
          have hpos_next : ∀ k < rem'' + 1, (readWord64 s1 (idxA + 8 + 8 * k)).toNat < 2 ^ 24 := by
            intro k hk
            rw [hrw64 (idxA + 8 + 8 * k) (by omega) (by omega),
                show idxA + 8 + 8 * k = idxA + 8 * (k + 1) by omega]
            exact hposAll (k + 1) (by omega)
          have hbad_next : ∃ k < rem'' + 1,
              ¬ bottomRecordOk compress s1 caps (idxA + 8) (valA + 256) (proofA + 672) k := by
            refine ⟨kBad - 1, by omega, ?_⟩
            intro hok
            apply hkBadNot
            have hkb : (kBad - 1) + 1 = kBad := by omega
            dsimp only [bottomRecordOk] at hok ⊢
            have h1 : readWord64 s1 (idxA + 8 + 8 * (kBad - 1)) = readWord64 s (idxA + 8 * kBad) := by
              rw [hrw64 _ (by omega) (by omega),
                  show idxA + 8 + 8 * (kBad - 1) = idxA + 8 * kBad by omega]
            have h2 : readBottomRecord s1 (proofA + 672 + 672 * (kBad - 1)) =
                readBottomRecord s (proofA + 672 * kBad) := by
              unfold readBottomRecord vcrBottomDepth
              rw [show proofA + 672 + 672 * (kBad - 1) = proofA + 672 * kBad by omega]
              refine Prod.ext (hrd_hi _ (by omega) (by omega)) ?_
              dsimp only
              apply List.map_congr_left; intro d hd; rw [List.mem_range] at hd
              exact hrd_hi _ (by omega) (by omega)
            have hcongr : ∀ n acc f g st, (∀ i, st ≤ i → i < st + n → f i = g i) →
                leafPure compress n acc f st = leafPure compress n acc g st := by
              intro n; induction n with
              | zero => intro _ _ _ _ _; rfl
              | succ n' ih' =>
                intro acc f g st hfg
                simp only [leafPure, hfg st (le_refl _) (by omega)]
                exact ih' _ f g (st + 1) (fun i hi1 hi2 => hfg i (by omega) (by omega))
            have h3 : leafPure compress 8 (readBottomRecord s1 (proofA + 672 + 672 * (kBad - 1))).1
                (fun b => readDigest s1 (valA + 256 + 256 * (kBad - 1) + 32 * b)) 0 =
                leafPure compress 8 (readBottomRecord s (proofA + 672 * kBad)).1
                (fun b => readDigest s (valA + 256 * kBad + 32 * b)) 0 := by
              rw [h2]
              exact hcongr 8 _ _ _ 0 (fun b _ hb => by
                rw [show valA + 256 + 256 * (kBad - 1) + 32 * b = valA + 256 * kBad + 32 * b by omega]
                exact hrd_hi _ (by omega) (by omega))
            rw [← h3]; simp only [← h1, ← h2]; exact hok
          rcases (ih (idxA + 8) (valA + 256) (proofA + 672) (760 - bottomIterSteps pos0 + fuel) s1
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            hpos_next hs1_caps hs1_pc hs1_x24 hs1_x8 hs1_x25 hs1_x27 hs1_x21).2 hbad_next with
            ⟨s2, cy2, oc2, hcy2, hoc2, hex2⟩
          have htot := sim_execute_compose_fail impl _ (bottomIterSteps pos0)
            (760 * (rem'' + 1) + 15 + (760 - bottomIterSteps pos0 + fuel)) s s1 s2
            (bottomIterCycles pos0) cy2 28 oc2 hs1_ex hex2
          have hfeq : bottomIterSteps pos0 + (760 * (rem'' + 1) + 15 + (760 - bottomIterSteps pos0 + fuel)) =
              760 * (rem'' + 1 + 1) + 15 + fuel := by omega
          rw [hfeq] at htot
          exact ⟨s2, bottomIterCycles pos0 + cy2, 28 + oc2, by omega, by omega, htot⟩
      · -- Record 0 failed immediately!
        rcases hiter.1 h0ok with ⟨s1, cy1, hcy1, hex1⟩
        change cy1 ≤ bottomIterCycles pos0 + 15 at hcy1
        have hfeq : bottomIterSteps pos0 + 15 + (760 * rem' + (760 - bottomIterSteps pos0) + fuel) =
            760 * (rem' + 1) + 15 + fuel := by omega
        rw [hfeq] at hex1
        exact ⟨s1, cy1, 28, by omega, by omega, hex1⟩

end CommitGolfCandidate.CheckBottom
