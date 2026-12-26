import CommitGolfCandidate.Rv64Helpers
import CommitGolfCandidate.OpeningChunks

/-!
# Mode 1 Opening Setup — Phase 3: `bfEncode0` + `cosetTree(MT_top)` + `rt` (`idx 90 → 116`)

Encodes `y ∈ GF256^16` at `scratchY0` into the 64-symbol BaseFold level-0 codeword `c0`
at `scratchC0`, builds the 63-node coset Merkle tree `MT_top` at `scratchMT0` (`63` oracle
calls), and copies its root `rt` into `scratchState + offRT`.
-/

namespace CommitGolfCandidate.OpeningSetupEncode

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.ImageSlices CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubCoset CommitGolfCandidate.VcrSubEncode
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.OpeningChunks CommitGolfCandidate.CanopyVCRSpec

private def om1Mt0ArgsInstrs : List Instr :=
  [.ADDI .x14 .x0 0#12, .SLLI .x14 .x14 11#6, .ADDI .x14 .x14 1#12,
   .SLLI .x14 .x14 11#6, .ADDI .x14 .x14 0#12,
   .ADDI .x15 .x0 0#12, .SLLI .x15 .x15 11#6, .ADDI .x15 .x15 2#12,
   .SLLI .x15 .x15 11#6, .ADDI .x15 .x15 0#12,
   .ADDI .x16 .x0 32#12]

private def om1RtSrcInstrs : List Instr :=
  [.ADDI .x7 .x0 0#12, .SLLI .x7 .x7 11#6, .ADDI .x7 .x7 2#12,
   .SLLI .x7 .x7 11#6, .ADDI .x7 .x7 32#12]

private theorem se21_jal_bfe : signExtend21 0x000d68#21 = BitVec.ofNat 64 (4 * 858) := by decide
private theorem se21_jal_ct  : signExtend21 0x000c8c#21 = BitVec.ofNat 64 (4 * 803) := by decide

theorem execute_om1_phase3 {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (y : Fin 16 → GF256) (s : MachineState)
    (htw : HasTwiddles (submission.image .opening) s)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 90))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hy : ∀ i (hi : i < 16), readDigest s (scratchY0 + 32 * i) = (y ⟨i, hi⟩).bits) :
    let c0 := bfEncode 0 y
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 116) ∧
      HasTwiddles (submission.image .opening) s' ∧
      (∀ idx (hidx : idx < 64), readDigest s' (scratchC0 + 32 * idx) = (c0 ⟨idx, hidx⟩).bits) ∧
      (∀ u, 1 ≤ u → u < 64 → readDigest s' (scratchMT0 + 32 * u) = cosetNode compress 0 (by omega) c0 u) ∧
      readDigest s' (scratchState + offRT) = cosetTreeRoot compress 0 (by omega) c0 ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
        r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x20 → r ≠ .x22 → r ≠ .x23 →
        r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
        (w.toNat < scratchC0 ∨ scratchC0 + 2048 ≤ w.toNat) →
        (w.toNat < scratchMT0 + 32 ∨ scratchMT0 + 2048 ≤ w.toNat) →
        (w.toNat < scratchState + offRT ∨ scratchState + offRT + 32 ≤ w.toNat) →
        (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpA + 64 ≤ w.toNat) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedRA) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedR) →
        s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute (submission.image .opening) om1EncodeTreeSteps s false) =
        pure ⟨.unfinished, s', om1EncodeTreeCycles, 63⟩ := by
  intro c0
  have hlib : HasVcrLibBasic (submission.image .opening) 861 := opening_hasVcrLibFull.toBasic
  have hdb_eq : dataBase (submission.image .opening) = MEMORY_BYTES - 480 := by
    unfold dataBase
    have hlen : (submission.image .opening).data.length = 480 := twiddleData_length
    rw [hlen]; rfl
  have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
  -- [90]: JAL x1 -> 861 + 87 = 948 (bfEncode0Sub), ret = 91
  have hjal1_f : fetch (submission.image .opening) s = some (.base (.JAL .x1 0x000d68#21)) :=
    fetch_of_chunk hasSlice_chunkEncode 0 _ s (by decide) (by decide) hpc
  have h1 := execute_step_base (submission.image .opening) s false (.JAL .x1 0x000d68#21) hjal1_f rfl rfl
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = execInstrBr s (.JAL .x1 0x000d68#21) := ⟨_, rfl⟩
  rw [← hs1_def] at h1
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (861 + 87)) := by
    rw [hs1_def]; simp only [execInstrBr, setPC_pc', hpc, se21_jal_bfe, add_ofNat_eq]
  have hs1_x1 : s1.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 91) := by
    rw [hs1_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true, hpc, pc_add_four]
  have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have hs1_reg : ∀ r : Reg, r ≠ .x1 → s1.getReg r = s.getReg r := by
    intro r hr; rw [hs1_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  -- bfEncode0Sub
  rcases execute_bfEncode0Sub (submission.image .opening) 861 91 s1 false hlib
    (by rw [hdb_eq, hMB]; omega) (by rw [hdb_eq, hMB]; omega)
    (by rw [hdb_eq, hMB]; unfold scratchState; omega)
    ⟨by rw [hs1_reg .x2 (by decide)]; exact htw.1,
     fun k hk => by simp only [MachineState.getMem, hs1_mem]; exact htw.2 k hk⟩
    hs1_pc hs1_x1 (by omega) (by rw [hs1_reg .x3 (by decide), hx3]) y
    (fun i hi => by rw [readDigest_congr s1 s _ (fun _ _ => by simp only [MachineState.getMem, hs1_mem])]; exact hy i hi) with
    ⟨s2, hs2_post, hs2_tw, hs2_ex⟩
  -- [91..101]: set x14=2048, x15=4096, x16=32
  have hslArgs : HasSlice (submission.image .opening) 91 om1Mt0ArgsInstrs :=
    slice_of_chunk hasSlice_chunkEncode 1 (by decide) (by decide)
  have h3 := execute_linear_block (submission.image .opening) 91 om1Mt0ArgsInstrs s2 false
    hslArgs hs2_post.pc_eq
    (by intro i hi; simp only [om1Mt0ArgsInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1Mt0ArgsInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = om1Mt0ArgsInstrs.foldl execInstrBr s2 := ⟨_, rfl⟩
  rw [show om1Mt0ArgsInstrs.length = 11 from rfl, ← hs3_def] at h3
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 102) := by
    simp only [hs3_def, om1Mt0ArgsInstrs, List.foldl, execInstrBr, setPC_pc', hs2_post.pc_eq, pc_add_four]
  have hs3_mem : s3.mem = s2.mem := by
    simp only [hs3_def, om1Mt0ArgsInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs3_reg : ∀ r : Reg, r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → s3.getReg r = s2.getReg r := by
    intro r h14 h15 h16
    simp only [hs3_def, om1Mt0ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_ne', ne_eq, h14, h15, h16, not_false_eq_true]
  have hs3_x14 : s3.getReg .x14 = BitVec.ofNat 64 scratchC0 := by
    simp only [hs3_def, om1Mt0ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]
    decide
  have hs3_x15 : s3.getReg .x15 = BitVec.ofNat 64 scratchMT0 := by
    simp only [hs3_def, om1Mt0ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_setReg_ne', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]
    decide
  have hs3_x16 : s3.getReg .x16 = BitVec.ofNat 64 (bfCodeLen 1) := by
    simp only [hs3_def, om1Mt0ArgsInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]
    decide
  -- [102]: JAL x1 -> 861 + 44 = 905 (cosetTreeSub), ret = 103
  have hjal2_f : fetch (submission.image .opening) s3 = some (.base (.JAL .x1 0x000c8c#21)) :=
    fetch_of_chunk hasSlice_chunkEncode 12 _ s3 (by decide) (by decide) hs3_pc
  have h4 := execute_step_base (submission.image .opening) s3 false (.JAL .x1 0x000c8c#21) hjal2_f rfl rfl
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = execInstrBr s3 (.JAL .x1 0x000c8c#21) := ⟨_, rfl⟩
  rw [← hs4_def] at h4
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (861 + 44)) := by
    rw [hs4_def]; simp only [execInstrBr, setPC_pc', hs3_pc, se21_jal_ct, add_ofNat_eq]
  have hs4_x1 : s4.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 103) := by
    rw [hs4_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true, hs3_pc, pc_add_four]
  have hs4_mem : s4.mem = s2.mem := by rw [hs4_def]; simp only [execInstrBr, setPC_mem', setReg_mem', hs3_mem]
  have hs4_reg : ∀ r : Reg, r ≠ .x1 → s4.getReg r = s3.getReg r := by
    intro r hr; rw [hs4_def]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  -- cosetTreeSub (j=0, m=32, 63 calls)
  rcases sim_execute_cosetTreeSub impl compress hcomp (submission.image .opening) 861
    scratchC0 scratchMT0 0 103 (by omega) c0 s4 hlib hs4_pc hs4_x1 (by omega)
    (by rw [hs4_reg .x14 (by decide), hs3_x14])
    (by rw [hs4_reg .x15 (by decide), hs3_x15])
    (by rw [hs4_reg .x16 (by decide), hs3_x16])
    (by rw [hs4_reg .x21 (by decide), hs3_reg .x21 (by decide) (by decide) (by decide),
            hs2_post.reg_pres .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x21 (by decide), hx21])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i hi => by
      rw [readDigest_congr s4 s2 _ (fun _ _ => by simp only [MachineState.getMem, hs4_mem])]
      exact hs2_post.code_eq i hi) with
    ⟨s5, hs5_pc, hs5_mt, hs5_reg, hs5_mem, hs5_ex⟩
  -- [103..107]: x7 = scratchMT0 + 32
  have hslRtSrc : HasSlice (submission.image .opening) 103 om1RtSrcInstrs :=
    slice_of_chunk hasSlice_chunkEncode 13 (by decide) (by decide)
  have h6 := execute_linear_block (submission.image .opening) 103 om1RtSrcInstrs s5 false
    hslRtSrc hs5_pc
    (by intro i hi; simp only [om1RtSrcInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [om1RtSrcInstrs, List.length_cons, List.length_nil] at hk
        interval_cases k <;> rfl)
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = om1RtSrcInstrs.foldl execInstrBr s5 := ⟨_, rfl⟩
  rw [show om1RtSrcInstrs.length = 5 from rfl, ← hs6_def] at h6
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 108) := by
    simp only [hs6_def, om1RtSrcInstrs, List.foldl, execInstrBr, setPC_pc', hs5_pc, pc_add_four]
  have hs6_mem : s6.mem = s5.mem := by
    simp only [hs6_def, om1RtSrcInstrs, List.foldl, execInstrBr, setPC_mem', setReg_mem']
  have hs6_reg : ∀ r : Reg, r ≠ .x7 → s6.getReg r = s5.getReg r := by
    intro r hr; simp only [hs6_def, om1RtSrcInstrs, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have hs6_x7 : s6.getReg .x7 = BitVec.ofNat 64 (scratchMT0 + 32) := by
    simp only [hs6_def, om1RtSrcInstrs, List.foldl, execInstrBr, getReg_setPC',
      getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]
    decide
  -- [108..115]: copyDigest x7 x3 0 0
  have hslCpRt : HasSlice (submission.image .opening) 108 (copyDigestInstrs .x7 .x3 0 0) :=
    slice_of_chunk hasSlice_chunkEncode 18 (by decide) (by decide)
  rcases execute_copyDigest_post (submission.image .opening) 108 .x7 .x3 0 0
    (scratchMT0 + 32) scratchState s6 hslCpRt hs6_pc hs6_x7
    (by rw [hs6_reg .x3 (by decide),
            hs5_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide),
            hs4_reg .x3 (by decide), hs3_reg .x3 (by decide) (by decide) (by decide),
            hs2_post.reg_pres .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x3 (by decide), hx3])
    (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (Or.inl (by decide)) with
    ⟨s7, hs7_pc, hs7_rt, hs7_reg, hs7_mem, hs7_ex⟩
  simp only [Nat.add_zero] at hs7_rt hs7_mem
  have hs7_pres : ∀ w : Word,
      (w.toNat < scratchCompress ∨ scratchCompress + 64 ≤ w.toNat) →
      (w.toNat < scratchC0 ∨ scratchC0 + 2048 ≤ w.toNat) →
      (w.toNat < scratchMT0 + 32 ∨ scratchMT0 + 2048 ≤ w.toNat) →
      (w.toNat < scratchState + offRT ∨ scratchState + offRT + 32 ≤ w.toNat) →
      (w.toNat < scratchState + offTmpA ∨ scratchState + offTmpA + 64 ≤ w.toNat) →
      w ≠ BitVec.ofNat 64 (scratchState + offSavedRA) →
      w ≠ BitVec.ofNat 64 (scratchState + offSavedL) →
      w ≠ BitVec.ofNat 64 (scratchState + offSavedR) →
      s7.getMem w = s.getMem w := by
    intro w hSC hC0 hMT hRT hTA hRA hL hR
    rw [hs7_mem w (by unfold offRT at hRT; omega)]
    simp only [MachineState.getMem, hs6_mem]
    have h5m := hs5_mem w hSC (by change w.toNat < scratchMT0 + 32 ∨ scratchMT0 + 64 * 32 ≤ w.toNat; omega)
    simp only [MachineState.getMem] at h5m
    rw [h5m, hs4_mem]
    have h2m := hs2_post.mem_pres w (by
      intro hwr; unfold BfEncode0Writable at hwr
      rcases hwr with h | h | h | h | h <;> first | omega | exact hRA h | exact hL h | exact hR h)
    simp only [MachineState.getMem] at h2m
    rw [h2m, hs1_mem]
  refine ⟨s7, hs7_pc, ?_, ?_, ?_, ?_, ?_, hs7_pres, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hs7_reg .x2 (by decide), hs6_reg .x2 (by decide),
          hs5_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4_reg .x2 (by decide), hs3_reg .x2 (by decide) (by decide) (by decide)]
      exact hs2_tw.1
    · intro i hi
      have hwi : (BitVec.ofNat 64 (dataBase (submission.image .opening) + 8 * i)).toNat =
          MEMORY_BYTES - 480 + 8 * i := by
        rw [hdb_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h5m := hs5_mem (BitVec.ofNat 64 (dataBase (submission.image .opening) + 8 * i))
        (Or.inr (by rw [hwi]; unfold scratchCompress; omega))
        (Or.inr (by rw [hwi]; unfold scratchMT0 bfCodeLen; omega))
      have h7m := hs7_mem (BitVec.ofNat 64 (dataBase (submission.image .opening) + 8 * i))
        (Or.inr (by rw [hwi]; unfold scratchState; omega))
      simp only [MachineState.getMem] at h5m h7m ⊢
      rw [h7m, hs6_mem, h5m, hs4_mem]; exact hs2_tw.2 i hi
  · intro idx hidx
    rw [readDigest_congr s7 s2 _ (fun j hj => by
      have hw : (BitVec.ofNat 64 (scratchC0 + 32 * idx + 8 * j)).toNat = scratchC0 + 32 * idx + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchC0; omega)]
      rw [hs7_mem _ (Or.inl (by rw [hw]; unfold scratchC0 scratchState; omega))]
      simp only [MachineState.getMem, hs6_mem]
      have h5m := hs5_mem (BitVec.ofNat 64 (scratchC0 + 32 * idx + 8 * j))
        (Or.inr (by rw [hw]; unfold scratchCompress scratchC0; omega))
        (Or.inl (by rw [hw]; unfold scratchC0 scratchMT0; omega))
      simp only [MachineState.getMem, hs4_mem] at h5m; exact h5m)]
    exact hs2_post.code_eq idx hidx
  · intro u hu1 hu64
    rw [readDigest_congr s7 s5 _ (fun j hj => by
      have hw : (BitVec.ofNat 64 (scratchMT0 + 32 * u + 8 * j)).toNat = scratchMT0 + 32 * u + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchMT0; omega)]
      rw [hs7_mem _ (Or.inl (by rw [hw]; unfold scratchMT0 scratchState; omega))]
      simp only [MachineState.getMem, hs6_mem])]
    exact hs5_mt u hu1 hu64
  · unfold offRT cosetTreeRoot; rw [Nat.add_zero, hs7_rt]
    rw [readDigest_congr s6 s5 _ (fun _ _ => by simp only [MachineState.getMem, hs6_mem])]
    have h1 := hs5_mt 1 (by omega) (by decide)
    simpa [Nat.mul_one] using h1
  · intro r h1r h5r h6r h7r h10r h11r h12r h13r h14r h15r h16r h17r h20r h22r h23r h28r h29r h30r h31r
    rw [hs7_reg r h6r, hs6_reg r h7r,
        hs5_reg r h5r h6r h7r h10r h11r h12r h13r h20r h22r h23r h29r,
        hs4_reg r h1r, hs3_reg r h14r h15r h16r,
        hs2_post.reg_pres r h5r h6r h7r h10r h11r h12r h13r h14r h15r h16r h17r h20r h22r h23r h28r h29r h30r h31r,
        hs1_reg r h1r]
  · have hbf1 : bfCodeLen 1 = 32 := rfl
    have hsteps : om1EncodeTreeSteps =
        1 + (bfEncode0StepCount + (11 + (1 + (cosetTreeStepCount (bfCodeLen 1) + (5 + 8))))) := by
      rw [hbf1]; unfold om1EncodeTreeSteps; omega
    have hcy : 1 + (bfEncode0StepCount + (11 + (1 + (cosetTreeCycleCount (bfCodeLen 1) + (5 + 8))))) =
        om1EncodeTreeCycles := by
      rw [hbf1]; unfold om1EncodeTreeCycles; omega
    have hoc : cosetTreeCallCount (bfCodeLen 1) = 63 := by decide
    rw [hsteps]
    have h67 : simulateQ impl (execute (submission.image .opening) (5 + 8) s5 false) =
        pure ⟨.unfinished, s7, 5 + 8, 0⟩ :=
      sim_execute_compose_pure impl _ _ _ _ _ _ _ _ _ _ h6 (by rw [hs7_ex, simulateQ_pure])
    have h57 := sim_execute_compose_eq impl _ _ _ _ _ _ _ _ _ _ _ hs5_ex h67
    have h47 := sim_execute_compose_pure impl _ _ _ _ _ _ _ _ _ _ h4 h57
    have h37 := sim_execute_compose_pure impl _ _ _ _ _ _ _ _ _ _ h3 h47
    have h27 := sim_execute_compose_pure impl _ _ _ _ _ _ _ _ _ _ hs2_ex h37
    have h17 := sim_execute_compose_pure impl _ _ _ _ _ _ _ _ _ _ h1 h27
    rw [h17]
    simp only [instructionCycles, Nat.add_zero]
    rw [hcy, hoc]

end CommitGolfCandidate.OpeningSetupEncode
