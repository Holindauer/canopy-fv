import CommitGolfCandidate.OpeningQueryLevels

/-!
# Opening Mode 1 BaseFold Query Openings (`idx 621 → 817`)

Verifies the 350 BaseFold query openings (`om1-qm` / `om1-qs`, `m = 0..6`, `slice = 0..49`),
emitting `350 * 608 = 212800` bytes (`19` digests per query) matching `proveUpperMode1Aux`'s
`queries` field bit-for-bit, with `0` oracle calls.
-/

namespace CommitGolfCandidate.OpeningQueries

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
open CommitGolfCandidate.OpeningQueryLevels

/-- Steps for one inner `om1-qs` iteration (`slice < 50`). -/
def om1QuerySliceSteps (slice : Nat) : Nat :=
  339 + extractQuerySteps slice

/-- Steps for one outer `om1-qm` iteration (50 slices + outer init/tail). -/
def om1SeedBatchSteps : Nat :=
  1 + ((List.range 50).map om1QuerySliceSteps).sum + 5

/-- Total steps for `621 → 817` (all 7 seeds × 50 slices = 350 queries, 0 oracle calls). -/
def om1QueriesSteps : Nat :=
  1 + 7 * om1SeedBatchSteps

/-! ## Spec Helper & Small Arithmetic Helpers -/

/-- Expected `BaseFoldQueryProof` for a single query index `q : Fin 32`. -/
noncomputable def expectedBFQuery (compress : Compression)
    (c0 : Fin 64 → GF256) (c1 : Fin 32 → GF256) (c2 : Fin 16 → GF256) (c3 : Fin 8 → GF256)
    (q : Fin 32) : BaseFoldQueryProof :=
  let q0 := q.val
  let q1 := q.val % 16
  let q2 := q.val % 8
  let q3 := q.val % 4
  ⟨gfToDigest (c0 ⟨q0, by have := q.isLt; omega⟩),
   gfToDigest (c0 ⟨q0 + 32, by have := q.isLt; omega⟩),
   cosetSiblings compress 0 (by omega) c0 q0,
   gfToDigest (c1 ⟨if 16 ≤ q0 then q1 else q1 + 16, by split_ifs <;> omega⟩),
   cosetSiblings compress 1 (by omega) c1 q1,
   gfToDigest (c2 ⟨if 8 ≤ q1 then q2 else q2 + 8, by split_ifs <;> omega⟩),
   cosetSiblings compress 2 (by omega) c2 q2,
   gfToDigest (c3 ⟨if 4 ≤ q2 then q3 else q3 + 4, by split_ifs <;> omega⟩),
   cosetSiblings compress 3 (by omega) c3 q3⟩

private theorem se21_extractQ :
    BitVec.ofNat 64 (0x1000 + 4 * 628) + signExtend21 0x000920#21 =
      BitVec.ofNat 64 (0x1000 + 4 * (861 + 351)) := by decide

private theorem pc_qs_back :
    BitVec.ofNat 64 (0x1000 + 4 * 811) + signExtend13 0x1d10#13 =
      BitVec.ofNat 64 (0x1000 + 4 * 623) := by decide

private theorem pc_qm_back :
    BitVec.ofNat 64 (0x1000 + 4 * 816) + signExtend13 0x1cf8#13 =
      BitVec.ofNat 64 (0x1000 + 4 * 622) := by decide

private theorem savedM_lt_64 : scratchState + offSavedSeedM < 2 ^ 64 := by decide
private theorem savedS_lt_64 : scratchState + offSavedSlice < 2 ^ 64 := by decide
private theorem savedQ_lt_64 : scratchState + offSavedQ < 2 ^ 64 := by decide
private theorem savedM_lt_hi : scratchState + offSavedSeedM < scratchState + 0x480 := by decide
private theorem savedS_lt_hi : scratchState + offSavedSlice < scratchState + 0x480 := by decide
private theorem savedQ_lt_hi : scratchState + offSavedQ < scratchState + 0x480 := by decide
private theorem scratch_hi_lt_64 : scratchState + 0x480 < 2 ^ 64 := by decide

private theorem savedS_ne_Q :
    BitVec.ofNat 64 (scratchState + offSavedSlice) ≠ BitVec.ofNat 64 (scratchState + offSavedQ) :=
  ofNat_ne_of_ne savedS_lt_64 savedQ_lt_64 (by decide)

private theorem savedM_ne_S :
    BitVec.ofNat 64 (scratchState + offSavedSeedM) ≠ BitVec.ofNat 64 (scratchState + offSavedSlice) :=
  ofNat_ne_of_ne savedM_lt_64 savedS_lt_64 (by decide)

private theorem savedM_ne_Q :
    BitVec.ofNat 64 (scratchState + offSavedSeedM) ≠ BitVec.ofNat 64 (scratchState + offSavedQ) :=
  ofNat_ne_of_ne savedM_lt_64 savedQ_lt_64 (by decide)

private theorem readBFQuery_congr (s1 s2 : MachineState) (base : Nat)
    (h : ∀ off, off + 32 ≤ bfQueryBytes → readDigest s1 (base + off) = readDigest s2 (base + off)) :
    readBaseFoldQueryProof s1 base = readBaseFoldQueryProof s2 base := by
  simp only [readBaseFoldQueryProof, BaseFoldQueryProof.mk.injEq]
  have h0 := h 0 (by decide); rw [Nat.add_zero] at h0
  refine ⟨h0, h 32 (by decide), ?_, h 224 (by decide), ?_, h 384 (by decide), ?_, h 512 (by decide), ?_⟩
  · apply List.map_congr_left; intro u hu; have := List.mem_range.mp hu
    rw [Nat.add_assoc]; exact h (64 + 32 * u) (by unfold bfQueryBytes; omega)
  · apply List.map_congr_left; intro u hu; have := List.mem_range.mp hu
    rw [Nat.add_assoc]; exact h (256 + 32 * u) (by unfold bfQueryBytes; omega)
  · apply List.map_congr_left; intro u hu; have := List.mem_range.mp hu
    rw [Nat.add_assoc]; exact h (416 + 32 * u) (by unfold bfQueryBytes; omega)
  · apply List.map_congr_left; intro u hu; have := List.mem_range.mp hu
    rw [Nat.add_assoc]; exact h (544 + 32 * u) (by unfold bfQueryBytes; omega)

private theorem range_drop_sum (n : Nat) (f : Nat → Nat) (k : Nat) (hk : k < n) :
    (((List.range n).drop k).map f).sum =
      f k + (((List.range n).drop (k + 1)).map f).sum := by
  have hdrop : (List.range n).drop k = k :: (List.range n).drop (k + 1) := by
    have h1 : k < (List.range n).length := by simp [hk]
    rw [List.drop_eq_getElem_cons h1, List.getElem_range]
  rw [hdrop, List.map_cons, List.sum_cons]

/-! ## Single Inner Slice (`om1-qs`, `623 → 623 / 812`) -/

private theorem exec_query_slice (compress : Compression)
    (c0 : Fin 64 → GF256) (c1 : Fin 32 → GF256) (c2 : Fin 16 → GF256) (c3 : Fin 8 → GF256)
    (seeds : Fin vcrNumSeeds → Digest)
    (m slice pPtr : Nat) (hm : m < 7) (hslice : slice < 50)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 0x480 ≤ pPtr) (hpHi : pPtr + bfQueryBytes ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 623))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hsM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 m)
    (hsS : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 slice)
    (hseed : readDigest s (scratchState + offSeeds + 32 * m) = seeds ⟨m, hm⟩)
    (hc0 : ∀ i (hi : i < 64), readDigest s (bfCodeAddr 0 + 32 * i) = (c0 ⟨i, hi⟩).bits)
    (hmt0 : ∀ u, 1 ≤ u → u < 64 → readDigest s (bfMtAddr 0 + 32 * u) = cosetNode compress 0 (by omega) c0 u)
    (hc1 : ∀ i (hi : i < 32), readDigest s (bfCodeAddr 1 + 32 * i) = (c1 ⟨i, hi⟩).bits)
    (hmt1 : ∀ u, 1 ≤ u → u < 32 → readDigest s (bfMtAddr 1 + 32 * u) = cosetNode compress 1 (by omega) c1 u)
    (hc2 : ∀ i (hi : i < 16), readDigest s (bfCodeAddr 2 + 32 * i) = (c2 ⟨i, hi⟩).bits)
    (hmt2 : ∀ u, 1 ≤ u → u < 16 → readDigest s (bfMtAddr 2 + 32 * u) = cosetNode compress 2 (by omega) c2 u)
    (hc3 : ∀ i (hi : i < 8), readDigest s (bfCodeAddr 3 + 32 * i) = (c3 ⟨i, hi⟩).bits)
    (hmt3 : ∀ u, 1 ≤ u → u < 8 → readDigest s (bfMtAddr 3 + 32 * u) = cosetNode compress 3 (by omega) c3 u) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if slice + 1 = 50 then 812 else 623)) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + bfQueryBytes) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 (slice + 1) ∧
      readBaseFoldQueryProof s' pPtr =
        expectedBFQuery compress c0 c1 c2 c3 (extractSeedSlice (seeds ⟨m, hm⟩) ⟨slice, hslice⟩) ∧
      (∀ r : Reg, Om1QueriesPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        w ≠ BitVec.ofNat 64 (scratchState + offSavedSlice) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedQ) →
        (w.toNat < pPtr ∨ pPtr + bfQueryBytes ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) (om1QuerySliceSteps slice) s false =
        pure ⟨.unfinished, s', om1QuerySliceSteps slice, 0⟩ := by
  have hpHi608 : pPtr + 608 ≤ MEMORY_BYTES := hpHi
  have hpLt64 : pPtr + 608 < 2 ^ 64 := Nat.lt_of_le_of_lt hpHi608 mem_bytes_lt64
  -- [623]: LD x6, x3, offSavedSeedM
  rcases step_ld_x3 (idx := 623) (off := offSavedSeedM) (rd := .x6) (by decide) (by decide) (by decide) s hpc hx3
    (fetch_of_chunk hasSlice_chunkRound3 68 _ s (by decide) (by decide) hpc) with
    ⟨s1, h1_pc, h1_x6, h1_reg, h1_mem, h1_ex⟩
  -- [624..626]: SLLI x6, 5; ADDI x6, 0x200; ADD x10, x3, x6
  let mkSeed : List Instr := [.SLLI .x6 .x6 0x05#6, .ADDI .x6 .x6 0x200#12, .ADD .x10 .x3 .x6]
  have h2 := execute_linear_block (submission.image .opening) 624 mkSeed s1 false
    (slice_of_chunk hasSlice_chunkRound3 69 (by decide) (by decide)) h1_pc
    (by intro ins h; simp only [mkSeed, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> rfl)
    (by intro k hk; simp only [mkSeed, List.length_cons, List.length_nil] at hk; interval_cases k <;> rfl)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = mkSeed.foldl execInstrBr s1 := ⟨_, rfl⟩
  rw [show mkSeed.length = 3 from rfl, ← hs2] at h2
  have h2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 627) := by
    simp only [hs2, mkSeed, List.foldl, execInstrBr, setPC_pc', h1_pc, Rv64Slice.pc_add_four]
  have h2_mem : s2.mem = s.mem := by simp only [hs2, mkSeed, List.foldl, execInstrBr, setPC_mem', setReg_mem', h1_mem]
  have h2_reg : ∀ r, r ≠ .x6 → r ≠ .x10 → s2.getReg r = s.getReg r := fun r h6 h10 => by
    simp only [hs2, mkSeed, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_ne', ne_eq, h6, h10, not_false_eq_true, h1_reg r h6]
  have h2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (scratchState + offSeeds + 32 * m) := by
    simp only [hs2, mkSeed, List.foldl, execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_setReg_ne',
      ne_eq, reduceCtorEq, not_false_eq_true, h1_reg .x3 (by decide), hx3, h1_x6, hsM,
      signExtend12_ofNat_lt 0x200 (by omega)]
    rw [show (0x05#6 : BitVec 6) = BitVec.ofNat 6 5 from rfl, bv_shl_nat m 5 (by omega), Rv64Macros.add_ofNat_eq, Rv64Macros.add_ofNat_eq]
    exact congrArg (BitVec.ofNat 64) (by unfold offSeeds; omega)
  -- [627]: LD x11, x3, offSavedSlice
  rcases step_ld_x3 (idx := 627) (off := offSavedSlice) (rd := .x11) (by decide) (by decide) (by decide) s2 h2_pc
    (by rw [h2_reg .x3 (by decide) (by decide), hx3])
    (fetch_of_chunk hasSlice_chunkRound3 72 _ s2 (by decide) (by decide) h2_pc) with
    ⟨s3, h3_pc, h3_x11, h3_reg, h3_mem, h3_ex⟩
  -- [628]: JAL x1 -> extractQuerySub (861 + 351)
  rcases step_jal_x1 (idx := 628) (dstIdx := 861 + 351) (imm := 0x000920#21) se21_extractQ s3 h3_pc
    (fetch_of_chunk hasSlice_chunkRound3 73 _ s3 (by decide) (by decide) h3_pc) with
    ⟨s4, h4_pc, h4_x1, h4_reg, h4_mem, h4_ex⟩
  -- extractQuerySub
  have hsdB : scratchState + offSeeds + 32 * m + 32 ≤ MEMORY_BYTES :=
    Nat.le_trans (by
      have hm7 : 32 * m + 32 ≤ 32 * 7 := by omega
      have hhi : scratchState + offSeeds + 32 * 7 ≤ scratchState + 0x480 := by decide
      omega)
      (Nat.le_trans hpLo (Nat.le_trans (Nat.le_add_right pPtr 608) hpHi608))
  rcases execute_extractQuerySub (submission.image .opening) 861 (scratchState + offSeeds + 32 * m)
    slice 629 s4 false opening_hasVcrLibFull hslice
    (by unfold scratchState offSeeds; omega) hsdB
    h4_pc h4_x1 (by decide)
    (by rw [h4_reg .x10 (by decide), h3_reg .x10 (by decide), h2_x10])
    (by rw [h4_reg .x11 (by decide), h3_x11]; simp only [MachineState.getMem, h2_mem]; exact hsS) with
    ⟨s5, h5_pc, h5_x10_raw, h5_mem, h5_reg, h5_ex⟩
  set qFin : Fin 32 := extractSeedSlice (seeds ⟨m, hm⟩) ⟨slice, hslice⟩
  have h5_x10 : s5.getReg .x10 = BitVec.ofNat 64 qFin.val := by
    rw [h5_x10_raw, readDigest_congr s4 s _ (fun _ _ => by simp only [MachineState.getMem, h4_mem, h3_mem, h2_mem]), hseed]
  have h5_mem_s : s5.mem = s.mem := by rw [h5_mem, h4_mem, h3_mem, h2_mem]
  have h5_x3 : s5.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h5_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h4_reg .x3 (by decide), h3_reg .x3 (by decide), h2_reg .x3 (by decide) (by decide), hx3]
  have h5_x25 : s5.getReg .x25 = BitVec.ofNat 64 pPtr := by
    rw [h5_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h4_reg .x25 (by decide), h3_reg .x25 (by decide), h2_reg .x25 (by decide) (by decide), hx25]
  -- [629]: SD x3, x10, offSavedQ
  rcases step_sd_x3 (idx := 629) (off := offSavedQ) (rs := .x10) (by decide) (by decide) s5 h5_pc h5_x3
    (fetch_of_chunk hasSlice_chunkRound3 74 _ s5 (by decide) (by decide) h5_pc) with
    ⟨s6, h6_pc, h6_q_raw, h6_reg, h6_mem, h6_ex⟩
  have h6_q : s6.getMem (BitVec.ofNat 64 (scratchState + offSavedQ)) = BitVec.ofNat 64 qFin.val := by
    rw [h6_q_raw, h5_x10]
  have h6_low_eq : ∀ addr, addr + 32 ≤ scratchState → readDigest s6 addr = readDigest s addr := fun addr hlt =>
    readDigest_congr s6 s addr (fun j hj => by
      have hne : BitVec.ofNat 64 (addr + 8 * j) ≠ BitVec.ofNat 64 (scratchState + offSavedQ) :=
        ofNat_ne_of_ne (Nat.lt_trans (by omega) scratch_hi_lt_64) savedQ_lt_64
          (by have hltQ : scratchState < scratchState + offSavedQ := by decide
              omega)
      rw [h6_mem _ hne]; simp only [MachineState.getMem, h5_mem_s])
  -- Levels 0, 1, 2, 3
  rcases exec_level0 compress c0 qFin.val pPtr qFin.isLt hpA hpLo
    (Nat.le_trans (by omega) hpHi608) s6 h6_pc
    (by rw [h6_reg, h5_x3]) (by rw [h6_reg, h5_x10]) (by rw [h6_reg, h5_x25]) h6_q
    (fun i hi => by rw [h6_low_eq _ (by have h := (by decide : bfCodeAddr 0 + 32 * 64 ≤ scratchState); omega)]; exact hc0 i hi)
    (fun u hu1 hu2 => by rw [h6_low_eq _ (by have h := (by decide : bfMtAddr 0 + 32 * 64 ≤ scratchState); omega)]; exact hmt0 u hu1 hu2) with
    ⟨s7, h7_pc, h7_x25, h7_L0, h7_R0, h7_sib0, h7_reg, h7_mem, h7_ex⟩
  have h7_low : ∀ addr, addr < scratchState + 0x480 → s7.getMem (BitVec.ofNat 64 addr) = s6.getMem (BitVec.ofNat 64 addr) :=
    fun addr hlt => h7_mem _ (Or.inl (by rw [ofNat_toNat_lt (Nat.lt_trans hlt scratch_hi_lt_64)]; exact Nat.lt_of_lt_of_le hlt hpLo))
  rcases exec_level1 compress c1 qFin.val (pPtr + 224) qFin.isLt (by omega)
    (Nat.le_trans hpLo (Nat.le_add_right pPtr 224)) (Nat.le_trans (by omega) hpHi608) s7 h7_pc
    (by rw [h7_reg .x3 (by unfold Om1QueriesPresReg; decide), h6_reg, h5_x3]) h7_x25
    (by rw [h7_low _ savedQ_lt_hi, h6_q])
    (fun i hi => by
      have hB : bfCodeAddr 1 + 32 * i + 32 ≤ scratchState := by have h := (by decide : bfCodeAddr 1 + 32 * 32 ≤ scratchState); omega
      rw [readDigest_congr s7 s6 _ (fun j hj => h7_low _ (by omega)), h6_low_eq _ hB]; exact hc1 i hi)
    (fun u hu1 hu2 => by
      have hB : bfMtAddr 1 + 32 * u + 32 ≤ scratchState := by have h := (by decide : bfMtAddr 1 + 32 * 32 ≤ scratchState); omega
      rw [readDigest_congr s7 s6 _ (fun j hj => h7_low _ (by omega)), h6_low_eq _ hB]; exact hmt1 u hu1 hu2) with
    ⟨s8, h8_pc, h8_x25, h8_c1, h8_sib1, h8_reg, h8_mem, h8_ex⟩
  have h8_low : ∀ addr, addr < scratchState + 0x480 → s8.getMem (BitVec.ofNat 64 addr) = s6.getMem (BitVec.ofNat 64 addr) :=
    fun addr hlt => by
      rw [h8_mem _ (Or.inl (by rw [ofNat_toNat_lt (Nat.lt_trans hlt scratch_hi_lt_64)]; exact Nat.lt_of_lt_of_le hlt (Nat.le_trans hpLo (Nat.le_add_right pPtr 224)))),
          h7_low addr hlt]
  rcases exec_level2 compress c2 qFin.val (pPtr + 384) qFin.isLt (by omega)
    (Nat.le_trans hpLo (Nat.le_add_right pPtr 384)) (Nat.le_trans (by omega) hpHi608) s8 h8_pc
    (by rw [h8_reg .x3 (by unfold Om1QueriesPresReg; decide), h7_reg .x3 (by unfold Om1QueriesPresReg; decide), h6_reg, h5_x3])
    h8_x25 (by rw [h8_low _ savedQ_lt_hi, h6_q])
    (fun i hi => by
      have hB : bfCodeAddr 2 + 32 * i + 32 ≤ scratchState := by have h := (by decide : bfCodeAddr 2 + 32 * 16 ≤ scratchState); omega
      rw [readDigest_congr s8 s6 _ (fun j hj => h8_low _ (by omega)), h6_low_eq _ hB]; exact hc2 i hi)
    (fun u hu1 hu2 => by
      have hB : bfMtAddr 2 + 32 * u + 32 ≤ scratchState := by have h := (by decide : bfMtAddr 2 + 32 * 16 ≤ scratchState); omega
      rw [readDigest_congr s8 s6 _ (fun j hj => h8_low _ (by omega)), h6_low_eq _ hB]; exact hmt2 u hu1 hu2) with
    ⟨s9, h9_pc, h9_x25, h9_c2, h9_sib2, h9_reg, h9_mem, h9_ex⟩
  have h9_low : ∀ addr, addr < scratchState + 0x480 → s9.getMem (BitVec.ofNat 64 addr) = s6.getMem (BitVec.ofNat 64 addr) :=
    fun addr hlt => by
      rw [h9_mem _ (Or.inl (by rw [ofNat_toNat_lt (Nat.lt_trans hlt scratch_hi_lt_64)]; exact Nat.lt_of_lt_of_le hlt (Nat.le_trans hpLo (Nat.le_add_right pPtr 384)))),
          h8_low addr hlt]
  rcases exec_level3 compress c3 qFin.val (pPtr + 512) qFin.isLt (by omega)
    (Nat.le_trans hpLo (Nat.le_add_right pPtr 512)) (Nat.le_trans (by omega) hpHi608) s9 h9_pc
    (by rw [h9_reg .x3 (by unfold Om1QueriesPresReg; decide), h8_reg .x3 (by unfold Om1QueriesPresReg; decide),
            h7_reg .x3 (by unfold Om1QueriesPresReg; decide), h6_reg, h5_x3])
    h9_x25 (by rw [h9_low _ savedQ_lt_hi, h6_q])
    (fun i hi => by
      have hB : bfCodeAddr 3 + 32 * i + 32 ≤ scratchState := by have h := (by decide : bfCodeAddr 3 + 32 * 8 ≤ scratchState); omega
      rw [readDigest_congr s9 s6 _ (fun j hj => h9_low _ (by omega)), h6_low_eq _ hB]; exact hc3 i hi)
    (fun u hu1 hu2 => by
      have hB : bfMtAddr 3 + 32 * u + 32 ≤ scratchState := by have h := (by decide : bfMtAddr 3 + 32 * 8 ≤ scratchState); omega
      rw [readDigest_congr s9 s6 _ (fun j hj => h9_low _ (by omega)), h6_low_eq _ hB]; exact hmt3 u hu1 hu2) with
    ⟨s10, h10_pc, h10_x25, h10_c3, h10_sib3, h10_reg, h10_mem, h10_ex⟩
  have h10_x3 : s10.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h10_reg .x3 (by unfold Om1QueriesPresReg; decide), h9_reg .x3 (by unfold Om1QueriesPresReg; decide),
        h8_reg .x3 (by unfold Om1QueriesPresReg; decide), h7_reg .x3 (by unfold Om1QueriesPresReg; decide), h6_reg, h5_x3]
  -- [807..811]: LD x6, savedSlice; ADDI x6, 1; SD savedSlice, x6; ADDI x7, 50; BNE x6, x7, 623
  rcases step_ld_x3 (idx := 807) (off := offSavedSlice) (rd := .x6) (by decide) (by decide) (by decide) s10 h10_pc h10_x3
    (fetch_of_chunk hasSlice_chunkQueries 52 _ s10 (by decide) (by decide) h10_pc) with
    ⟨s11, h11_pc, h11_x6_raw, h11_reg, h11_mem, h11_ex⟩
  have h11_x6 : s11.getReg .x6 = BitVec.ofNat 64 slice := by
    rw [h11_x6_raw,
        h10_mem _ (Or.inl (by rw [ofNat_toNat_lt savedS_lt_64]; exact Nat.lt_of_lt_of_le savedS_lt_hi (Nat.le_trans hpLo (Nat.le_add_right pPtr 512)))),
        h9_low _ savedS_lt_hi, h6_mem _ savedS_ne_Q]
    simp only [MachineState.getMem, h5_mem_s]; exact hsS
  have hf808 : fetch (submission.image .opening) s11 = some (.base (.ADDI .x6 .x6 0x001#12)) :=
    fetch_of_chunk hasSlice_chunkQueries 53 _ s11 (by decide) (by decide) h11_pc
  have h12 := execute_step_base (submission.image .opening) s11 false (.ADDI .x6 .x6 0x001#12) hf808 rfl rfl
  obtain ⟨s12, hs12⟩ : ∃ s12, s12 = execInstrBr s11 (.ADDI .x6 .x6 0x001#12) := ⟨_, rfl⟩; rw [← hs12] at h12
  have h12_pc : s12.pc = BitVec.ofNat 64 (0x1000 + 4 * 809) := by rw [hs12]; simp only [execInstrBr, setPC_pc', h11_pc, Rv64Slice.pc_add_four]
  have h12_mem : s12.mem = s10.mem := by rw [hs12]; simp only [execInstrBr, setPC_mem', setReg_mem', h11_mem]
  have h12_reg : ∀ r, r ≠ .x6 → s12.getReg r = s10.getReg r := fun r hr => by
    rw [hs12]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr, h11_reg r hr]
  have h12_x6 : s12.getReg .x6 = BitVec.ofNat 64 (slice + 1) := by
    rw [hs12]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
      h11_x6, signExtend12_ofNat_lt 1 (by omega), Rv64Macros.add_ofNat_eq]
  rcases step_sd_x3 (idx := 809) (off := offSavedSlice) (rs := .x6) (by decide) (by decide) s12 h12_pc
    (by rw [h12_reg .x3 (by decide), h10_x3])
    (fetch_of_chunk hasSlice_chunkQueries 54 _ s12 (by decide) (by decide) h12_pc) with
    ⟨s13, h13_pc, h13_sl, h13_reg, h13_mem, h13_ex⟩
  have hf810 : fetch (submission.image .opening) s13 = some (.base (.ADDI .x7 .x0 0x032#12)) :=
    fetch_of_chunk hasSlice_chunkQueries 55 _ s13 (by decide) (by decide) h13_pc
  have h14 := execute_step_base (submission.image .opening) s13 false (.ADDI .x7 .x0 0x032#12) hf810 rfl rfl
  obtain ⟨s14, hs14⟩ : ∃ s14, s14 = execInstrBr s13 (.ADDI .x7 .x0 0x032#12) := ⟨_, rfl⟩; rw [← hs14] at h14
  have h14_pc : s14.pc = BitVec.ofNat 64 (0x1000 + 4 * 811) := by rw [hs14]; simp only [execInstrBr, setPC_pc', h13_pc, Rv64Slice.pc_add_four]
  have h14_mem : s14.mem = s13.mem := by rw [hs14]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have h14_reg : ∀ r, r ≠ .x7 → s14.getReg r = s13.getReg r := fun r hr => by rw [hs14]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have h14_x7 : s14.getReg .x7 = BitVec.ofNat 64 50 := by
    rw [hs14]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have hf811 : fetch (submission.image .opening) s14 = some (.base (.BNE .x6 .x7 0x1d10#13)) :=
    fetch_of_chunk hasSlice_chunkQueries 56 _ s14 (by decide) (by decide) h14_pc
  have h15 := execute_step_base (submission.image .opening) s14 false (.BNE .x6 .x7 0x1d10#13) hf811 rfl rfl
  obtain ⟨s15, hs15⟩ : ∃ s15, s15 = execInstrBr s14 (.BNE .x6 .x7 0x1d10#13) := ⟨_, rfl⟩; rw [← hs15] at h15
  have h15_mem : s15.mem = s13.mem := by
    rw [hs15, execInstrBr_br_mem s14 _ (Or.inl ⟨.x6, .x7, 0x1d10#13, rfl⟩), h14_mem]
  have h15_reg : ∀ r, s15.getReg r = s14.getReg r := fun r => by
    rw [hs15, execInstrBr_br_getReg s14 _ r (Or.inl ⟨.x6, .x7, 0x1d10#13, rfl⟩)]
  have hm1513_all : ∀ w, s15.getMem w = s13.getMem w := fun _ => by simp only [MachineState.getMem, h15_mem]
  have hm1210_all : ∀ w, s12.getMem w = s10.getMem w := fun _ => by simp only [MachineState.getMem, h12_mem]
  have h15_p_eq : ∀ addr, pPtr ≤ addr → addr + 32 ≤ pPtr + 608 → readDigest s15 addr = readDigest s10 addr :=
    fun addr hlo hhi => readDigest_congr s15 s10 addr (fun j hj => by
      have hne : BitVec.ofNat 64 (addr + 8 * j) ≠ BitVec.ofNat 64 (scratchState + offSavedSlice) :=
        ofNat_ne_of_ne (by omega) savedS_lt_64 (by have := Nat.lt_of_lt_of_le savedS_lt_hi hpLo; omega)
      rw [hm1513_all, h13_mem _ hne, hm1210_all])
  refine ⟨s15, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs15]; simp only [execInstrBr, h14_reg .x6 (by decide), h13_reg, h12_x6, h14_x7, h14_pc]
    by_cases hdone : slice + 1 = 50
    · simp only [hdone, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, setPC_pc', Rv64Slice.pc_add_four]
    · have hne : (BitVec.ofNat 64 (slice + 1) != BitVec.ofNat 64 50) = true := by
        rw [bne_iff_ne]; exact ofNat_ne_of_ne (by omega) (by decide) hdone
      simp only [hdone, hne, ↓reduceIte, setPC_pc', pc_qs_back]
  · rw [h15_reg, h14_reg .x25 (by decide), h13_reg, h12_reg .x25 (by decide), h10_x25]; rfl
  · rw [hm1513_all, h13_sl, h12_x6]
  · unfold readBaseFoldQueryProof expectedBFQuery
    have hL0 : readDigest s15 pPtr = gfToDigest (c0 ⟨qFin.val, by have := qFin.isLt; omega⟩) := by
      rw [h15_p_eq pPtr (by omega) (by omega),
          readDigest_congr s10 s7 _ (fun j hj => by
            have htn : (BitVec.ofNat 64 (pPtr + 8 * j)).toNat = pPtr + 8 * j := ofNat_toNat_lt (by omega)
            rw [h10_mem _ (Or.inl (by omega)), h9_mem _ (Or.inl (by omega)), h8_mem _ (Or.inl (by omega))]), h7_L0]
    have hR0 : readDigest s15 (pPtr + 32) = gfToDigest (c0 ⟨qFin.val + 32, by have := qFin.isLt; omega⟩) := by
      rw [h15_p_eq (pPtr + 32) (by omega) (by omega),
          readDigest_congr s10 s7 _ (fun j hj => by
            have htn : (BitVec.ofNat 64 (pPtr + 32 + 8 * j)).toNat = pPtr + 32 + 8 * j := ofNat_toNat_lt (by omega)
            rw [h10_mem _ (Or.inl (by omega)), h9_mem _ (Or.inl (by omega)), h8_mem _ (Or.inl (by omega))]), h7_R0]
    have hS0 : ((List.range 5).map fun k => readDigest s15 (pPtr + 64 + 32 * k)) =
        cosetSiblings compress 0 (by omega) c0 qFin.val := by
      rw [← h7_sib0]; apply List.map_congr_left; intro k hk; have hk5 : k < 5 := List.mem_range.mp hk
      rw [h15_p_eq _ (by omega) (by omega)]
      exact readDigest_congr s10 s7 _ (fun j hj => by
        have htn : (BitVec.ofNat 64 (pPtr + 64 + 32 * k + 8 * j)).toNat = pPtr + 64 + 32 * k + 8 * j := ofNat_toNat_lt (by omega)
        rw [h10_mem _ (Or.inl (by omega)), h9_mem _ (Or.inl (by omega)), h8_mem _ (Or.inl (by omega))])
    have hC1 : readDigest s15 (pPtr + 224) =
        gfToDigest (c1 ⟨if 16 ≤ qFin.val then qFin.val % 16 else qFin.val % 16 + 16, by split_ifs <;> omega⟩) := by
      rw [h15_p_eq _ (by omega) (by omega),
          readDigest_congr s10 s8 _ (fun j hj => by
            have htn : (BitVec.ofNat 64 (pPtr + 224 + 8 * j)).toNat = pPtr + 224 + 8 * j := ofNat_toNat_lt (by omega)
            rw [h10_mem _ (Or.inl (by omega)), h9_mem _ (Or.inl (by omega))]), h8_c1]
    have hS1 : ((List.range 4).map fun k => readDigest s15 (pPtr + 256 + 32 * k)) =
        cosetSiblings compress 1 (by omega) c1 (qFin.val % 16) := by
      rw [← h8_sib1]; apply List.map_congr_left; intro k hk; have hk4 : k < 4 := List.mem_range.mp hk
      rw [show pPtr + 256 + 32 * k = pPtr + 224 + 32 + 32 * k by omega, h15_p_eq _ (by omega) (by omega)]
      exact readDigest_congr s10 s8 _ (fun j hj => by
        have htn : (BitVec.ofNat 64 (pPtr + 224 + 32 + 32 * k + 8 * j)).toNat = pPtr + 224 + 32 + 32 * k + 8 * j := ofNat_toNat_lt (by omega)
        rw [h10_mem _ (Or.inl (by omega)), h9_mem _ (Or.inl (by omega))])
    have hC2 : readDigest s15 (pPtr + 384) =
        gfToDigest (c2 ⟨if 8 ≤ qFin.val % 16 then qFin.val % 8 else qFin.val % 8 + 8, by split_ifs <;> omega⟩) := by
      rw [h15_p_eq _ (by omega) (by omega),
          readDigest_congr s10 s9 _ (fun j hj => by
            have htn : (BitVec.ofNat 64 (pPtr + 384 + 8 * j)).toNat = pPtr + 384 + 8 * j := ofNat_toNat_lt (by omega)
            rw [h10_mem _ (Or.inl (by omega))]), h9_c2]
    have hS2 : ((List.range 3).map fun k => readDigest s15 (pPtr + 416 + 32 * k)) =
        cosetSiblings compress 2 (by omega) c2 (qFin.val % 8) := by
      rw [← h9_sib2]; apply List.map_congr_left; intro k hk; have hk3 : k < 3 := List.mem_range.mp hk
      rw [show pPtr + 416 + 32 * k = pPtr + 384 + 32 + 32 * k by omega, h15_p_eq _ (by omega) (by omega)]
      exact readDigest_congr s10 s9 _ (fun j hj => by
        have htn : (BitVec.ofNat 64 (pPtr + 384 + 32 + 32 * k + 8 * j)).toNat = pPtr + 384 + 32 + 32 * k + 8 * j := ofNat_toNat_lt (by omega)
        rw [h10_mem _ (Or.inl (by omega))])
    have hC3 : readDigest s15 (pPtr + 512) =
        gfToDigest (c3 ⟨if 4 ≤ qFin.val % 8 then qFin.val % 4 else qFin.val % 4 + 4, by split_ifs <;> omega⟩) := by
      rw [h15_p_eq _ (by omega) (by omega), h10_c3]
    have hS3 : ((List.range 2).map fun k => readDigest s15 (pPtr + 544 + 32 * k)) =
        cosetSiblings compress 3 (by omega) c3 (qFin.val % 4) := by
      rw [← h10_sib3]; apply List.map_congr_left; intro k hk; have hk2 : k < 2 := List.mem_range.mp hk
      rw [show pPtr + 544 + 32 * k = pPtr + 512 + 32 + 32 * k by omega, h15_p_eq _ (by omega) (by omega)]
    rw [hL0, hR0, hS0, hC1, hS1, hC2, hS2, hC3, hS3]
  · intro r hr
    rcases hr with ⟨h1, h6, h7, h10, h11, h12, h13, h14, h20, h22, h25, h28⟩
    have hrp : Om1QueriesPresReg r := ⟨h1, h6, h7, h10, h11, h12, h13, h14, h20, h22, h25, h28⟩
    rw [h15_reg, h14_reg r h7, h13_reg, h12_reg r h6, h10_reg r hrp, h9_reg r hrp,
        h8_reg r hrp, h7_reg r hrp, h6_reg, h5_reg r h6 h7 h10 h12 h13 h14,
        h4_reg r h1, h3_reg r h11, h2_reg r h6 h10]
  · intro w hwS hwQ hwP
    have hwP608 : w.toNat < pPtr ∨ pPtr + 608 ≤ w.toNat := hwP
    rw [hm1513_all, h13_mem w hwS, hm1210_all,
        h10_mem w (by rcases hwP608 with h | h; left; omega; right; omega),
        h9_mem w (by rcases hwP608 with h | h; left; omega; right; omega),
        h8_mem w (by rcases hwP608 with h | h; left; omega; right; omega),
        h7_mem w (by rcases hwP608 with h | h; left; omega; right; omega),
        h6_mem w hwQ]
    simp only [MachineState.getMem, h5_mem_s]
  · rw [show om1QuerySliceSteps slice =
        1 + (3 + (1 + (1 + (extractQuerySteps slice + (1 + (109 + (87 + (73 + (58 + (1 + (1 + (1 + (1 + 1))))))))))))) by
          unfold om1QuerySliceSteps; omega,
        execute_compose_pure h1_ex, execute_compose_pure h2, execute_compose_pure h3_ex,
        execute_compose_pure h4_ex, execute_compose_pure h5_ex, execute_compose_pure h6_ex,
        execute_compose_pure h7_ex, execute_compose_pure h8_ex, execute_compose_pure h9_ex,
        execute_compose_pure h10_ex, execute_compose_pure h11_ex, execute_compose_pure h12,
        execute_compose_pure h13_ex, execute_compose_pure h14, h15]
    simp only [pure_bind, Execution.charge, instructionCycles]

/-! ## 50-Slice Inner Loop (`623 → 812`) & 7-Seed Outer Loop (`622 → 817`) -/

private theorem exec_slice_loop (compress : Compression)
    (c0 : Fin 64 → GF256) (c1 : Fin 32 → GF256) (c2 : Fin 16 → GF256) (c3 : Fin 8 → GF256)
    (seeds : Fin vcrNumSeeds → Digest) (m : Nat) (hm : m < 7) :
    ∀ (rem : Nat) (_hrem : rem < 50) (pPtr : Nat) (s : MachineState),
      pPtr % 8 = 0 → scratchState + 0x480 ≤ pPtr →
      pPtr + bfQueryBytes * (rem + 1) ≤ MEMORY_BYTES →
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 623) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x25 = BitVec.ofNat 64 pPtr →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 m →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedSlice)) = BitVec.ofNat 64 (49 - rem) →
      readDigest s (scratchState + offSeeds + 32 * m) = seeds ⟨m, hm⟩ →
      (∀ i (hi : i < 64), readDigest s (bfCodeAddr 0 + 32 * i) = (c0 ⟨i, hi⟩).bits) →
      (∀ u, 1 ≤ u → u < 64 → readDigest s (bfMtAddr 0 + 32 * u) = cosetNode compress 0 (by omega) c0 u) →
      (∀ i (hi : i < 32), readDigest s (bfCodeAddr 1 + 32 * i) = (c1 ⟨i, hi⟩).bits) →
      (∀ u, 1 ≤ u → u < 32 → readDigest s (bfMtAddr 1 + 32 * u) = cosetNode compress 1 (by omega) c1 u) →
      (∀ i (hi : i < 16), readDigest s (bfCodeAddr 2 + 32 * i) = (c2 ⟨i, hi⟩).bits) →
      (∀ u, 1 ≤ u → u < 16 → readDigest s (bfMtAddr 2 + 32 * u) = cosetNode compress 2 (by omega) c2 u) →
      (∀ i (hi : i < 8), readDigest s (bfCodeAddr 3 + 32 * i) = (c3 ⟨i, hi⟩).bits) →
      (∀ u, 1 ≤ u → u < 8 → readDigest s (bfMtAddr 3 + 32 * u) = cosetNode compress 3 (by omega) c3 u) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 812) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (pPtr + bfQueryBytes * (rem + 1)) ∧
        (∀ k (hk : k ≤ rem),
          readBaseFoldQueryProof s' (pPtr + bfQueryBytes * k) =
            expectedBFQuery compress c0 c1 c2 c3 (extractSeedSlice (seeds ⟨m, hm⟩) ⟨49 - rem + k, by unfold vcrSlicesPerSeed; omega⟩)) ∧
        (∀ r : Reg, Om1QueriesPresReg r → s'.getReg r = s.getReg r) ∧
        (∀ w : Word,
          w ≠ BitVec.ofNat 64 (scratchState + offSavedSlice) →
          w ≠ BitVec.ofNat 64 (scratchState + offSavedQ) →
          (w.toNat < pPtr ∨ pPtr + bfQueryBytes * (rem + 1) ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        execute (submission.image .opening) ((((List.range 50).drop (49 - rem)).map om1QuerySliceSteps).sum) s false =
          pure ⟨.unfinished, s', (((List.range 50).drop (49 - rem)).map om1QuerySliceSteps).sum, 0⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ pPtr s hpA hpLo hpHi hpc hx3 hx25 hsM hsS hseed hc0 hmt0 hc1 hmt1 hc2 hmt2 hc3 hmt3
    have hmul1 : bfQueryBytes * (0 + 1) = bfQueryBytes := by omega
    rcases exec_query_slice compress c0 c1 c2 c3 seeds m 49 pPtr hm (by omega) hpA hpLo
      (by rw [← hmul1]; exact hpHi) s hpc hx3 hx25 hsM hsS hseed
      hc0 hmt0 hc1 hmt1 hc2 hmt2 hc3 hmt3 with ⟨s1, h1_pc, h1_x25, _, h1_q, h1_reg, h1_mem, h1_ex⟩
    simp only [Nat.reduceAdd, ↓reduceIte] at h1_pc
    have hsteps : (((List.range 50).drop (49 - 0)).map om1QuerySliceSteps).sum = om1QuerySliceSteps 49 := by
      rw [Nat.sub_zero, range_drop_sum 50 om1QuerySliceSteps 49 (by omega),
          List.drop_eq_nil_of_le (by simp), List.map_nil, List.sum_nil, Nat.add_zero]
    rw [hsteps]
    refine ⟨s1, h1_pc, by rw [hmul1]; exact h1_x25, ?_, h1_reg,
      by rw [hmul1]; exact h1_mem, h1_ex⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [Nat.mul_zero, Nat.add_zero]
    exact h1_q
  | succ rem' ih =>
    intro hrem pPtr s hpA hpLo hpHi hpc hx3 hx25 hsM hsS hseed hc0 hmt0 hc1 hmt1 hc2 hmt2 hc3 hmt3
    have hmul : bfQueryBytes * (rem' + 1 + 1) = bfQueryBytes + bfQueryBytes * (rem' + 1) := by ring
    have hpLt64 : pPtr + bfQueryBytes < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (by rw [hmul]; exact Nat.add_le_add_left (Nat.le_add_right _ _) pPtr) hpHi) mem_bytes_lt64
    set idx := 49 - (rem' + 1)
    have hidx : idx < 50 := by omega
    have hne : ¬(idx + 1 = 50) := by omega
    have hnxt : idx + 1 = 49 - rem' := by omega
    rcases exec_query_slice compress c0 c1 c2 c3 seeds m idx pPtr hm hidx hpA hpLo
      (Nat.le_trans (by rw [hmul]; exact Nat.add_le_add_left (Nat.le_add_right _ _) pPtr) hpHi) s
      hpc hx3 hx25 hsM hsS hseed hc0 hmt0 hc1 hmt1 hc2 hmt2 hc3 hmt3 with
      ⟨s1, h1_pc, h1_x25, h1_sl, h1_q, h1_reg, h1_mem, h1_ex⟩
    simp only [hne, ↓reduceIte] at h1_pc
    have h1_pres_lo : ∀ addr, addr + 32 ≤ scratchState + offSavedSlice → readDigest s1 addr = readDigest s addr :=
      fun addr hlt => readDigest_congr s1 s addr (fun j hj => by
        have hltS : addr + 8 * j < scratchState + offSavedSlice := by omega
        have hlt64 : addr + 8 * j < 2 ^ 64 := Nat.lt_trans hltS savedS_lt_64
        have hltQ : scratchState + offSavedSlice < scratchState + offSavedQ := by decide
        exact h1_mem _ (ofNat_ne_of_ne hlt64 savedS_lt_64 (by omega)) (ofNat_ne_of_ne hlt64 savedQ_lt_64 (by omega))
          (Or.inl (by rw [ofNat_toNat_lt hlt64]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hltS savedS_lt_hi) hpLo)))
    have h1_sM : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 m := by
      rw [h1_mem _ savedM_ne_S savedM_ne_Q
            (Or.inl (by rw [ofNat_toNat_lt savedM_lt_64]; exact Nat.lt_of_lt_of_le savedM_lt_hi hpLo)), hsM]
    rcases ih (by omega) (pPtr + bfQueryBytes) s1 (by unfold bfQueryBytes; omega)
      (Nat.le_trans hpLo (Nat.le_add_right pPtr bfQueryBytes))
      (by rw [Nat.add_assoc, ← hmul]; exact hpHi)
      h1_pc (by rw [h1_reg .x3 (by unfold Om1QueriesPresReg; decide), hx3]) h1_x25 h1_sM (by rw [h1_sl, hnxt])
      (by rw [h1_pres_lo _ (by have h := (by decide : scratchState + offSeeds + 32 * 7 ≤ scratchState + offSavedSlice); omega), hseed])
      (fun i hi => by rw [h1_pres_lo _ (by have h := (by decide : bfCodeAddr 0 + 32 * 64 ≤ scratchState + offSavedSlice); omega)]; exact hc0 i hi)
      (fun u hu1 hu2 => by rw [h1_pres_lo _ (by have h := (by decide : bfMtAddr 0 + 32 * 64 ≤ scratchState + offSavedSlice); omega)]; exact hmt0 u hu1 hu2)
      (fun i hi => by rw [h1_pres_lo _ (by have h := (by decide : bfCodeAddr 1 + 32 * 32 ≤ scratchState + offSavedSlice); omega)]; exact hc1 i hi)
      (fun u hu1 hu2 => by rw [h1_pres_lo _ (by have h := (by decide : bfMtAddr 1 + 32 * 32 ≤ scratchState + offSavedSlice); omega)]; exact hmt1 u hu1 hu2)
      (fun i hi => by rw [h1_pres_lo _ (by have h := (by decide : bfCodeAddr 2 + 32 * 16 ≤ scratchState + offSavedSlice); omega)]; exact hc2 i hi)
      (fun u hu1 hu2 => by rw [h1_pres_lo _ (by have h := (by decide : bfMtAddr 2 + 32 * 16 ≤ scratchState + offSavedSlice); omega)]; exact hmt2 u hu1 hu2)
      (fun i hi => by rw [h1_pres_lo _ (by have h := (by decide : bfCodeAddr 3 + 32 * 8 ≤ scratchState + offSavedSlice); omega)]; exact hc3 i hi)
      (fun u hu1 hu2 => by rw [h1_pres_lo _ (by have h := (by decide : bfMtAddr 3 + 32 * 8 ≤ scratchState + offSavedSlice); omega)]; exact hmt3 u hu1 hu2) with
      ⟨s2, h2_pc, h2_x25, h2_qs, h2_reg, h2_mem, h2_ex⟩
    refine ⟨s2, h2_pc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2_x25, Nat.add_assoc, ← hmul]
    · intro k hk
      rcases k with _ | k'
      · simp only [Nat.mul_zero, Nat.add_zero]
        rw [readBFQuery_congr s2 s1 pPtr (fun off hoff => readDigest_congr s2 s1 (pPtr + off) (fun j hj => by
              have hlt64 : pPtr + off + 8 * j < 2 ^ 64 := by omega
              have hloS := Nat.lt_of_lt_of_le savedS_lt_hi hpLo
              have hloQ := Nat.lt_of_lt_of_le savedQ_lt_hi hpLo
              exact h2_mem _ (ofNat_ne_of_ne hlt64 savedS_lt_64 (by omega)) (ofNat_ne_of_ne hlt64 savedQ_lt_64 (by omega))
                (Or.inl (by rw [ofNat_toNat_lt hlt64]; omega)))), h1_q]
      · have hq := h2_qs k' (by omega)
        rw [show pPtr + bfQueryBytes * (k' + 1) = (pPtr + bfQueryBytes) + bfQueryBytes * k' by ring, hq]
        congr 1; congr 1; apply Fin.ext; dsimp only; omega
    · intro r hr; rw [h2_reg r hr, h1_reg r hr]
    · intro w hwS hwQ hwP
      rw [h2_mem w hwS hwQ (by rcases hwP with h | h; left; omega; right; rw [Nat.add_assoc, ← hmul]; exact h),
          h1_mem w hwS hwQ (by rcases hwP with h | h; left; exact h; right; rw [hmul] at h; omega)]
    · rw [range_drop_sum 50 om1QuerySliceSteps idx hidx, hnxt, execute_compose_pure h1_ex, h2_ex]
      simp only [pure_bind, Execution.charge]

private theorem exec_seed_batch (compress : Compression)
    (c0 : Fin 64 → GF256) (c1 : Fin 32 → GF256) (c2 : Fin 16 → GF256) (c3 : Fin 8 → GF256)
    (seeds : Fin vcrNumSeeds → Digest)
    (m pPtr : Nat) (hm : m < 7)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 0x480 ≤ pPtr)
    (hpHi : pPtr + bfQueryBytes * 50 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 622))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hsM : s.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 m)
    (hseed : readDigest s (scratchState + offSeeds + 32 * m) = seeds ⟨m, hm⟩)
    (hc0 : ∀ i (hi : i < 64), readDigest s (bfCodeAddr 0 + 32 * i) = (c0 ⟨i, hi⟩).bits)
    (hmt0 : ∀ u, 1 ≤ u → u < 64 → readDigest s (bfMtAddr 0 + 32 * u) = cosetNode compress 0 (by omega) c0 u)
    (hc1 : ∀ i (hi : i < 32), readDigest s (bfCodeAddr 1 + 32 * i) = (c1 ⟨i, hi⟩).bits)
    (hmt1 : ∀ u, 1 ≤ u → u < 32 → readDigest s (bfMtAddr 1 + 32 * u) = cosetNode compress 1 (by omega) c1 u)
    (hc2 : ∀ i (hi : i < 16), readDigest s (bfCodeAddr 2 + 32 * i) = (c2 ⟨i, hi⟩).bits)
    (hmt2 : ∀ u, 1 ≤ u → u < 16 → readDigest s (bfMtAddr 2 + 32 * u) = cosetNode compress 2 (by omega) c2 u)
    (hc3 : ∀ i (hi : i < 8), readDigest s (bfCodeAddr 3 + 32 * i) = (c3 ⟨i, hi⟩).bits)
    (hmt3 : ∀ u, 1 ≤ u → u < 8 → readDigest s (bfMtAddr 3 + 32 * u) = cosetNode compress 3 (by omega) c3 u) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (if m + 1 = 7 then 817 else 622)) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + bfQueryBytes * 50) ∧
      s'.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 (m + 1) ∧
      (∀ k (hk : k < 50),
        readBaseFoldQueryProof s' (pPtr + bfQueryBytes * k) =
          expectedBFQuery compress c0 c1 c2 c3 (extractSeedSlice (seeds ⟨m, hm⟩) ⟨k, hk⟩)) ∧
      (∀ r : Reg, Om1QueriesPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        w ≠ BitVec.ofNat 64 (scratchState + offSavedSeedM) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedSlice) →
        w ≠ BitVec.ofNat 64 (scratchState + offSavedQ) →
        (w.toNat < pPtr ∨ pPtr + bfQueryBytes * 50 ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) om1SeedBatchSteps s false =
        pure ⟨.unfinished, s', om1SeedBatchSteps, 0⟩ := by
  have hpLt64 : pPtr + bfQueryBytes * 50 < 2 ^ 64 := Nat.lt_of_le_of_lt hpHi mem_bytes_lt64
  -- [622]: SD x3, x0, offSavedSlice
  rcases step_sd_x3 (idx := 622) (off := offSavedSlice) (rs := .x0) (by decide) (by decide) s hpc hx3
    (fetch_of_chunk hasSlice_chunkRound3 67 _ s (by decide) (by decide) hpc) with
    ⟨s1, h1_pc, h1_sl, h1_reg, h1_mem, h1_ex⟩
  have h1_lo : ∀ addr, addr + 32 ≤ scratchState + offSavedSlice → readDigest s1 addr = readDigest s addr :=
    fun addr hlt => readDigest_congr s1 s addr (fun j hj => by
      have hltS : addr + 8 * j < scratchState + offSavedSlice := by omega
      exact h1_mem _ (ofNat_ne_of_ne (Nat.lt_trans hltS savedS_lt_64) savedS_lt_64 (by omega)))
  have h1_sM : s1.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 m := by
    rw [h1_mem _ savedM_ne_S, hsM]
  -- 50 slices [623 → 812]
  rcases exec_slice_loop compress c0 c1 c2 c3 seeds m hm 49 (by omega) pPtr s1 hpA hpLo hpHi
    h1_pc (by rw [h1_reg, hx3]) (by rw [h1_reg, hx25]) h1_sM (by rw [h1_sl, getReg_x0'])
    (by rw [h1_lo _ (by have h := (by decide : scratchState + offSeeds + 32 * 7 ≤ scratchState + offSavedSlice); omega), hseed])
    (fun i hi => by rw [h1_lo _ (by have h := (by decide : bfCodeAddr 0 + 32 * 64 ≤ scratchState + offSavedSlice); omega)]; exact hc0 i hi)
    (fun u hu1 hu2 => by rw [h1_lo _ (by have h := (by decide : bfMtAddr 0 + 32 * 64 ≤ scratchState + offSavedSlice); omega)]; exact hmt0 u hu1 hu2)
    (fun i hi => by rw [h1_lo _ (by have h := (by decide : bfCodeAddr 1 + 32 * 32 ≤ scratchState + offSavedSlice); omega)]; exact hc1 i hi)
    (fun u hu1 hu2 => by rw [h1_lo _ (by have h := (by decide : bfMtAddr 1 + 32 * 32 ≤ scratchState + offSavedSlice); omega)]; exact hmt1 u hu1 hu2)
    (fun i hi => by rw [h1_lo _ (by have h := (by decide : bfCodeAddr 2 + 32 * 16 ≤ scratchState + offSavedSlice); omega)]; exact hc2 i hi)
    (fun u hu1 hu2 => by rw [h1_lo _ (by have h := (by decide : bfMtAddr 2 + 32 * 16 ≤ scratchState + offSavedSlice); omega)]; exact hmt2 u hu1 hu2)
    (fun i hi => by rw [h1_lo _ (by have h := (by decide : bfCodeAddr 3 + 32 * 8 ≤ scratchState + offSavedSlice); omega)]; exact hc3 i hi)
    (fun u hu1 hu2 => by rw [h1_lo _ (by have h := (by decide : bfMtAddr 3 + 32 * 8 ≤ scratchState + offSavedSlice); omega)]; exact hmt3 u hu1 hu2) with
    ⟨s2, h2_pc, h2_x25, h2_qs, h2_reg, h2_mem, h2_ex⟩
  have h2_x3 : s2.getReg .x3 = BitVec.ofNat 64 scratchState := by
    rw [h2_reg .x3 (by unfold Om1QueriesPresReg; decide), h1_reg, hx3]
  -- [812..816]: LD x6, savedSeedM; ADDI x6, 1; SD savedSeedM, x6; ADDI x7, 7; BNE x6, x7, 622
  rcases step_ld_x3 (idx := 812) (off := offSavedSeedM) (rd := .x6) (by decide) (by decide) (by decide) s2 h2_pc h2_x3
    (fetch_of_chunk hasSlice_chunkQueries 57 _ s2 (by decide) (by decide) h2_pc) with
    ⟨s3, h3_pc, h3_x6_raw, h3_reg, h3_mem, h3_ex⟩
  have h3_x6 : s3.getReg .x6 = BitVec.ofNat 64 m := by
    rw [h3_x6_raw, h2_mem _ savedM_ne_S savedM_ne_Q
          (Or.inl (by rw [ofNat_toNat_lt savedM_lt_64]; exact Nat.lt_of_lt_of_le savedM_lt_hi hpLo)), h1_sM]
  have hf813 : fetch (submission.image .opening) s3 = some (.base (.ADDI .x6 .x6 0x001#12)) :=
    fetch_of_chunk hasSlice_chunkQueries 58 _ s3 (by decide) (by decide) h3_pc
  have h4 := execute_step_base (submission.image .opening) s3 false (.ADDI .x6 .x6 0x001#12) hf813 rfl rfl
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = execInstrBr s3 (.ADDI .x6 .x6 0x001#12) := ⟨_, rfl⟩; rw [← hs4] at h4
  have h4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 814) := by rw [hs4]; simp only [execInstrBr, setPC_pc', h3_pc, Rv64Slice.pc_add_four]
  have h4_mem : s4.mem = s2.mem := by rw [hs4]; simp only [execInstrBr, setPC_mem', setReg_mem', h3_mem]
  have h4_reg : ∀ r, r ≠ .x6 → s4.getReg r = s2.getReg r := fun r hr => by
    rw [hs4]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr, h3_reg r hr]
  have h4_x6 : s4.getReg .x6 = BitVec.ofNat 64 (m + 1) := by
    rw [hs4]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', ne_eq, reduceCtorEq, not_false_eq_true,
      h3_x6, signExtend12_ofNat_lt 1 (by omega), Rv64Macros.add_ofNat_eq]
  rcases step_sd_x3 (idx := 814) (off := offSavedSeedM) (rs := .x6) (by decide) (by decide) s4 h4_pc
    (by rw [h4_reg .x3 (by decide), h2_x3])
    (fetch_of_chunk hasSlice_chunkQueries 59 _ s4 (by decide) (by decide) h4_pc) with
    ⟨s5, h5_pc, h5_sM, h5_reg, h5_mem, h5_ex⟩
  have hf815 : fetch (submission.image .opening) s5 = some (.base (.ADDI .x7 .x0 0x007#12)) :=
    fetch_of_chunk hasSlice_chunkQueries 60 _ s5 (by decide) (by decide) h5_pc
  have h6 := execute_step_base (submission.image .opening) s5 false (.ADDI .x7 .x0 0x007#12) hf815 rfl rfl
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = execInstrBr s5 (.ADDI .x7 .x0 0x007#12) := ⟨_, rfl⟩; rw [← hs6] at h6
  have h6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 816) := by rw [hs6]; simp only [execInstrBr, setPC_pc', h5_pc, Rv64Slice.pc_add_four]
  have h6_mem : s6.mem = s5.mem := by rw [hs6]; simp only [execInstrBr, setPC_mem', setReg_mem']
  have h6_reg : ∀ r, r ≠ .x7 → s6.getReg r = s5.getReg r := fun r hr => by rw [hs6]; simp only [execInstrBr, getReg_setPC', getReg_setReg_ne' _ _ hr]
  have h6_x7 : s6.getReg .x7 = BitVec.ofNat 64 7 := by
    rw [hs6]; simp only [execInstrBr, getReg_setPC', getReg_setReg_eq', getReg_x0', ne_eq, reduceCtorEq, not_false_eq_true]; decide
  have hf816 : fetch (submission.image .opening) s6 = some (.base (.BNE .x6 .x7 0x1cf8#13)) :=
    fetch_of_chunk hasSlice_chunkQueries 61 _ s6 (by decide) (by decide) h6_pc
  have h7 := execute_step_base (submission.image .opening) s6 false (.BNE .x6 .x7 0x1cf8#13) hf816 rfl rfl
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = execInstrBr s6 (.BNE .x6 .x7 0x1cf8#13) := ⟨_, rfl⟩; rw [← hs7] at h7
  have h7_mem : s7.mem = s5.mem := by
    rw [hs7, execInstrBr_br_mem s6 _ (Or.inl ⟨.x6, .x7, 0x1cf8#13, rfl⟩), h6_mem]
  have h7_reg : ∀ r, s7.getReg r = s6.getReg r := fun r => by
    rw [hs7, execInstrBr_br_getReg s6 _ r (Or.inl ⟨.x6, .x7, 0x1cf8#13, rfl⟩)]
  have hm75_all : ∀ w, s7.getMem w = s5.getMem w := fun _ => by simp only [MachineState.getMem, h7_mem]
  have hm42_all : ∀ w, s4.getMem w = s2.getMem w := fun _ => by simp only [MachineState.getMem, h4_mem]
  refine ⟨s7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs7]; simp only [execInstrBr, h6_reg .x6 (by decide), h5_reg, h4_x6, h6_x7, h6_pc]
    by_cases hdone : m + 1 = 7
    · simp only [hdone, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, setPC_pc', Rv64Slice.pc_add_four]
    · have hne : (BitVec.ofNat 64 (m + 1) != BitVec.ofNat 64 7) = true := by
        rw [bne_iff_ne]; exact ofNat_ne_of_ne (by omega) (by decide) hdone
      simp only [hdone, hne, ↓reduceIte, setPC_pc', pc_qm_back]
  · rw [h7_reg, h6_reg .x25 (by decide), h5_reg, h4_reg .x25 (by decide), h2_x25]
  · rw [hm75_all, h5_sM, h4_x6]
  · intro k hk
    have hkB : bfQueryBytes * k + bfQueryBytes ≤ bfQueryBytes * 50 := by
      have : bfQueryBytes * (k + 1) ≤ bfQueryBytes * 50 := Nat.mul_le_mul_left _ (by omega); linarith
    have hq2 := h2_qs k (by omega)
    simp only [Nat.sub_self, Nat.zero_add] at hq2
    rw [readBFQuery_congr s7 s2 (pPtr + bfQueryBytes * k) (fun off hoff =>
          readDigest_congr s7 s2 _ (fun j hj => by
            have hlt64 : pPtr + bfQueryBytes * k + off + 8 * j < 2 ^ 64 := by omega
            have hloM := Nat.lt_of_lt_of_le savedM_lt_hi hpLo
            rw [hm75_all, h5_mem _ (ofNat_ne_of_ne hlt64 savedM_lt_64 (by omega)), hm42_all])), hq2]
  · intro r hr
    rcases hr with ⟨h1, h6, h7, h10, h11, h12, h13, h14, h20, h22, h25, h28⟩
    have hrp : Om1QueriesPresReg r := ⟨h1, h6, h7, h10, h11, h12, h13, h14, h20, h22, h25, h28⟩
    rw [h7_reg, h6_reg r h7, h5_reg, h4_reg r h6, h2_reg r hrp, h1_reg]
  · intro w hwM hwS hwQ hwP
    rw [hm75_all, h5_mem w hwM, hm42_all, h2_mem w hwS hwQ hwP, h1_mem w hwS]
  · have hdrop0 : (List.range 50).drop (49 - 49) = List.range 50 := by simp
    rw [hdrop0] at h2_ex
    set S := ((List.range 50).map om1QuerySliceSteps).sum
    have htot : om1SeedBatchSteps = 1 + (S + (1 + (1 + (1 + (1 + 1))))) := by
      unfold om1SeedBatchSteps; omega
    rw [htot, execute_compose_pure h1_ex, execute_compose_pure h2_ex, execute_compose_pure h3_ex,
        execute_compose_pure h4, execute_compose_pure h5_ex, execute_compose_pure h6, h7]
    simp only [pure_bind, Execution.charge, instructionCycles]

private theorem exec_seed_outer_loop (compress : Compression)
    (c0 : Fin 64 → GF256) (c1 : Fin 32 → GF256) (c2 : Fin 16 → GF256) (c3 : Fin 8 → GF256)
    (seeds : Fin vcrNumSeeds → Digest) :
    ∀ (rem : Nat) (_hrem : rem < 7) (pPtr : Nat) (s : MachineState),
      pPtr % 8 = 0 → scratchState + 0x480 ≤ pPtr →
      pPtr + bfQueryBytes * 50 * (rem + 1) ≤ MEMORY_BYTES →
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 622) →
      s.getReg .x3 = BitVec.ofNat 64 scratchState →
      s.getReg .x25 = BitVec.ofNat 64 pPtr →
      s.getMem (BitVec.ofNat 64 (scratchState + offSavedSeedM)) = BitVec.ofNat 64 (6 - rem) →
      (∀ m (hm : m < 7), readDigest s (scratchState + offSeeds + 32 * m) = seeds ⟨m, hm⟩) →
      (∀ i (hi : i < 64), readDigest s (bfCodeAddr 0 + 32 * i) = (c0 ⟨i, hi⟩).bits) →
      (∀ u, 1 ≤ u → u < 64 → readDigest s (bfMtAddr 0 + 32 * u) = cosetNode compress 0 (by omega) c0 u) →
      (∀ i (hi : i < 32), readDigest s (bfCodeAddr 1 + 32 * i) = (c1 ⟨i, hi⟩).bits) →
      (∀ u, 1 ≤ u → u < 32 → readDigest s (bfMtAddr 1 + 32 * u) = cosetNode compress 1 (by omega) c1 u) →
      (∀ i (hi : i < 16), readDigest s (bfCodeAddr 2 + 32 * i) = (c2 ⟨i, hi⟩).bits) →
      (∀ u, 1 ≤ u → u < 16 → readDigest s (bfMtAddr 2 + 32 * u) = cosetNode compress 2 (by omega) c2 u) →
      (∀ i (hi : i < 8), readDigest s (bfCodeAddr 3 + 32 * i) = (c3 ⟨i, hi⟩).bits) →
      (∀ u, 1 ≤ u → u < 8 → readDigest s (bfMtAddr 3 + 32 * u) = cosetNode compress 3 (by omega) c3 u) →
      ∃ s',
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 817) ∧
        s'.getReg .x25 = BitVec.ofNat 64 (pPtr + bfQueryBytes * 50 * (rem + 1)) ∧
        (∀ t (ht : t < 50 * (rem + 1)),
          readBaseFoldQueryProof s' (pPtr + bfQueryBytes * t) =
            expectedBFQuery compress c0 c1 c2 c3
              (extractSeedSlice (seeds ⟨6 - rem + t / 50, by unfold vcrNumSeeds; omega⟩) ⟨t % 50, by unfold vcrSlicesPerSeed; exact Nat.mod_lt t (by decide)⟩)) ∧
        (∀ r : Reg, Om1QueriesPresReg r → s'.getReg r = s.getReg r) ∧
        (∀ w : Word,
          w ≠ BitVec.ofNat 64 (scratchState + offSavedSeedM) →
          w ≠ BitVec.ofNat 64 (scratchState + offSavedSlice) →
          w ≠ BitVec.ofNat 64 (scratchState + offSavedQ) →
          (w.toNat < pPtr ∨ pPtr + bfQueryBytes * 50 * (rem + 1) ≤ w.toNat) →
          s'.getMem w = s.getMem w) ∧
        execute (submission.image .opening) ((rem + 1) * om1SeedBatchSteps) s false =
          pure ⟨.unfinished, s', (rem + 1) * om1SeedBatchSteps, 0⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro _ pPtr s hpA hpLo hpHi hpc hx3 hx25 hsM hseeds hc0 hmt0 hc1 hmt1 hc2 hmt2 hc3 hmt3
    have hmul1 : bfQueryBytes * 50 * (0 + 1) = bfQueryBytes * 50 := by omega
    have hst1 : (0 + 1) * om1SeedBatchSteps = om1SeedBatchSteps := by omega
    rcases exec_seed_batch compress c0 c1 c2 c3 seeds 6 pPtr (by omega) hpA hpLo
      (by rw [← hmul1]; exact hpHi) s hpc hx3 hx25 hsM (hseeds 6 (by omega))
      hc0 hmt0 hc1 hmt1 hc2 hmt2 hc3 hmt3 with ⟨s1, h1_pc, h1_x25, _, h1_qs, h1_reg, h1_mem, h1_ex⟩
    simp only [Nat.reduceAdd, ↓reduceIte] at h1_pc
    refine ⟨s1, h1_pc, by rw [hmul1]; exact h1_x25, ?_, h1_reg,
      by rw [hmul1]; exact h1_mem, by rw [hst1]; exact h1_ex⟩
    intro t ht
    have ht50 : t < 50 := by omega
    have hdiv : t / 50 = 0 := Nat.div_eq_of_lt ht50
    have hmod : t % 50 = t := Nat.mod_eq_of_lt ht50
    rw [h1_qs t ht50]
    congr 1; congr 1
    · congr 1; apply Fin.ext; dsimp only; omega
    · apply Fin.ext; dsimp only; omega
  | succ rem' ih =>
    intro hrem pPtr s hpA hpLo hpHi hpc hx3 hx25 hsM hseeds hc0 hmt0 hc1 hmt1 hc2 hmt2 hc3 hmt3
    have hmul : bfQueryBytes * 50 * (rem' + 1 + 1) = bfQueryBytes * 50 + bfQueryBytes * 50 * (rem' + 1) := by ring
    have hpLt64 : pPtr + bfQueryBytes * 50 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (by rw [hmul]; exact Nat.add_le_add_left (Nat.le_add_right _ _) pPtr) hpHi) mem_bytes_lt64
    set m := 6 - (rem' + 1)
    have hm : m < 7 := by omega
    have hne : ¬(m + 1 = 7) := by omega
    have hnxt : m + 1 = 6 - rem' := by omega
    rcases exec_seed_batch compress c0 c1 c2 c3 seeds m pPtr hm hpA hpLo
      (Nat.le_trans (by rw [hmul]; exact Nat.add_le_add_left (Nat.le_add_right _ _) pPtr) hpHi) s
      hpc hx3 hx25 hsM (hseeds m hm) hc0 hmt0 hc1 hmt1 hc2 hmt2 hc3 hmt3 with
      ⟨s1, h1_pc, h1_x25, h1_sM, h1_qs, h1_reg, h1_mem, h1_ex⟩
    simp only [hne, ↓reduceIte] at h1_pc
    have h1_lo : ∀ addr, addr + 32 ≤ scratchState + offSavedSeedM → readDigest s1 addr = readDigest s addr :=
      fun addr hlt => readDigest_congr s1 s addr (fun j hj => by
        have hltM : addr + 8 * j < scratchState + offSavedSeedM := by omega
        have hlt64 : addr + 8 * j < 2 ^ 64 := Nat.lt_trans hltM savedM_lt_64
        have hMS : scratchState + offSavedSeedM < scratchState + offSavedSlice := by decide
        have hSQ : scratchState + offSavedSlice < scratchState + offSavedQ := by decide
        exact h1_mem _ (ofNat_ne_of_ne hlt64 savedM_lt_64 (by omega))
          (ofNat_ne_of_ne hlt64 savedS_lt_64 (by omega)) (ofNat_ne_of_ne hlt64 savedQ_lt_64 (by omega))
          (Or.inl (by rw [ofNat_toNat_lt hlt64]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hltM savedM_lt_hi) hpLo)))
    rcases ih (by omega) (pPtr + bfQueryBytes * 50) s1 (by unfold bfQueryBytes; omega)
      (Nat.le_trans hpLo (Nat.le_add_right pPtr (bfQueryBytes * 50)))
      (by rw [Nat.add_assoc, ← hmul]; exact hpHi)
      h1_pc (by rw [h1_reg .x3 (by unfold Om1QueriesPresReg; decide), hx3]) h1_x25 (by rw [h1_sM, hnxt])
      (fun k hk => by rw [h1_lo _ (by have h := (by decide : scratchState + offSeeds + 32 * 7 ≤ scratchState + offSavedSeedM); omega)]; exact hseeds k hk)
      (fun i hi => by rw [h1_lo _ (by have h := (by decide : bfCodeAddr 0 + 32 * 64 ≤ scratchState + offSavedSeedM); omega)]; exact hc0 i hi)
      (fun u hu1 hu2 => by rw [h1_lo _ (by have h := (by decide : bfMtAddr 0 + 32 * 64 ≤ scratchState + offSavedSeedM); omega)]; exact hmt0 u hu1 hu2)
      (fun i hi => by rw [h1_lo _ (by have h := (by decide : bfCodeAddr 1 + 32 * 32 ≤ scratchState + offSavedSeedM); omega)]; exact hc1 i hi)
      (fun u hu1 hu2 => by rw [h1_lo _ (by have h := (by decide : bfMtAddr 1 + 32 * 32 ≤ scratchState + offSavedSeedM); omega)]; exact hmt1 u hu1 hu2)
      (fun i hi => by rw [h1_lo _ (by have h := (by decide : bfCodeAddr 2 + 32 * 16 ≤ scratchState + offSavedSeedM); omega)]; exact hc2 i hi)
      (fun u hu1 hu2 => by rw [h1_lo _ (by have h := (by decide : bfMtAddr 2 + 32 * 16 ≤ scratchState + offSavedSeedM); omega)]; exact hmt2 u hu1 hu2)
      (fun i hi => by rw [h1_lo _ (by have h := (by decide : bfCodeAddr 3 + 32 * 8 ≤ scratchState + offSavedSeedM); omega)]; exact hc3 i hi)
      (fun u hu1 hu2 => by rw [h1_lo _ (by have h := (by decide : bfMtAddr 3 + 32 * 8 ≤ scratchState + offSavedSeedM); omega)]; exact hmt3 u hu1 hu2) with
      ⟨s2, h2_pc, h2_x25, h2_qs, h2_reg, h2_mem, h2_ex⟩
    refine ⟨s2, h2_pc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2_x25, Nat.add_assoc, ← hmul]
    · intro t ht
      by_cases ht50 : t < 50
      · have hkB : bfQueryBytes * t + bfQueryBytes ≤ bfQueryBytes * 50 := by
          have : bfQueryBytes * (t + 1) ≤ bfQueryBytes * 50 := Nat.mul_le_mul_left _ (by omega); linarith
        rw [readBFQuery_congr s2 s1 (pPtr + bfQueryBytes * t) (fun off hoff =>
              readDigest_congr s2 s1 _ (fun j hj => by
                have hlt64 : pPtr + bfQueryBytes * t + off + 8 * j < 2 ^ 64 := by omega
                have hloM := Nat.lt_of_lt_of_le savedM_lt_hi hpLo
                have hloS := Nat.lt_of_lt_of_le savedS_lt_hi hpLo
                have hloQ := Nat.lt_of_lt_of_le savedQ_lt_hi hpLo
                exact h2_mem _ (ofNat_ne_of_ne hlt64 savedM_lt_64 (by omega))
                  (ofNat_ne_of_ne hlt64 savedS_lt_64 (by omega)) (ofNat_ne_of_ne hlt64 savedQ_lt_64 (by omega))
                  (Or.inl (by rw [ofNat_toNat_lt hlt64]; omega)))),
            h1_qs t ht50]
        have hdiv : t / 50 = 0 := Nat.div_eq_of_lt ht50
        have hmod : t % 50 = t := Nat.mod_eq_of_lt ht50
        congr 1; congr 1
        · congr 1; apply Fin.ext; dsimp only; omega
        · apply Fin.ext; dsimp only; omega
      · have hq := h2_qs (t - 50) (by omega)
        rw [show pPtr + bfQueryBytes * t = (pPtr + bfQueryBytes * 50) + bfQueryBytes * (t - 50) by
              unfold bfQueryBytes; omega, hq]
        have hdiv : t / 50 = 1 + (t - 50) / 50 := by omega
        have hmod : t % 50 = (t - 50) % 50 := by omega
        congr 1; congr 1
        · congr 1; apply Fin.ext; dsimp only; omega
        · apply Fin.ext; dsimp only; omega
    · intro r hr; rw [h2_reg r hr, h1_reg r hr]
    · intro w hwM hwS hwQ hwP
      rw [h2_mem w hwM hwS hwQ (by rcases hwP with h | h; left; omega; right; rw [Nat.add_assoc, ← hmul]; exact h),
          h1_mem w hwM hwS hwQ (by rcases hwP with h | h; left; exact h; right; rw [hmul] at h; omega)]
    · have hst : (rem' + 1 + 1) * om1SeedBatchSteps = om1SeedBatchSteps + (rem' + 1) * om1SeedBatchSteps := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hst, execute_compose_pure h1_ex, h2_ex]
      simp only [pure_bind, Execution.charge]

/-! ## Top-Level Mode 1 Query Opening Theorem (`idx 621 → 817`) -/

/-- Execute all 350 BaseFold query openings (`idx 621 → 817`, `om1QueriesSteps` cycles, `0` oracle calls). -/
theorem execute_om1_queries (compress : Compression)
    (c0 : Fin 64 → GF256) (c1 : Fin 32 → GF256) (c2 : Fin 16 → GF256) (c3 : Fin 8 → GF256)
    (seeds : Fin vcrNumSeeds → Digest)
    (pPtr : Nat)
    (hpA : pPtr % 8 = 0) (hpLo : scratchState + 0x480 ≤ pPtr)
    (hpHi : pPtr + bfQueryBytes * vcrNumQueries ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 621))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 pPtr)
    (hseeds : ∀ m (hm : m < 7), readDigest s (scratchState + offSeeds + 32 * m) = seeds ⟨m, hm⟩)
    (hc0 : ∀ i (hi : i < 64), readDigest s (bfCodeAddr 0 + 32 * i) = (c0 ⟨i, hi⟩).bits)
    (hmt0 : ∀ u, 1 ≤ u → u < 64 → readDigest s (bfMtAddr 0 + 32 * u) = cosetNode compress 0 (by omega) c0 u)
    (hc1 : ∀ i (hi : i < 32), readDigest s (bfCodeAddr 1 + 32 * i) = (c1 ⟨i, hi⟩).bits)
    (hmt1 : ∀ u, 1 ≤ u → u < 32 → readDigest s (bfMtAddr 1 + 32 * u) = cosetNode compress 1 (by omega) c1 u)
    (hc2 : ∀ i (hi : i < 16), readDigest s (bfCodeAddr 2 + 32 * i) = (c2 ⟨i, hi⟩).bits)
    (hmt2 : ∀ u, 1 ≤ u → u < 16 → readDigest s (bfMtAddr 2 + 32 * u) = cosetNode compress 2 (by omega) c2 u)
    (hc3 : ∀ i (hi : i < 8), readDigest s (bfCodeAddr 3 + 32 * i) = (c3 ⟨i, hi⟩).bits)
    (hmt3 : ∀ u, 1 ≤ u → u < 8 → readDigest s (bfMtAddr 3 + 32 * u) = cosetNode compress 3 (by omega) c3 u) :
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 817) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (pPtr + bfQueryBytes * vcrNumQueries) ∧
      (∀ idx : Fin vcrNumQueries,
        readBaseFoldQueryProof s' (pPtr + bfQueryBytes * idx.val) =
          expectedBFQuery compress c0 c1 c2 c3 (extractQueryIndex seeds idx)) ∧
      (∀ r : Reg, Om1QueriesPresReg r → s'.getReg r = s.getReg r) ∧
      (∀ w : Word,
        (w.toNat < scratchState + 0x328 ∨ scratchState + 0x340 ≤ w.toNat) →
        (w.toNat < pPtr ∨ pPtr + bfQueryBytes * vcrNumQueries ≤ w.toNat) →
        s'.getMem w = s.getMem w) ∧
      execute (submission.image .opening) om1QueriesSteps s false =
        pure ⟨.unfinished, s', om1QueriesSteps, 0⟩ := by
  have hQ350 : bfQueryBytes * 50 * 7 = bfQueryBytes * vcrNumQueries := by decide
  -- [621]: SD x3, x0, offSavedSeedM
  rcases step_sd_x3 (idx := 621) (off := offSavedSeedM) (rs := .x0) (by decide) (by decide) s hpc hx3
    (fetch_of_chunk hasSlice_chunkRound3 66 _ s (by decide) (by decide) hpc) with
    ⟨s1, h1_pc, h1_sM, h1_reg, h1_mem, h1_ex⟩
  have h1_lo : ∀ addr, addr + 32 ≤ scratchState + offSavedSeedM → readDigest s1 addr = readDigest s addr :=
    fun addr hlt => readDigest_congr s1 s addr (fun j hj => by
      have hltM : addr + 8 * j < scratchState + offSavedSeedM := by omega
      exact h1_mem _ (ofNat_ne_of_ne (Nat.lt_trans hltM savedM_lt_64) savedM_lt_64 (by omega)))
  rcases exec_seed_outer_loop compress c0 c1 c2 c3 seeds 6 (by omega) pPtr s1 hpA hpLo
    (by rw [show 6 + 1 = 7 from rfl, hQ350]; exact hpHi)
    h1_pc (by rw [h1_reg, hx3]) (by rw [h1_reg, hx25]) (by rw [h1_sM, getReg_x0'])
    (fun m hm => by rw [h1_lo _ (by have h := (by decide : scratchState + offSeeds + 32 * 7 ≤ scratchState + offSavedSeedM); omega)]; exact hseeds m hm)
    (fun i hi => by rw [h1_lo _ (by have h := (by decide : bfCodeAddr 0 + 32 * 64 ≤ scratchState + offSavedSeedM); omega)]; exact hc0 i hi)
    (fun u hu1 hu2 => by rw [h1_lo _ (by have h := (by decide : bfMtAddr 0 + 32 * 64 ≤ scratchState + offSavedSeedM); omega)]; exact hmt0 u hu1 hu2)
    (fun i hi => by rw [h1_lo _ (by have h := (by decide : bfCodeAddr 1 + 32 * 32 ≤ scratchState + offSavedSeedM); omega)]; exact hc1 i hi)
    (fun u hu1 hu2 => by rw [h1_lo _ (by have h := (by decide : bfMtAddr 1 + 32 * 32 ≤ scratchState + offSavedSeedM); omega)]; exact hmt1 u hu1 hu2)
    (fun i hi => by rw [h1_lo _ (by have h := (by decide : bfCodeAddr 2 + 32 * 16 ≤ scratchState + offSavedSeedM); omega)]; exact hc2 i hi)
    (fun u hu1 hu2 => by rw [h1_lo _ (by have h := (by decide : bfMtAddr 2 + 32 * 16 ≤ scratchState + offSavedSeedM); omega)]; exact hmt2 u hu1 hu2)
    (fun i hi => by rw [h1_lo _ (by have h := (by decide : bfCodeAddr 3 + 32 * 8 ≤ scratchState + offSavedSeedM); omega)]; exact hc3 i hi)
    (fun u hu1 hu2 => by rw [h1_lo _ (by have h := (by decide : bfMtAddr 3 + 32 * 8 ≤ scratchState + offSavedSeedM); omega)]; exact hmt3 u hu1 hu2) with
    ⟨s2, h2_pc, h2_x25, h2_qs, h2_reg, h2_mem, h2_ex⟩
  refine ⟨s2, h2_pc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2_x25, show 6 + 1 = 7 from rfl, hQ350]
  · intro idx
    have hidx : idx.val < 50 * (6 + 1) := by
      have := idx.isLt; unfold vcrNumQueries vcrNumSeeds vcrSlicesPerSeed at this; omega
    rw [h2_qs idx.val hidx, extractQueryIndex_eq_slice]
    congr 1; congr 1
    congr 1; apply Fin.ext; dsimp only; unfold vcrSlicesPerSeed; omega
  · intro r hr; rw [h2_reg r hr, h1_reg]
  · intro w hwS hwP
    have hneM : w ≠ BitVec.ofNat 64 (scratchState + offSavedSeedM) := fun h => by
      rw [h, ofNat_toNat_lt savedM_lt_64] at hwS; unfold offSavedSeedM at hwS; omega
    have hneS : w ≠ BitVec.ofNat 64 (scratchState + offSavedSlice) := fun h => by
      rw [h, ofNat_toNat_lt savedS_lt_64] at hwS; unfold offSavedSlice at hwS; omega
    have hneQ : w ≠ BitVec.ofNat 64 (scratchState + offSavedQ) := fun h => by
      rw [h, ofNat_toNat_lt savedQ_lt_64] at hwS; unfold offSavedQ at hwS; omega
    rw [h2_mem w hneM hneS hneQ (by rw [show 6 + 1 = 7 from rfl, hQ350]; exact hwP), h1_mem w hneM]
  · rw [show om1QueriesSteps = 1 + (6 + 1) * om1SeedBatchSteps from rfl,
        execute_compose_pure h1_ex, h2_ex]
    simp only [pure_bind, Execution.charge]

end CommitGolfCandidate.OpeningQueries
