import CommitGolfCandidate.Programs
import CommitGolf.Statements

/-! Proved static properties of the Canopy Sumcheck-VCR + BaseFold RV64IM images. -/
namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv

theorem twiddleTable_length : twiddleTable.length = 60 := by
  simp [twiddleTable]

theorem twiddleData_length : twiddleData.length = 480 := by
  simp [twiddleData, List.length_flatMap, twiddleTable_length]

theorem dataBase_submission (program : Program) :
    dataBase (submission.image program) = MEMORY_BYTES - 480 := by
  cases program <;>
    simp [submission, candidate, dataBase, twiddleData_length, MEMORY_BYTES]

/-- Number of emitted 32-bit words in an `Asm` list (ignoring labels). -/
def asmWordCount : List Asm → Nat
  | [] => 0
  | .label _ :: rest => asmWordCount rest
  | _ :: rest => 1 + asmWordCount rest

private theorem asmWordCount_append (a b : List Asm) :
    asmWordCount (a ++ b) = asmWordCount a + asmWordCount b := by
  induction a with
  | nil => simp [asmWordCount]
  | cons hd tl ih =>
    cases hd <;> simp [asmWordCount, ih, Nat.add_assoc]

private theorem length_assemble_eq_asmWordCount (code : List Asm) :
    (assemble code).length = asmWordCount code := by
  unfold assemble
  simp only [List.length_map, List.length_zipIdx]
  induction code with
  | nil => rfl
  | cons hd tl ih =>
    cases hd <;> simp [asmWordCount, ih, Nat.add_comm]

private theorem aw_nil : asmWordCount [] = 0 := rfl
private theorem aw_label (s : String) (tl : List Asm) : asmWordCount (.label s :: tl) = asmWordCount tl := rfl
private theorem aw_branch (c l r : Nat) (s : String) (tl : List Asm) :
    asmWordCount (.branch c l r s :: tl) = 1 + asmWordCount tl := rfl
private theorem aw_jump (l : Nat) (s : String) (tl : List Asm) :
    asmWordCount (.jump l s :: tl) = 1 + asmWordCount tl := rfl
private theorem aw_insn (v : Nat) (tl : List Asm) : asmWordCount (insn v :: tl) = 1 + asmWordCount tl := rfl
private theorem aw_addi (a b : Nat) (v : Int) (tl : List Asm) : asmWordCount (addi a b v :: tl) = 1 + asmWordCount tl := rfl
private theorem aw_xori (a b : Nat) (v : Int) (tl : List Asm) : asmWordCount (xori a b v :: tl) = 1 + asmWordCount tl := rfl
private theorem aw_andi (a b : Nat) (v : Int) (tl : List Asm) : asmWordCount (andi a b v :: tl) = 1 + asmWordCount tl := rfl
private theorem aw_shift (a b c : Nat) (r : Bool) (tl : List Asm) : asmWordCount (shift a b c r :: tl) = 1 + asmWordCount tl := rfl
private theorem aw_srai (a b c : Nat) (tl : List Asm) : asmWordCount (srai a b c :: tl) = 1 + asmWordCount tl := rfl
private theorem aw_regop (a b c d e : Nat) (tl : List Asm) : asmWordCount (regop a b c d e :: tl) = 1 + asmWordCount tl := rfl
private theorem aw_ld (a b c : Nat) (tl : List Asm) : asmWordCount (ld a b c :: tl) = 1 + asmWordCount tl := rfl
private theorem aw_sd (a b c : Nat) (tl : List Asm) : asmWordCount (sd a b c :: tl) = 1 + asmWordCount tl := rfl
private theorem aw_mv (a b : Nat) (tl : List Asm) : asmWordCount (mv a b :: tl) = 1 + asmWordCount tl := rfl

private theorem digits_len_le_aux : ∀ (k v : Nat), v < 2048 ^ k → (Nat.digits 2048 v).length ≤ k
  | 0, v, hv => by
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0; simp
  | k + 1, v, hv => by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · rw [Nat.digits_def' (by decide) (by omega), List.length_cons]
      have hdiv : v / 2048 < 2048 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa [pow_succ] using hv
      have ih := digits_len_le_aux k (v / 2048) hdiv
      omega

private theorem aw_li_eq (rd v : Nat) :
    asmWordCount (li rd v) = 1 + 2 * (Nat.digits 2048 v).length := by
  unfold li
  rw [asmWordCount_append, aw_addi, aw_nil]
  have hfm : ∀ l : List Int,
      asmWordCount (l.flatMap fun digit => [shift rd rd 11, addi rd rd digit]) = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.flatMap_cons, asmWordCount_append, aw_shift, aw_addi, aw_nil, ih, List.length_cons]
      omega
  rw [hfm]
  have hlen : ((do let a ← (Nat.digits 2048 v).reverse; pure (a : Int)) : List Int).length =
      (Nat.digits 2048 v).length := by
    change (List.flatMap (fun a : Nat => [(a : Int)]) (Nat.digits 2048 v).reverse).length = _
    simp
  omega

private theorem aw_li_le (rd v : Nat) (hv : v < 2 ^ 64) : asmWordCount (li rd v) ≤ 13 := by
  rw [aw_li_eq]
  have hd : (Nat.digits 2048 v).length ≤ 6 := digits_len_le_aux 6 v (by omega)
  omega

private theorem aw_copyDigest (s d so doff : Nat) :
    asmWordCount (copyDigest s d so doff) = 8 := by
  unfold copyDigest
  have hfm : ∀ l : List Nat,
      asmWordCount (l.flatMap fun j => [ld 6 s (so + 8 * j), sd 6 d (doff + 8 * j)]) = 2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.flatMap_cons, asmWordCount_append, aw_ld, aw_sd, aw_nil, ih, List.length_cons]; omega
  rw [hfm, List.length_range]

private theorem aw_xorDigest (a b o ao bo oo : Nat) :
    asmWordCount (xorDigest a b o ao bo oo) = 16 := by
  unfold xorDigest
  have hfm : ∀ l : List Nat,
      asmWordCount (l.flatMap fun j => [ld 6 a (ao + 8 * j), ld 7 b (bo + 8 * j), regop 6 6 7 4 0, sd 6 o (oo + 8 * j)]) = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.flatMap_cons, asmWordCount_append, aw_ld, aw_ld, aw_regop, aw_sd, aw_nil, ih, List.length_cons]; omega
  rw [hfm, List.length_range]

private theorem aw_cmpDigestOrReject (a b ao bo : Nat) :
    asmWordCount (cmpDigestOrReject a b ao bo) = 12 := by
  unfold cmpDigestOrReject
  have hfm : ∀ l : List Nat,
      asmWordCount (l.flatMap fun j => [ld 6 a (ao + 8 * j), ld 7 b (bo + 8 * j), .branch 1 6 7 "reject"]) = 3 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.flatMap_cons, asmWordCount_append, aw_ld, aw_ld, aw_branch, aw_nil, ih, List.length_cons]; omega
  rw [hfm, List.length_range]

private theorem aw_compressScratch : asmWordCount compressScratch = 6 := rfl
private theorem aw_halt (b : Bool) : asmWordCount (halt b) = 3 := rfl
private theorem aw_fsAbsorb (r o : Nat) : asmWordCount (fsAbsorb r o) = 30 := by
  simp only [fsAbsorb, asmWordCount_append, aw_copyDigest, aw_compressScratch]

private theorem aw_leafSub : asmWordCount leafSubroutine = 19 := by
  simp only [leafSubroutine, asmWordCount_append, aw_label, aw_addi, aw_copyDigest,
    aw_compressScratch, aw_branch, aw_insn, aw_nil]

private theorem aw_gfMulSub : asmWordCount gfMulSub = 44 := by
  simp only [gfMulSub, aw_label, aw_ld, aw_addi, aw_regop, aw_srai, aw_shift,
    aw_andi, aw_branch, aw_sd, aw_insn, aw_nil]

private theorem aw_cosetTreeSub : asmWordCount cosetTreeSub = 43 := by
  simp only [cosetTreeSub, asmWordCount_append, aw_label, aw_addi, aw_shift, aw_regop,
    aw_copyDigest, aw_mv, aw_insn, aw_branch, aw_nil]

private theorem aw_bfEncode0Sub : asmWordCount bfEncode0Sub ≤ 140 := by
  simp only [bfEncode0Sub, asmWordCount_append, aw_label, aw_sd, aw_addi,
    aw_copyDigest, aw_branch, aw_regop, aw_shift, aw_ld, aw_mv, aw_jump,
    aw_xorDigest, aw_insn, aw_nil, scratchC0]
  have h1 := aw_li_le 22 2048 (by omega)
  have h2 := aw_li_le 7 2048 (by omega)
  omega

private theorem aw_bfFoldPairSub : asmWordCount bfFoldPairSub = 86 := by
  simp only [bfFoldPairSub, asmWordCount_append, aw_label, aw_sd, aw_xorDigest,
    aw_regop, aw_ld, aw_addi, aw_jump, aw_insn, aw_nil]

private theorem aw_foldVecSub : asmWordCount foldVecSub = 55 := by
  simp only [foldVecSub, asmWordCount_append, aw_label, aw_sd, aw_addi, aw_ld,
    aw_shift, aw_regop, aw_xorDigest, aw_jump, aw_branch, aw_insn, aw_nil]

private theorem aw_extractQuerySub : asmWordCount extractQuerySub = 17 := by
  simp only [extractQuerySub, aw_label, aw_shift, aw_regop, aw_andi, aw_ld,
    aw_addi, aw_branch, aw_insn, aw_nil]

private theorem aw_climbFromProofSub : asmWordCount climbFromProofSub = 38 := by
  simp only [climbFromProofSub, asmWordCount_append, aw_label, aw_andi, aw_branch,
    aw_copyDigest, aw_jump, aw_compressScratch, aw_addi, aw_shift, aw_insn, aw_nil]

private theorem aw_commitCode_le_gen (depth : Nat) (hd : depth ≤ 24) :
    (assemble (commitCode depth)).length ≤ 600 := by
  rw [length_assemble_eq_asmWordCount]
  have hpow : 2 ^ depth ≤ 16777216 := by
    calc 2 ^ depth ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hd
      _ = 16777216 := by norm_num
  dsimp only [commitCode]
  simp only [asmWordCount_append]
  simp only [aw_mv, aw_regop, aw_addi, aw_li_eq,
    aw_insn, aw_label, aw_copyDigest, aw_jump, aw_branch, aw_shift, aw_halt,
    aw_leafSub, aw_gfMulSub, aw_cosetTreeSub, aw_nil]
  have h1 := digits_len_le_aux 6 (2 ^ depth) (by omega)
  have h2 := digits_len_le_aux 6 (64 * 2 ^ depth) (by omega)
  have h3 := digits_len_le_aux 6 (32 * 2 ^ depth) (by omega)
  have h5 := digits_len_le_aux 6 scratchState (by norm_num [scratchState])
  have h6 := digits_len_le_aux 6 scratchCompress (by norm_num [scratchCompress])
  have h7 := digits_len_le_aux 6 scratchC0 (by norm_num [scratchC0])
  have h8 := digits_len_le_aux 6 scratchMT0 (by norm_num [scratchMT0])
  have h9 := digits_len_le_aux 6 (scratchMT0 + 32) (by norm_num [scratchMT0])
  have h10 := aw_bfEncode0Sub
  omega

private theorem aw_commitCode_le : (assemble (commitCode LOG_LENGTH)).length ≤ 600 :=
  aw_commitCode_le_gen LOG_LENGTH (by simp [LOG_LENGTH])

private theorem aw_openingCode_le_gen (depth : Nat) (hd : depth ≤ 24) :
    (assemble (openingCode depth)).length ≤ 2000 := by
  rw [length_assemble_eq_asmWordCount]
  have hpow : 2 ^ depth ≤ 16777216 := by
    calc 2 ^ depth ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hd
      _ = 16777216 := by norm_num
  dsimp only [openingCode]
  simp only [asmWordCount_append]
  simp only [aw_mv, aw_sd, aw_ld, aw_li_eq,
    aw_regop, aw_addi, aw_xori, aw_andi, aw_shift, aw_insn, aw_label, aw_copyDigest,
    aw_xorDigest, aw_compressScratch, aw_fsAbsorb, aw_jump, aw_branch, aw_halt,
    aw_gfMulSub, aw_cosetTreeSub, aw_bfFoldPairSub, aw_foldVecSub,
    aw_extractQuerySub, aw_nil]
  have := aw_bfEncode0Sub
  have := digits_len_le_aux 6 scratchState (by norm_num [scratchState])
  have := digits_len_le_aux 6 (2 ^ depth) (by omega)
  have := digits_len_le_aux 6 (64 * 2 ^ depth) (by omega)
  have := digits_len_le_aux 6 scratchCompress (by norm_num [scratchCompress])
  have := digits_len_le_aux 6 scratchC0 (by norm_num [scratchC0])
  have := digits_len_le_aux 6 scratchMT0 (by norm_num [scratchMT0])
  have := digits_len_le_aux 6 (scratchMT0 + 32) (by norm_num [scratchMT0])
  have := digits_len_le_aux 6 0x43414E4F50590000 (by omega)
  have := digits_len_le_aux 6 scratchC1 (by norm_num [scratchC1])
  have := digits_len_le_aux 6 scratchMT1 (by norm_num [scratchMT1])
  have := digits_len_le_aux 6 0x5155455259000000 (by omega)
  have := digits_len_le_aux 6 scratchC2 (by norm_num [scratchC2])
  have := digits_len_le_aux 6 scratchMT2 (by norm_num [scratchMT2])
  have := digits_len_le_aux 6 scratchC3 (by norm_num [scratchC3])
  have := digits_len_le_aux 6 scratchMT3 (by norm_num [scratchMT3])
  have := digits_len_le_aux 6 canopyBottomDepth (by norm_num [canopyBottomDepth])
  omega

private theorem aw_openingCode_le : (assemble (openingCode LOG_LENGTH)).length ≤ 2000 :=
  aw_openingCode_le_gen LOG_LENGTH (by simp [LOG_LENGTH])

private theorem aw_checkCode_le : (assemble (checkCode LOG_LENGTH)).length ≤ 2000 := by
  rw [length_assemble_eq_asmWordCount]
  have := aw_bfEncode0Sub
  have := aw_li_le 3 scratchState (by simp [scratchState])
  have := aw_li_le 21 scratchCompress (by simp [scratchCompress])
  have := aw_li_le 6 (openingBytes canopyBottomDepth) (by simp [openingBytes, canopyBottomDepth])
  have := aw_li_le 14 scratchC0 (by simp [scratchC0])
  have := aw_li_le 15 scratchMT0 (by simp [scratchMT0])
  have := aw_li_le 22 (scratchMT0 + 32) (by simp [scratchMT0])
  have := aw_li_le 6 canopyMode1FixedBytes (by simp [canopyMode1FixedBytes, canopyMode1TranscriptBytes, canopyNumQueries, canopyQueryBytes])
  have := aw_li_le 6 0x43414E4F50590000 (by omega)
  have := aw_li_le 6 0x5155455259000000 (by omega)
  have := aw_li_le 29 canopyBottomDepth (by simp [canopyBottomDepth])
  simp only [checkCode, asmWordCount_append, aw_mv, aw_sd, aw_ld,
    aw_regop, aw_addi, aw_andi, aw_shift, aw_insn, aw_label, aw_copyDigest,
    aw_xorDigest, aw_cmpDigestOrReject, aw_compressScratch, aw_fsAbsorb, aw_jump,
    aw_branch, aw_halt, aw_leafSub, aw_gfMulSub, aw_cosetTreeSub,
    aw_bfFoldPairSub, aw_foldVecSub, aw_extractQuerySub, aw_climbFromProofSub, aw_nil]
  omega

private theorem image_byteSize_lt (program : Program) :
    (submission.image program).byteSize < MAX_PROGRAM_BYTES := by
  cases program
  · have := aw_commitCode_le
    simp only [submission, candidate, Image.byteSize, twiddleData_length, MAX_PROGRAM_BYTES]; omega
  · have := aw_openingCode_le
    simp only [submission, candidate, Image.byteSize, twiddleData_length, MAX_PROGRAM_BYTES]; omega
  · have := aw_checkCode_le
    simp only [submission, candidate, Image.byteSize, twiddleData_length, MAX_PROGRAM_BYTES]; omega

private theorem layout_valid_submission (program : Program) :
    LayoutValid (submission.layout.buffers submission.sizes) (submission.image program) := by
  rw [LayoutValid]
  have hdb := dataBase_submission program
  simp only [hdb]
  simp only [submission, candidate, Layout.buffers, layout, sizes,
    trapdoorBytes, openingBytes, canopyBottomDepth, canopyMode1MaxHeaderBytes,
    canopyMode0HeaderBytes, canopyMode1FixedBytes, canopyMode1TranscriptBytes,
    canopyNumQueries, canopyQueryBytes, LENGTH, LOG_LENGTH, LEAF_SIZE, DIGEST_BYTES,
    MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false, List.pairwise_cons,
    List.Pairwise.nil, DisjointBuffers]
  refine ⟨?_, ?_⟩
  · intro b hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · intro b hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> omega
    · intro b hb; rcases hb with rfl | rfl | rfl | rfl <;> omega
    · intro b hb; rcases hb with rfl | rfl | rfl <;> omega
    · intro b hb; rcases hb with rfl | rfl <;> omega
    · intro b hb; rcases hb with rfl; omega
    · intro b hb; exact False.elim hb

theorem submission_admission : submission.Admission := by
  intro program
  refine ⟨⟨image_byteSize_lt program, layout_valid_submission program⟩, ?_, ?_⟩
  · cases program <;>
      simp [submission, candidate, LENGTH, LOG_LENGTH]
  · cases program <;>
      simp [submission, candidate, LENGTH, LOG_LENGTH, STEP_LIMIT]

theorem batch_proof_bytes : canopyBatchProofBytes = 299712 := by
  decide

/-- Eight leaf calls per leaf, bottom forest internal nodes (`N - 16`), plus `63`
coset-pair Merkle tree (`MT_top`) calls. -/
theorem commit_queries_fit : 9 * LENGTH + 47 ≤ COMMIT_BUDGET := by
  norm_num [LENGTH, LOG_LENGTH, COMMIT_BUDGET]

/-- Honest Mode 1 opening queries (`≤ 152`) fit well inside `OPEN_BUDGET k = 100 * k`
for all `k ≥ 128`, and Mode 0 / empty openings use `0` calls. -/
theorem open_queries_fit (positions touched : Nat) (ht : touched ≤ 16) :
    (if positions < canopyModeThreshold then 0 else 136 + touched) ≤ OPEN_BUDGET positions := by
  unfold OPEN_BUDGET canopyModeThreshold
  split_ifs with h
  · exact Nat.zero_le _
  · omega

/-- Honest check queries fit inside `CHECK_BUDGET k = 100 * k` for every `k`:
- `k = 0`: `0` calls.
- `1 ≤ k < 128` (Mode 0): `63 + 28 * k ≤ 91 * k ≤ 100 * k`.
- `k ≥ 128` (Mode 1): `6320 + t + 28 * k ≤ 6336 + 28 * k ≤ 100 * k`. -/
theorem check_queries_fit (positions touched : Nat) (ht : touched ≤ 16) :
    (if positions = 0 then 0
     else if positions < canopyModeThreshold then 63 + 28 * positions
     else 6320 + touched + 28 * positions) ≤ CHECK_BUDGET positions := by
  unfold CHECK_BUDGET canopyModeThreshold
  split_ifs with h0 h1
  · simp [h0]
  · omega
  · omega

end CommitGolfCandidate
