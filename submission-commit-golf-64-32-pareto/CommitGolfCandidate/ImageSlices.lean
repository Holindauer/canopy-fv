import CommitGolfCandidate.Rv64Macros

/-! # Verified Instruction Slices for `commit`, `opening`, and `check`

Establishes once, via kernel `decide`, that:
1. Every instruction in `commit`, `opening`, and `check` decodes to a valid base RV64IM `Instr`.
2. The shared VCR subroutine library (`gfMulSub`, `cosetTreeSub`, `bfEncode0Sub`,
   `bfFoldPairSub`, `foldVecSub`, `extractQuerySub`), `leafSubroutine`, and `climbFromProofSub`
   appear verbatim as contiguous instruction slices in each image. -/

namespace CommitGolfCandidate.ImageSlices

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice

set_option maxRecDepth 65536

/-- Check that every machine word decodes to a base RV64IM instruction. -/
def allBase (words : List (BitVec 32)) : Bool :=
  words.all fun w => match decodeInstruction w with | some (.base _) => true | _ => false

/-- Decode a list of base RV64IM machine words into `List Instr`. -/
def decodeInstrs (words : List (BitVec 32)) : List Instr :=
  words.map fun w => match decodeInstruction w with | some (.base i) => i | _ => .EBREAK

theorem decodeInstrs_length (words : List (BitVec 32)) :
    (decodeInstrs words).length = words.length := by
  simp [decodeInstrs]

theorem hasSlice_of_allBase (image : Image) (baseIdx : Nat) (words : List (BitVec 32))
    (hcodeLen : image.code.length ≤ 4096)
    (hbound : baseIdx + words.length ≤ image.code.length)
    (hslice : (image.code.drop baseIdx).take words.length = words)
    (hbase : allBase words = true) :
    HasSlice image baseIdx (decodeInstrs words) := by
  apply hasSlice_of_words image baseIdx words (decodeInstrs words)
    (decodeInstrs_length words).symm hcodeLen (by simpa [decodeInstrs_length] using hbound)
    (by simpa [decodeInstrs_length] using hslice)
  unfold allBase at hbase
  rw [List.all_eq_true] at hbase
  unfold decodeInstrs
  rw [List.map_map]
  apply List.map_congr_left
  intro w hw
  have h := hbase w hw
  cases hd : decodeInstruction w with
  | none => simp [hd] at h
  | some ins =>
    cases ins with
    | base i => simp [hd]
    | _ => simp [hd] at h

/-- Basic VCR subroutine library shared verbatim by `commit`, `opening`, and `check` (`210` insns). -/
def vcrLibBasic : List Asm := gfMulSub ++ cosetTreeSub ++ bfEncode0Sub

/-- Full VCR subroutine library shared verbatim by `opening` and `check` (`368` insns). -/
def vcrLibFull : List Asm := vcrLibBasic ++ bfFoldPairSub ++ foldVecSub ++ extractQuerySub

def vcrLibBasicWords : List (BitVec 32) := assemble vcrLibBasic
def vcrLibFullWords  : List (BitVec 32) := assemble vcrLibFull
def leafSubWords     : List (BitVec 32) := assemble leafSubroutine
def climbProofWords  : List (BitVec 32) := assemble climbFromProofSub

def vcrLibBasicInstrs : List Instr := decodeInstrs vcrLibBasicWords
def vcrLibFullInstrs  : List Instr := decodeInstrs vcrLibFullWords
def leafSubInstrs     : List Instr := decodeInstrs leafSubWords
def climbProofInstrs  : List Instr := decodeInstrs climbProofWords

theorem vcrLibBasic_allBase : allBase vcrLibBasicWords = true := by decide
theorem vcrLibFull_allBase  : allBase vcrLibFullWords = true := by decide
theorem leafSub_allBase     : allBase leafSubWords = true := by decide
theorem climbProof_allBase  : allBase climbProofWords = true := by decide

theorem vcrLibBasicWords_len : vcrLibBasicWords.length = 210 := by decide
theorem vcrLibFullWords_len  : vcrLibFullWords.length = 368 := by decide
theorem leafSubWords_len     : leafSubWords.length = 19 := by decide
theorem climbProofWords_len  : climbProofWords.length = 38 := by decide

theorem vcrLibFull_prefix_basic :
    vcrLibFullInstrs.take 210 = vcrLibBasicInstrs := by decide

/-- Image `image` carries the basic VCR subroutine library (`gfMul`, `cosetTree`, `bfEncode0`)
at word offset `libBase`. -/
def HasVcrLibBasic (image : Image) (libBase : Nat) : Prop :=
  HasSlice image libBase vcrLibBasicInstrs

/-- Image `image` carries the full VCR subroutine library (`gfMul`, `cosetTree`, `bfEncode0`,
`bfFoldPair`, `foldVec`, `extractQuery`) at word offset `libBase`. -/
def HasVcrLibFull (image : Image) (libBase : Nat) : Prop :=
  HasSlice image libBase vcrLibFullInstrs

theorem HasVcrLibFull.toBasic {image : Image} {libBase : Nat}
    (h : HasVcrLibFull image libBase) : HasVcrLibBasic image libBase := by
  have hsub := hasSlice_subslice h 0 210 (by rw [vcrLibFullInstrs, decodeInstrs_length, vcrLibFullWords_len]; omega)
  simpa [HasVcrLibBasic, vcrLibFull_prefix_basic] using hsub

/-- Image `image` carries `leafSubroutine` at word offset `leafBase`. -/
def HasLeafSub (image : Image) (leafBase : Nat) : Prop :=
  HasSlice image leafBase leafSubInstrs

/-- Image `image` carries `climbFromProofSub` at word offset `climbBase`. -/
def HasClimbProof (image : Image) (climbBase : Nat) : Prop :=
  HasSlice image climbBase climbProofInstrs

/-! ## Instantiations for `commit`, `opening`, and `check` -/

theorem commit_code_len  : (submission.image .commit).code.length = 352 := by decide
theorem opening_code_len : (submission.image .opening).code.length = 1229 := by decide
theorem check_code_len   : (submission.image .check).code.length = 1337 := by decide

theorem commit_hasLeafSub : HasLeafSub (submission.image .commit) 123 := by
  apply hasSlice_of_allBase _ 123 leafSubWords
  · rw [commit_code_len]; omega
  · rw [commit_code_len, leafSubWords_len]; omega
  · rw [leafSubWords_len]; decide
  · exact leafSub_allBase

theorem commit_hasVcrLibBasic : HasVcrLibBasic (submission.image .commit) 142 := by
  apply hasSlice_of_allBase _ 142 vcrLibBasicWords
  · rw [commit_code_len]; omega
  · rw [commit_code_len, vcrLibBasicWords_len]
  · rw [vcrLibBasicWords_len]; decide
  · exact vcrLibBasic_allBase

theorem opening_hasVcrLibFull : HasVcrLibFull (submission.image .opening) 861 := by
  apply hasSlice_of_allBase _ 861 vcrLibFullWords
  · rw [opening_code_len]; omega
  · rw [opening_code_len, vcrLibFullWords_len]
  · rw [vcrLibFullWords_len]; decide
  · exact vcrLibFull_allBase

theorem check_hasLeafSub : HasLeafSub (submission.image .check) 912 := by
  apply hasSlice_of_allBase _ 912 leafSubWords
  · rw [check_code_len]; omega
  · rw [check_code_len, leafSubWords_len]; omega
  · rw [leafSubWords_len]; decide
  · exact leafSub_allBase

theorem check_hasVcrLibFull : HasVcrLibFull (submission.image .check) 931 := by
  apply hasSlice_of_allBase _ 931 vcrLibFullWords
  · rw [check_code_len]; omega
  · rw [check_code_len, vcrLibFullWords_len]; omega
  · rw [vcrLibFullWords_len]; decide
  · exact vcrLibFull_allBase

theorem check_hasClimbProof : HasClimbProof (submission.image .check) 1299 := by
  apply hasSlice_of_allBase _ 1299 climbProofWords
  · rw [check_code_len]; omega
  · rw [check_code_len, climbProofWords_len]
  · rw [climbProofWords_len]; decide
  · exact climbProof_allBase

/-- Generic helper: extract any concrete sub-slice from a verified `HasSlice` using `decide`. -/
theorem hasSlice_extract {image : Image} {baseIdx : Nat} {whole sub : List Instr}
    (h : HasSlice image baseIdx whole) (off : Nat)
    (hle : off + sub.length ≤ whole.length)
    (heq : (whole.drop off).take sub.length = sub) :
    HasSlice image (baseIdx + off) sub := by
  have hsub := hasSlice_subslice h off sub.length hle
  rwa [heq] at hsub

end CommitGolfCandidate.ImageSlices
