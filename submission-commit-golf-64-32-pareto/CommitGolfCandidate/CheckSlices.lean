import CommitGolfCandidate.OpeningSlices
import CommitGolfCandidate.OpeningExec

/-!
# Instruction Slices & Shared Helpers for `submission.image .check`

Provides:
1. Layout constants for `check` (`checkCommitAddr`, `checkIndicesAddr`, `checkValuesAddr`,
   `checkProofAddr`) and `check_layout_eq`.
2. `check_hasMainSlice`: one-shot kernel verification that all 912 main instructions of
   `submission.image .check` (`0..911`) decode to base RV64IM instructions, plus fast
   `check_slice` and `check_fetch` helpers.
3. Convenience `simulateQ impl` wrappers for `accept` (`904`), `reject` (`907`),
   `cmpDigestOrReject` (jumping to `907`), `leafSubroutine` (`912`), and
   `climbFromProofSub` (`1299`).
-/

namespace CommitGolfCandidate.CheckSlices

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros
open CommitGolfCandidate.VcrMacrosExtra CommitGolfCandidate.VcrSubBasic
open CommitGolfCandidate.VcrSubFull CommitGolfCandidate.ImageSlices
open CommitGolfCandidate.CanopyVCRSpec CommitGolfCandidate.OpeningSlices

set_option maxRecDepth 65536

/-! ## 1. Layout Constants (`depth = 24`) -/

def checkCommitAddr : Nat := 4295032832
def checkIndicesAddr : Nat := openIndicesAddr
def checkValuesAddr : Nat := openValuesAddr
def checkProofAddr : Nat := openProofAddr

theorem check_layout_eq :
    submission.layout.commitment = checkCommitAddr ∧
    submission.layout.indices = checkIndicesAddr ∧
    submission.layout.values = checkValuesAddr ∧
    submission.layout.proof = checkProofAddr ∧
    submission.sizes.proof = 213696 + 672 * LENGTH := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩; decide

/-! ## 2. Verified Main Slice of `submission.image .check` (`0..911`) -/

def checkMainWords : List (BitVec 32) :=
  (submission.image .check).code.take 912

theorem checkMainWords_len : checkMainWords.length = 912 := by decide

theorem checkMain_allBase : allBase checkMainWords = true := by decide

def checkMainInstrs : List Instr := decodeInstrs checkMainWords

theorem checkMainInstrs_len : checkMainInstrs.length = 912 := by
  rw [checkMainInstrs, decodeInstrs_length, checkMainWords_len]

theorem check_hasMainSlice :
    HasSlice (submission.image .check) 0 checkMainInstrs := by
  apply hasSlice_of_allBase _ 0 checkMainWords
  · rw [check_code_len]; omega
  · rw [check_code_len, checkMainWords_len]; omega
  · simp [checkMainWords]
  · exact checkMain_allBase

theorem check_slice (idx : Nat) (sub : List Instr)
    (hle : idx + sub.length ≤ 912)
    (heq : (checkMainInstrs.drop idx).take sub.length = sub) :
    HasSlice (submission.image .check) idx sub := by
  have h := hasSlice_extract check_hasMainSlice idx (by rw [checkMainInstrs_len]; exact hle) heq
  simpa using h

theorem check_fetch (idx : Nat) (i : Instr) (s : MachineState)
    (hlt : idx < 912) (heq : checkMainInstrs[idx]'(by rw [checkMainInstrs_len]; exact hlt) = i)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx)) :
    fetch (submission.image .check) s = some (.base i) := by
  have hf := fetch_of_hasSlice check_hasMainSlice s idx (by rw [checkMainInstrs_len]; exact hlt)
    (by simpa using hpc)
  rw [List.getElem?_eq_getElem (by rw [checkMainInstrs_len]; exact hlt), Option.getD_some, heq] at hf
  exact hf

/-! ## 3. Accept / Reject / `cmpDigestOrReject` Helpers -/

theorem check_hasAccept : HasSlice (submission.image .check) 904 (haltInstrs true) :=
  check_slice 904 (haltInstrs true) (by decide) (by decide)

theorem check_hasReject : HasSlice (submission.image .check) 907 (haltInstrs false) :=
  check_slice 907 (haltInstrs false) (by decide) (by decide)

theorem execute_check_accept (s : MachineState) (fuel : Nat)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 904)) :
    ∃ s', s'.mem = s.mem ∧
      execute (submission.image .check) (3 + fuel) s false = pure ⟨.success, s', 3, 0⟩ := by
  rcases execute_halt (submission.image .check) 904 true s fuel false check_hasAccept hpc with
    ⟨s', hm, _, hex⟩
  exact ⟨s', hm, by simpa using hex⟩

theorem execute_check_reject (s : MachineState) (fuel : Nat)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 907)) :
    ∃ s', s'.mem = s.mem ∧
      execute (submission.image .check) (3 + fuel) s false = pure ⟨.failure, s', 3, 0⟩ := by
  rcases execute_halt (submission.image .check) 907 false s fuel false check_hasReject hpc with
    ⟨s', hm, _, hex⟩
  exact ⟨s', hm, by simpa using hex⟩

/-- Lift any `execute ... = pure ⟨ex, s', cy, oc⟩` (with `ex ≠ .unfinished`) to arbitrary extra fuel. -/
theorem execute_done_add (image : Image) (n rem : Nat) (s s' : MachineState)
    (ex : Exit) (cy oc : Nat) (hne : ex ≠ .unfinished)
    (h : execute image n s false = pure ⟨ex, s', cy, oc⟩) :
    execute image (n + rem) s false = pure ⟨ex, s', cy, oc⟩ := by
  rw [execute_add, h, pure_bind]
  cases ex with
  | unfinished => exact absurd rfl hne
  | success => rfl
  | failure => rfl

/-- Lift any `simulateQ impl (execute ... n s false) = pure ⟨ex, s', cy, oc⟩` (`ex ≠ .unfinished`)
to arbitrary extra fuel. -/
theorem sim_execute_done_add {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (image : Image) (n rem : Nat) (s s' : MachineState)
    (ex : Exit) (cy oc : Nat) (hne : ex ≠ .unfinished)
    (h : simulateQ impl (execute image n s false) = pure ⟨ex, s', cy, oc⟩) :
    simulateQ impl (execute image (n + rem) s false) = pure ⟨ex, s', cy, oc⟩ := by
  rw [execute_add, simulateQ_bind, h, pure_bind]
  cases ex with
  | unfinished => exact absurd rfl hne
  | success => simp [resume]
  | failure => simp [resume]

/-- Any `simulateQ impl` of a failure execution absorbs arbitrary extra fuel and charges prefix cycles/calls. -/
theorem sim_execute_compose_fail {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (image : Image) (n1 n2 : Nat)
    (s0 s1 s2 : MachineState) (c1 c2 o1 o2 : Nat)
    (h1 : simulateQ impl (execute image n1 s0 false) = pure ⟨.unfinished, s1, c1, o1⟩)
    (h2 : simulateQ impl (execute image n2 s1 false) = pure ⟨.failure, s2, c2, o2⟩) :
    simulateQ impl (execute image (n1 + n2) s0 false) =
      pure ⟨.failure, s2, c1 + c2, o1 + o2⟩ := by
  rw [sim_execute_compose impl image n1 n2 s0 s1 c1 o1 h1, h2]
  simp only [map_pure, Execution.charge]

/-- Wrapper for `execute_cmpDigestOrReject` specialized to `submission.image .check` (`reject = 907`). -/
theorem execute_check_cmpDigest (baseIdx : Nat)
    (a b : Reg) (aOff bOff aBase bBase : Nat) (imms : Fin 4 → BitVec 13)
    (s : MachineState) (fuel : Nat)
    (hslice : HasSlice (submission.image .check) baseIdx (cmpDigestInstrs a b aOff bOff imms))
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (ha : s.getReg a = BitVec.ofNat 64 aBase) (hb : s.getReg b = BitVec.ofNat 64 bBase)
    (haNe6 : a ≠ .x6) (haNe7 : a ≠ .x7) (hbNe6 : b ≠ .x6) (hbNe7 : b ≠ .x7)
    (haOffLt : aOff + 24 < 2048) (hbOffLt : bOff + 24 < 2048)
    (haA : (aBase + aOff) % 8 = 0) (hbA : (bBase + bOff) % 8 = 0)
    (haOffA : aOff % 8 = 0) (hbOffA : bOff % 8 = 0)
    (haB : aBase + aOff + 32 ≤ MEMORY_BYTES) (hbB : bBase + bOff + 32 ≤ MEMORY_BYTES)
    (hbr : ∀ k : Fin 4,
      BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 3 * k.val + 2)) + signExtend13 (imms k) =
        BitVec.ofNat 64 (0x1000 + 4 * 907)) :
    (readDigest s (aBase + aOff) = readDigest s (bBase + bOff) →
      ∃ s', s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 12)) ∧
        s'.mem = s.mem ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → s'.getReg r = s.getReg r) ∧
        execute (submission.image .check) 12 s false = pure ⟨.unfinished, s', 12, 0⟩) ∧
    (readDigest s (aBase + aOff) ≠ readDigest s (bBase + bOff) →
      ∃ s' cy, cy ≤ 15 ∧
        execute (submission.image .check) (15 + fuel) s false = pure ⟨.failure, s', cy, 0⟩) :=
  execute_cmpDigestOrReject (submission.image .check) baseIdx 907 a b aOff bOff aBase bBase imms
    s fuel false hslice check_hasReject hpc ha hb haNe6 haNe7 hbNe6 hbNe7
    haOffLt hbOffLt haA hbA haOffA hbOffA haB hbB hbr

/-! ## 4. `simulateQ` Wrappers for `leafOracle` and `climbTraceOracle` -/

/-- Pure deterministic evaluation of `leafOracle` under a compression function `compress`. -/
def leafPure (compress : Compression) : Nat → Digest → (Nat → Digest) → Nat → Digest
  | 0, acc, _, _ => acc
  | n + 1, acc, blocks, i => leafPure compress n (combine compress acc (blocks i)) blocks (i + 1)

theorem sim_leafOracle {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (n : Nat) (acc : Digest) (blocks : Nat → Digest) (i : Nat) :
    simulateQ impl (leafOracle n acc blocks i) = pure (leafPure compress n acc blocks i) := by
  induction n generalizing acc i with
  | zero => simp [leafOracle, leafPure]
  | succ n ih =>
    simp only [leafOracle, leafPure]
    refine (sim_world_compress_bind impl compress hcomp (blocks i ++ acc) _).trans ?_
    exact ih (combine compress acc (blocks i)) (i + 1)

/-- Pure deterministic evaluation of `climbTraceOracle` matching `climbPath`. -/
theorem sim_climbTraceOracle {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (cur : Digest) (idx : Nat) (sibs : List Digest) :
    ∃ trace,
      simulateQ impl (climbTraceOracle cur idx sibs) =
        pure (climbPath compress cur idx sibs, trace) := by
  induction sibs generalizing cur idx with
  | nil => exact ⟨[], by simp [climbTraceOracle, climbPath]⟩
  | cons sib rest ih =>
    let nxt : Digest := if idx % 2 = 0 then combine compress cur sib else combine compress sib cur
    rcases ih nxt (idx / 2) with ⟨tr, htr⟩
    refine ⟨nxt :: tr, ?_⟩
    simp only [climbTraceOracle, climbPath]
    refine (sim_world_compress_bind impl compress hcomp
      (if idx % 2 = 0 then sib ++ cur else cur ++ sib) _).trans ?_
    by_cases hpar : idx % 2 = 0
    · have hne1 : idx % 2 ≠ 1 := by omega
      have htr' : simulateQ impl (climbTraceOracle (combine compress cur sib) (idx / 2) rest) =
          pure (climbPath compress (combine compress cur sib) (idx / 2) rest, tr) := by
        simpa [nxt, hpar] using htr
      simp only [hpar, hne1, ↓reduceIte, simulateQ_bind, nxt] at htr' ⊢
      change (do let x ← simulateQ impl (climbTraceOracle (combine compress cur sib) (idx / 2) rest)
                 pure (x.1, combine compress cur sib :: x.2)) = _
      rw [htr', pure_bind]; rfl
    · have hmod1 : idx % 2 = 1 := by omega
      have htr' : simulateQ impl (climbTraceOracle (combine compress sib cur) (idx / 2) rest) =
          pure (climbPath compress (combine compress sib cur) (idx / 2) rest, tr) := by
        simpa [nxt, hpar] using htr
      simp only [hpar, hmod1, ↓reduceIte, simulateQ_bind, nxt] at htr' ⊢
      change (do let x ← simulateQ impl (climbTraceOracle (combine compress sib cur) (idx / 2) rest)
                 pure (x.1, combine compress sib cur :: x.2)) = _
      rw [htr', pure_bind]; rfl

theorem sim_execute_climbFromProofSub {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (image : Image) (climbBase bufAddr sibBase idx depth retIdx : Nat)
    (s : MachineState)
    (hcl : HasClimbProof image climbBase)
    (hdepth : 0 < depth) (hdepthLt : depth < 2 ^ 64) (hidxLt : idx < 2 ^ 64)
    (hbufA : bufAddr % 8 = 0) (hbufB : bufAddr + 64 ≤ MEMORY_BYTES)
    (hsibA : sibBase % 8 = 0) (hsibB : sibBase + 32 * depth ≤ MEMORY_BYTES)
    (hdisj : sibBase + 32 * depth ≤ bufAddr ∨ bufAddr + 64 ≤ sibBase)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * climbBase))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 idx)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 bufAddr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 sibBase)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 depth) :
    let cur := readDigest s bufAddr
    let sibs := (List.range depth).map (fun d => readDigest s (sibBase + 32 * d))
    ∃ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * retIdx) ∧
      readDigest s' bufAddr = climbPath compress cur idx sibs ∧
      s'.getReg .x25 = BitVec.ofNat 64 (sibBase + 32 * depth) ∧
      (∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
        reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x20 → reg ≠ .x25 → reg ≠ .x29 →
        s'.getReg reg = s.getReg reg) ∧
      (∀ w : Word, (w.toNat < bufAddr ∨ bufAddr + 64 ≤ w.toNat) → s'.getMem w = s.getMem w) ∧
      simulateQ impl (execute image (climbSteps idx depth) s false) =
        pure ⟨.unfinished, s', climbCycles idx depth, depth⟩ := by
  intro cur sibs
  rcases execute_climbFromProofSub image climbBase bufAddr sibBase idx depth retIdx s false
    hcl hdepth hdepthLt hidxLt hbufA hbufB hsibA hsibB hdisj
    hpc hx1 hret hx20 hx21 hx25 hx29 with ⟨finOf, hfin, hex⟩
  rcases sim_climbTraceOracle impl compress hcomp cur idx sibs with ⟨tr, htr⟩
  refine ⟨finOf (climbPath compress cur idx sibs, tr), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hfin _).1
  · exact (hfin _).2.1
  · exact (hfin _).2.2.1
  · exact (hfin _).2.2.2.1
  · exact (hfin _).2.2.2.2
  · rw [hex, simulateQ_bind, htr, pure_bind, simulateQ_pure]

theorem sim_execute_leafSubroutine {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (image : Image) (leafBase src retIdx : Nat) (s : MachineState)
    (hleaf : HasLeafSub image leafBase)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * leafBase))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * retIdx))
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 src)
    (hsrcA : src % 8 = 0) (hsrcB : src + 256 ≤ MEMORY_BYTES)
    (hdisj : src + 256 ≤ scratchCompress ∨ scratchCompress + 64 ≤ src) :
    let d := leafPure compress 8 (readDigest s scratchCompress) (fun i => readDigest s (src + 32 * i)) 0
    ∃ s', LeafPost s src retIdx d s' ∧
      simulateQ impl (execute image leafStepCount s false) =
        pure ⟨.unfinished, s', leafCycleCount, 8⟩ := by
  intro d
  rcases execute_leafSubroutine image leafBase src retIdx s false hleaf hpc hx1 hret hx21 hx8
    hsrcA hsrcB hdisj with ⟨fin, hfin, hex⟩
  refine ⟨fin d, hfin d, ?_⟩
  rw [hex, simulateQ_bind, sim_leafOracle impl compress hcomp, pure_bind, simulateQ_pure]

end CommitGolfCandidate.CheckSlices
