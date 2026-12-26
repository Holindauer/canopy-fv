import CommitGolfCandidate.OpeningSetupMask
import CommitGolfCandidate.OpeningSetupCaps
import CommitGolfCandidate.OpeningSetupEncode
import CommitGolfCandidate.OpeningSetupFS
import CommitGolfCandidate.OpeningSetupWeight

/-! # Mode 1 Setup Glue (`47 → 255`)

Composes the five Mode 1 setup phases:
1. `OpeningSetupMask` (`47 → 59`): touched cap bitmask
2. `OpeningSetupCaps` (`59 → 90`): copy all 16 cap digests to `scratchY0` and emit touched cap digests
3. `OpeningSetupEncode` (`90 → 116`): `bfEncode 0 y`, `cosetTreeSub` into `scratchMT0`, save `rt`
4. `OpeningSetupFS` (`116 → 205`): Fiat–Shamir absorb `(mask, rt, capRoots)` → `tr = gamma`
5. `OpeningSetupWeight` (`205 → 255`): compute randomizer weights `scratchW0` & initialize round state.

Total: `om1SetupSteps positions.card t` steps, `om1SetupCycles positions.card t` cycles,
`om1SetupCalls t = 64 + t` compression oracle calls. -/

namespace CommitGolfCandidate.OpeningSetup

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Rv64Slice CommitGolfCandidate.Rv64Macros CommitGolfCandidate.ImageSlices
open CommitGolfCandidate.CanopySumcheck CommitGolfCandidate.CanopyVCRSpec
open CommitGolfCandidate.VcrSubBasic CommitGolfCandidate.VcrSubCoset CommitGolfCandidate.VcrSubEncode
open CommitGolfCandidate.OpeningSlices CommitGolfCandidate.Rv64Helpers
open CommitGolfCandidate.OpeningSetupMask CommitGolfCandidate.OpeningSetupCaps
open CommitGolfCandidate.OpeningSetupEncode CommitGolfCandidate.OpeningSetupFS
open CommitGolfCandidate.OpeningSetupWeight

/-- Postcondition summary for Mode 1 setup (`47 → 255`). -/
structure Mode1SetupPost (compress : Compression) (positions : Positions) (y : Fin 16 → GF256)
    (s s' : MachineState) : Prop where
  pc_eq : s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 255)
  x3_eq : s'.getReg .x3 = BitVec.ofNat 64 scratchState
  x9_eq : s'.getReg .x9 = BitVec.ofNat 64 openTrapdoorAddr
  x21_eq : s'.getReg .x21 = BitVec.ofNat 64 scratchCompress
  x24_eq : s'.getReg .x24 = BitVec.ofNat 64 openIndicesAddr
  x25_eq : s'.getReg .x25 = BitVec.ofNat 64 (openProofAddr + 32 * (touchedCaps positions).length)
  x27_eq : s'.getReg .x27 = BitVec.ofNat 64 positions.card
  twiddles : HasTwiddles (submission.image .opening) s'
  savedMask : s'.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) =
    BitVec.ofNat 64 (touchedMask positions)
  savedT : s'.getMem (BitVec.ofNat 64 (scratchState + offSavedT)) =
    BitVec.ofNat 64 (touchedCaps positions).length
  savedProofBase : s'.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase)) =
    s.getMem (BitVec.ofNat 64 (scratchState + offSavedProofBase))
  savedRound : s'.getMem (BitVec.ofNat 64 (scratchState + offSavedRound)) = BitVec.ofNat 64 0
  savedHalfMsg : s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfMsg)) = BitVec.ofNat 64 8
  savedHalfCode : s'.getMem (BitVec.ofNat 64 (scratchState + offSavedHalfCode)) = BitVec.ofNat 64 32
  savedCodeCur : s'.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeCur)) = BitVec.ofNat 64 2048
  savedCodeNext : s'.getMem (BitVec.ofNat 64 (scratchState + offSavedCodeNext)) = BitVec.ofNat 64 6144
  savedMTNext : s'.getMem (BitVec.ofNat 64 (scratchState + offSavedMTNext)) = BitVec.ofNat 64 7168
  y0_eq : ∀ cap (hc : cap < 16), readDigest s' (scratchY0 + 32 * cap) = (y ⟨cap, hc⟩).bits
  w0_eq : ∀ (vals : List GF256), vals.length = (touchedCaps positions).length → ∀ b : Fin 16,
    readDigest s' (scratchW0 + 32 * b.val) =
      (rdxWeight ((touchedCaps positions).zip vals)
        ⟨fsAbsorbCaps compress (cosetTreeRoot compress 0 (by omega) (bfEncode 0 y))
          (touchedMask positions) ((touchedCaps positions).map fun c => (y c).bits)⟩ b).bits
  c0_eq : ∀ idx (hidx : idx < 64),
    readDigest s' (scratchC0 + 32 * idx) = (bfEncode 0 y ⟨idx, hidx⟩).bits
  mt0_eq : ∀ u, 1 ≤ u → u < 64 →
    readDigest s' (scratchMT0 + 32 * u) = cosetNode compress 0 (by omega) (bfEncode 0 y) u
  rt_eq : readDigest s' (scratchState + offRT) = cosetTreeRoot compress 0 (by omega) (bfEncode 0 y)
  tr_eq : readDigest s' (scratchState + offTR) =
    fsAbsorbCaps compress (cosetTreeRoot compress 0 (by omega) (bfEncode 0 y))
      (touchedMask positions) ((touchedCaps positions).map fun c => (y c).bits)
  gam_eq : readDigest s' (scratchState + offGamma) =
    fsAbsorbCaps compress (cosetTreeRoot compress 0 (by omega) (bfEncode 0 y))
      (touchedMask positions) ((touchedCaps positions).map fun c => (y c).bits)
  proof_caps : ∀ k (hk : k < (touchedCaps positions).length),
    readDigest s' (openProofAddr + 32 * k) = (y ((touchedCaps positions).get ⟨k, hk⟩)).bits
  reg_pres : ∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
    r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x20 → r ≠ .x22 → r ≠ .x23 →
    r ≠ .x25 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r
  mem_outside : ∀ w : Word,
    (w.toNat < scratchCompress ∨ scratchState + 0x480 ≤ w.toNat) →
    (w.toNat < openProofAddr ∨ openProofAddr + 32 * (touchedCaps positions).length ≤ w.toNat) →
    s'.getMem w = s.getMem w

private theorem ne_ofNat_of_ne (a b : Nat) (hab : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h; have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hab this

/-- Full Mode 1 setup (`47 → 255`): computes touched mask, emits touched cap roots,
encodes `y` and builds `MT_0`, absorbs `(mask, rt, capRoots)` into Fiat–Shamir `gamma`,
computes randomizer weights `W0`, and initializes round loop pointers. -/
theorem execute_om1_setup {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) (compress : Compression)
    (hcomp : ∀ x, impl (.inr (.inl x)) = pure (compress x))
    (positions : Positions) (hpos : 0 < positions.card) (y : Fin 16 → GF256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * 47))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 scratchState)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 openTrapdoorAddr)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 scratchCompress)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 openIndicesAddr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 openProofAddr)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 positions.card)
    (htwid : HasTwiddles (submission.image .opening) s)
    (hidx : ∀ k (hk : k < positions.card),
      s.getMem (BitVec.ofNat 64 (openIndicesAddr + 8 * k)) =
        BitVec.ofNat 64 ((positions.sort (· ≤ ·))[k]'(by rw [Finset.length_sort]; exact hk)).val)
    (hcaps : ∀ cap (hc : cap < 16), readDigest s (openTrapdoorAddr + 512 + 32 * cap) = (y ⟨cap, hc⟩).bits)
    (hw0Zero : ∀ cap (hc : cap < 16), readDigest s (scratchW0 + 32 * cap) = (0 : GF256).bits) :
    let t := (touchedCaps positions).length
    ∃ s',
      Mode1SetupPost compress positions y s s' ∧
      simulateQ impl (execute (submission.image .opening) (om1SetupSteps positions.card t) s false) =
        pure ⟨.unfinished, s', om1SetupCycles positions.card t, om1SetupCalls t⟩ := by
  intro t
  have ht_le : t ≤ 16 := by
    change (touchedCaps positions).length ≤ 16
    rw [← capsOf_touchedPred]; exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
  -- Phase 1 [47 → 59]: mask
  rcases execute_om1_phase1 positions hpos s hpc hx3 hx24 hx27 hidx with
    ⟨s1, hs1_pc, hs1_x22, hs1_maskM, hs1_reg, hs1_mem, hs1_ex⟩
  -- Phase 2 [59 → 90]: caps
  rcases execute_om1_phase2 positions y s1 hs1_pc
    (by rw [hs1_reg .x3 (by decide) (by decide) (by decide) (by decide), hx3])
    (by rw [hs1_reg .x9 (by decide) (by decide) (by decide) (by decide), hx9])
    hs1_x22
    (by rw [hs1_reg .x25 (by decide) (by decide) (by decide) (by decide), hx25])
    (fun cap hc => by
      rw [readDigest_congr s1 s _ (fun j hj => hs1_mem _
        (ne_ofNat_of_ne _ _ (by unfold openTrapdoorAddr scratchState offSavedMask; omega)
          (by unfold openTrapdoorAddr; omega) (by unfold scratchState offSavedMask; omega)))]
      exact hcaps cap hc) with
    ⟨s2, hs2_pc, hs2_x25, hs2_savedT, hs2_y0, hs2_pf, hs2_reg, hs2_mem, hs2_ex⟩
  have hs2_twid : HasTwiddles (submission.image .opening) s2 := by
    have hdb : dataBase (submission.image .opening) = MEMORY_BYTES - 480 := by
      unfold dataBase
      have hlen : (submission.image .opening).data.length = 480 := twiddleData_length
      rw [hlen]; rfl
    have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hs2_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs1_reg .x2 (by decide) (by decide) (by decide) (by decide), htwid.1]
    · have htn : (BitVec.ofNat 64 (dataBase (submission.image .opening) + 8 * k)).toNat =
          MEMORY_BYTES - 480 + 8 * k := by
        rw [hdb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hs2_mem _ (Or.inr (by rw [htn]; unfold scratchY0; omega))
            (Or.inr (by rw [htn]; unfold openProofAddr; omega))
            (by rw [hdb]; exact ne_ofNat_of_ne _ _ (by unfold scratchState offSavedT; omega) (by omega) (by unfold scratchState offSavedT; omega)),
          hs1_mem _ (by rw [hdb]; exact ne_ofNat_of_ne _ _ (by unfold scratchState offSavedMask; omega) (by omega) (by unfold scratchState offSavedMask; omega))]
      exact htwid.2 k hk
  -- Phase 3 [90 → 116]: encode + MT0 + rt
  rcases execute_om1_phase3 impl compress hcomp y s2 hs2_twid hs2_pc
    (by rw [hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x3 (by decide) (by decide) (by decide) (by decide), hx3])
    (by rw [hs2_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x21 (by decide) (by decide) (by decide) (by decide), hx21])
    hs2_y0 with
    ⟨s3, hs3_pc, hs3_twid, hs3_c0, hs3_mt0, hs3_rt, hs3_reg, hs3_mem, hs3_ex⟩
  have hs3_mask : s3.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) =
      BitVec.ofNat 64 (touchedMask positions) := by
    have htn : (BitVec.ofNat 64 (scratchState + offSavedMask)).toNat = scratchState + offSavedMask := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedMask; omega)]
    rw [hs3_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchState offSavedMask; omega))
          (Or.inr (by rw [htn]; unfold scratchC0 scratchState offSavedMask; omega))
          (Or.inr (by rw [htn]; unfold scratchMT0 scratchState offSavedMask; omega))
          (Or.inr (by rw [htn]; unfold scratchState offRT offSavedMask; omega))
          (Or.inr (by rw [htn]; unfold scratchState offTmpA offSavedMask; omega))
          (ne_ofNat_of_ne _ _ (by unfold scratchState offSavedMask offSavedRA; omega) (by unfold scratchState offSavedMask; omega) (by unfold scratchState offSavedRA; omega))
          (ne_ofNat_of_ne _ _ (by unfold scratchState offSavedMask offSavedL; omega) (by unfold scratchState offSavedMask; omega) (by unfold scratchState offSavedL; omega))
          (ne_ofNat_of_ne _ _ (by unfold scratchState offSavedMask offSavedR; omega) (by unfold scratchState offSavedMask; omega) (by unfold scratchState offSavedR; omega)),
        hs2_mem _ (Or.inr (by rw [htn]; unfold scratchY0 scratchState offSavedMask; omega))
          (Or.inl (by rw [htn]; unfold openProofAddr scratchState offSavedMask; omega))
          (ne_ofNat_of_ne _ _ (by unfold scratchState offSavedMask offSavedT; omega) (by unfold scratchState offSavedMask; omega) (by unfold scratchState offSavedT; omega)),
        hs1_maskM]
  have hs3_y0 : ∀ cap (hc : cap < 16), readDigest s3 (scratchY0 + 32 * cap) = (y ⟨cap, hc⟩).bits := by
    intro cap hc
    rw [readDigest_congr s3 s2 _ (fun j hj => by
      have htn : (BitVec.ofNat 64 (scratchY0 + 32 * cap + 8 * j)).toNat = scratchY0 + 32 * cap + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]
      exact hs3_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchY0; omega))
        (Or.inl (by rw [htn]; unfold scratchC0 scratchY0; omega))
        (Or.inl (by rw [htn]; unfold scratchMT0 scratchY0; omega))
        (Or.inl (by rw [htn]; unfold scratchState offRT scratchY0; omega))
        (Or.inl (by rw [htn]; unfold scratchState offTmpA scratchY0; omega))
        (ne_ofNat_of_ne _ _ (by unfold scratchY0 scratchState offSavedRA; omega) (by unfold scratchY0; omega) (by unfold scratchState offSavedRA; omega))
        (ne_ofNat_of_ne _ _ (by unfold scratchY0 scratchState offSavedL; omega) (by unfold scratchY0; omega) (by unfold scratchState offSavedL; omega))
        (ne_ofNat_of_ne _ _ (by unfold scratchY0 scratchState offSavedR; omega) (by unfold scratchY0; omega) (by unfold scratchState offSavedR; omega)))]
    exact hs2_y0 cap hc
  -- Phase 4 [116 → 205]: Fiat–Shamir absorb
  let rt := cosetTreeRoot compress 0 (by omega) (bfEncode 0 y)
  rcases execute_om1_phase4 impl compress hcomp positions rt y s3 hs3_pc
    (by rw [hs3_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x3 (by decide) (by decide) (by decide) (by decide), hx3])
    (by rw [hs3_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs2_reg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x21 (by decide) (by decide) (by decide) (by decide), hx21])
    hs3_mask hs3_rt hs3_y0 with
    ⟨s4, hs4_pc, hs4_tr, hs4_gam, hs4_reg, hs4_mem, hs4_ex⟩
  let gamma : GF256 := ⟨readDigest s4 (scratchState + offGamma)⟩
  have hgam_eq : gamma = ⟨fsAbsorbCaps compress rt (touchedMask positions)
      ((touchedCaps positions).map fun c => (y c).bits)⟩ :=
    congrArg GF256.mk hs4_gam
  have hs4_mask : s4.getMem (BitVec.ofNat 64 (scratchState + offSavedMask)) =
      BitVec.ofNat 64 (touchedMask positions) := by
    have htn : (BitVec.ofNat 64 (scratchState + offSavedMask)).toNat = scratchState + offSavedMask := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedMask; omega)]
    rw [hs4_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchState offSavedMask; omega))
          (Or.inr (by rw [htn]; unfold scratchState offTR offSavedMask; omega))
          (Or.inr (by rw [htn]; unfold scratchState offGamma offSavedMask; omega)), hs3_mask]
  have hs4_w0Z : ∀ cap (hc : cap < 16), readDigest s4 (scratchW0 + 32 * cap) = (0 : GF256).bits := by
    intro cap hc
    rw [readDigest_congr s4 s _ (fun j hj => by
      have htn : (BitVec.ofNat 64 (scratchW0 + 32 * cap + 8 * j)).toNat = scratchW0 + 32 * cap + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchW0; omega)]
      rw [hs4_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchW0; omega))
            (Or.inl (by rw [htn]; unfold scratchState offTR scratchW0; omega))
            (Or.inl (by rw [htn]; unfold scratchState offGamma scratchW0; omega)),
          hs3_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchW0; omega))
            (Or.inl (by rw [htn]; unfold scratchC0 scratchW0; omega))
            (Or.inl (by rw [htn]; unfold scratchMT0 scratchW0; omega))
            (Or.inl (by rw [htn]; unfold scratchState offRT scratchW0; omega))
            (Or.inl (by rw [htn]; unfold scratchState offTmpA scratchW0; omega))
            (ne_ofNat_of_ne _ _ (by unfold scratchW0 scratchState offSavedRA; omega) (by unfold scratchW0; omega) (by unfold scratchState offSavedRA; omega))
            (ne_ofNat_of_ne _ _ (by unfold scratchW0 scratchState offSavedL; omega) (by unfold scratchW0; omega) (by unfold scratchState offSavedL; omega))
            (ne_ofNat_of_ne _ _ (by unfold scratchW0 scratchState offSavedR; omega) (by unfold scratchW0; omega) (by unfold scratchState offSavedR; omega)),
          hs2_mem _ (Or.inr (by rw [htn]; unfold scratchY0 scratchW0; omega))
            (Or.inl (by rw [htn]; unfold openProofAddr scratchW0; omega))
            (ne_ofNat_of_ne _ _ (by unfold scratchW0 scratchState offSavedT; omega) (by unfold scratchW0; omega) (by unfold scratchState offSavedT; omega)),
          hs1_mem _ (ne_ofNat_of_ne _ _ (by unfold scratchW0 scratchState offSavedMask; omega) (by unfold scratchW0; omega) (by unfold scratchState offSavedMask; omega))])]
    exact hw0Zero cap hc
  -- Phase 5 [205 → 255]: weights W0 + round init
  rcases execute_om1_phase5 positions gamma s4 hs4_pc
    (by rw [hs4_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs3_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs2_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs1_reg .x3 (by decide) (by decide) (by decide) (by decide), hx3])
    hs4_mask rfl hs4_w0Z with
    ⟨s5, hs5_pc, hs5_w0, hs5_R, hs5_HM, hs5_HC, hs5_CC, hs5_CN, hs5_MN, hs5_reg, hs5_mem, hs5_ex⟩
  -- Helper: s5 preserves any word outside scratchW0, offTmpD, and the 6 round-init slots
  have hs5_out : ∀ w : Word,
      (w.toNat < scratchW0 ∨ scratchW0 + 512 ≤ w.toNat) →
      (w.toNat < scratchState + offTmpD ∨ scratchState + offTmpD + 32 ≤ w.toNat) →
      (w.toNat < scratchState + offSavedRound ∨ scratchState + offSavedHalfCode + 8 ≤ w.toNat) →
      s5.getMem w = s4.getMem w := by
    intro w hW hD hR
    have hne : ∀ off, offSavedRound ≤ off → off ≤ offSavedHalfCode →
        w ≠ BitVec.ofNat 64 (scratchState + off) := by
      intro off h1 h2 heq
      have hlt : scratchState + off < 2 ^ 64 := by
        unfold scratchState; unfold offSavedHalfCode at h2; omega
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hR
      omega
    exact hs5_mem w hW hD
      (hne offSavedRound (by unfold offSavedRound; omega) (by unfold offSavedRound offSavedHalfCode; omega))
      (hne offSavedHalfMsg (by unfold offSavedRound offSavedHalfMsg; omega) (by unfold offSavedHalfMsg offSavedHalfCode; omega))
      (hne offSavedHalfCode (by unfold offSavedRound offSavedHalfCode; omega) (by unfold offSavedHalfCode; omega))
      (hne offSavedCodeCur (by unfold offSavedRound offSavedCodeCur; omega) (by unfold offSavedCodeCur offSavedHalfCode; omega))
      (hne offSavedCodeNext (by unfold offSavedRound offSavedCodeNext; omega) (by unfold offSavedCodeNext offSavedHalfCode; omega))
      (hne offSavedMTNext (by unfold offSavedRound offSavedMTNext; omega) (by unfold offSavedMTNext offSavedHalfCode; omega))
  -- Helper: full reg preservation
  have hreg_all : ∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x20 → r ≠ .x22 → r ≠ .x23 →
      r ≠ .x25 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s5.getReg r = s.getReg r := by
    intro r h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h23 h25 h28 h29 h30 h31
    rw [hs5_reg r h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h28 h29 h30 h31,
        hs4_reg r h5 h6 h7 h10 h11 h12 h13 h20 h22,
        hs3_reg r h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h20 h22 h23 h28 h29 h30 h31,
        hs2_reg r h6 h14 h15 h20 h23 h25,
        hs1_reg r h6 h7 h20 h22]
  -- Helper: memory preservation outside scratch [scratchCompress, scratchState + 0x480) and proof [openProofAddr, +32*t)
  have hmem_out : ∀ w : Word,
      (w.toNat < scratchCompress ∨ scratchState + 0x480 ≤ w.toNat) →
      (w.toNat < openProofAddr ∨ openProofAddr + 32 * t ≤ w.toNat) →
      s5.getMem w = s.getMem w := by
    intro w hS hP
    have hneS : ∀ off, off < 0x480 → w ≠ BitVec.ofNat 64 (scratchState + off) := by
      intro off hoff heq
      have htn : w.toNat = scratchState + off := by
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState; omega)]
      rcases hS with h | h <;> (unfold scratchCompress scratchState at *; omega)
    rcases hS with hLo | hHi
    · have hLo' : w.toNat < 256 := hLo
      rw [hs5_out w (Or.inl (by change w.toNat < 1024; omega))
            (Or.inl (by change w.toNat < 10240 + 0x1e0; omega))
            (Or.inl (by change w.toNat < 10240 + 0x320; omega)),
          hs4_mem w (Or.inl hLo)
            (Or.inl (by change w.toNat < 10240 + 0x0c0; omega))
            (Or.inl (by change w.toNat < 10240 + 0x020; omega)),
          hs3_mem w (Or.inl hLo)
            (Or.inl (by change w.toNat < 2048; omega))
            (Or.inl (by change w.toNat < 4096 + 32; omega))
            (Or.inl (by change w.toNat < 10240 + 0; omega))
            (Or.inl (by change w.toNat < 10240 + 0x180; omega))
            (hneS offSavedRA (by unfold offSavedRA; omega))
            (hneS offSavedL (by unfold offSavedL; omega))
            (hneS offSavedR (by unfold offSavedR; omega)),
          hs2_mem w (Or.inl (by change w.toNat < 512; omega)) hP
            (hneS offSavedT (by unfold offSavedT; omega)),
          hs1_mem w (hneS offSavedMask (by unfold offSavedMask; omega))]
    · have hHi' : 10240 + 0x480 ≤ w.toNat := hHi
      rw [hs5_out w (Or.inr (by change 1024 + 512 ≤ w.toNat; omega))
            (Or.inr (by change 10240 + 0x1e0 + 32 ≤ w.toNat; omega))
            (Or.inr (by change 10240 + 0x360 + 8 ≤ w.toNat; omega)),
          hs4_mem w (Or.inr (by change 256 + 64 ≤ w.toNat; omega))
            (Or.inr (by change 10240 + 0x0c0 + 32 ≤ w.toNat; omega))
            (Or.inr (by change 10240 + 0x020 + 32 ≤ w.toNat; omega)),
          hs3_mem w (Or.inr (by change 256 + 64 ≤ w.toNat; omega))
            (Or.inr (by change 2048 + 2048 ≤ w.toNat; omega))
            (Or.inr (by change 4096 + 2048 ≤ w.toNat; omega))
            (Or.inr (by change 10240 + 0 + 32 ≤ w.toNat; omega))
            (Or.inr (by change 10240 + 0x180 + 64 ≤ w.toNat; omega))
            (hneS offSavedRA (by unfold offSavedRA; omega))
            (hneS offSavedL (by unfold offSavedL; omega))
            (hneS offSavedR (by unfold offSavedR; omega)),
          hs2_mem w (Or.inr (by change 512 + 512 ≤ w.toNat; omega)) hP
            (hneS offSavedT (by unfold offSavedT; omega)),
          hs1_mem w (hneS offSavedMask (by unfold offSavedMask; omega))]
  refine ⟨s5, ⟨hs5_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs5_R, hs5_HM, hs5_HC, hs5_CC, hs5_CN,
    hs5_MN, ?_, by simpa only [hgam_eq] using hs5_w0, ?_, ?_, ?_, ?_, ?_, ?_, hreg_all, hmem_out⟩, ?_⟩
  · rw [hreg_all .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
  · rw [hreg_all .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx9]
  · rw [hreg_all .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx21]
  · rw [hreg_all .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx24]
  · rw [hs5_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs4_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs3_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs2_x25]
  · rw [hreg_all .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx27]
  · have hdb : dataBase (submission.image .opening) = MEMORY_BYTES - 480 := by
      unfold dataBase
      have hlen : (submission.image .opening).data.length = 480 := twiddleData_length
      rw [hlen]; rfl
    have hMB : MEMORY_BYTES = 2 ^ 36 := rfl
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hs5_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4_reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs3_twid.1]
    · have htn : (BitVec.ofNat 64 (dataBase (submission.image .opening) + 8 * k)).toNat =
          MEMORY_BYTES - 480 + 8 * k := by
        rw [hdb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hs5_out _ (Or.inr (by rw [htn]; unfold scratchW0; omega))
            (Or.inr (by rw [htn]; unfold scratchState offTmpD; omega))
            (Or.inr (by rw [htn]; unfold scratchState offSavedHalfCode; omega)),
          hs4_mem _ (Or.inr (by rw [htn]; unfold scratchCompress; omega))
            (Or.inr (by rw [htn]; unfold scratchState offTR; omega))
            (Or.inr (by rw [htn]; unfold scratchState offGamma; omega))]
      exact hs3_twid.2 k hk
  · have htn : (BitVec.ofNat 64 (scratchState + offSavedMask)).toNat = scratchState + offSavedMask := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedMask; omega)]
    rw [hs5_out _ (Or.inr (by rw [htn]; unfold scratchW0 scratchState offSavedMask; omega))
          (Or.inr (by rw [htn]; unfold offTmpD offSavedMask; omega))
          (Or.inl (by rw [htn]; unfold offSavedMask offSavedRound; omega)), hs4_mask]
  · have htn : (BitVec.ofNat 64 (scratchState + offSavedT)).toNat = scratchState + offSavedT := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedT; omega)]
    rw [hs5_out _ (Or.inr (by rw [htn]; unfold scratchW0 scratchState offSavedT; omega))
          (Or.inr (by rw [htn]; unfold offTmpD offSavedT; omega))
          (Or.inl (by rw [htn]; unfold offSavedT offSavedRound; omega)),
        hs4_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchState offSavedT; omega))
          (Or.inr (by rw [htn]; unfold offTR offSavedT; omega))
          (Or.inr (by rw [htn]; unfold offGamma offSavedT; omega)),
        hs3_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchState offSavedT; omega))
          (Or.inr (by rw [htn]; unfold scratchC0 scratchState offSavedT; omega))
          (Or.inr (by rw [htn]; unfold scratchMT0 scratchState offSavedT; omega))
          (Or.inr (by rw [htn]; unfold offRT offSavedT; omega))
          (Or.inr (by rw [htn]; unfold offTmpA offSavedT; omega))
          (ne_ofNat_of_ne _ _ (by unfold scratchState offSavedT offSavedRA; omega) (by unfold scratchState offSavedT; omega) (by unfold scratchState offSavedRA; omega))
          (ne_ofNat_of_ne _ _ (by unfold scratchState offSavedT offSavedL; omega) (by unfold scratchState offSavedT; omega) (by unfold scratchState offSavedL; omega))
          (ne_ofNat_of_ne _ _ (by unfold scratchState offSavedT offSavedR; omega) (by unfold scratchState offSavedT; omega) (by unfold scratchState offSavedR; omega)),
        hs2_savedT]
  · have htn : (BitVec.ofNat 64 (scratchState + offSavedProofBase)).toNat = scratchState + offSavedProofBase := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offSavedProofBase; omega)]
    rw [hs5_out _ (Or.inr (by rw [htn]; unfold scratchW0 scratchState offSavedProofBase; omega))
          (Or.inr (by rw [htn]; unfold offTmpD offSavedProofBase; omega))
          (Or.inl (by rw [htn]; unfold offSavedProofBase offSavedRound; omega)),
        hs4_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchState offSavedProofBase; omega))
          (Or.inr (by rw [htn]; unfold offTR offSavedProofBase; omega))
          (Or.inr (by rw [htn]; unfold offGamma offSavedProofBase; omega)),
        hs3_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchState offSavedProofBase; omega))
          (Or.inr (by rw [htn]; unfold scratchC0 scratchState offSavedProofBase; omega))
          (Or.inr (by rw [htn]; unfold scratchMT0 scratchState offSavedProofBase; omega))
          (Or.inr (by rw [htn]; unfold offRT offSavedProofBase; omega))
          (Or.inr (by rw [htn]; unfold offTmpA offSavedProofBase; omega))
          (ne_ofNat_of_ne _ _ (by unfold scratchState offSavedProofBase offSavedRA; omega) (by unfold scratchState offSavedProofBase; omega) (by unfold scratchState offSavedRA; omega))
          (ne_ofNat_of_ne _ _ (by unfold scratchState offSavedProofBase offSavedL; omega) (by unfold scratchState offSavedProofBase; omega) (by unfold scratchState offSavedL; omega))
          (ne_ofNat_of_ne _ _ (by unfold scratchState offSavedProofBase offSavedR; omega) (by unfold scratchState offSavedProofBase; omega) (by unfold scratchState offSavedR; omega)),
        hs2_mem _ (Or.inr (by rw [htn]; unfold scratchY0 scratchState offSavedProofBase; omega))
          (Or.inl (by rw [htn]; unfold scratchState offSavedProofBase openProofAddr; omega))
          (ne_ofNat_of_ne _ _ (by unfold scratchState offSavedProofBase offSavedT; omega) (by unfold scratchState offSavedProofBase; omega) (by unfold scratchState offSavedT; omega)),
        hs1_mem _ (ne_ofNat_of_ne _ _ (by unfold scratchState offSavedProofBase offSavedMask; omega) (by unfold scratchState offSavedProofBase; omega) (by unfold scratchState offSavedMask; omega))]
  · intro cap hc
    rw [readDigest_congr s5 s3 _ (fun j hj => by
      have htn : (BitVec.ofNat 64 (scratchY0 + 32 * cap + 8 * j)).toNat = scratchY0 + 32 * cap + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchY0; omega)]
      rw [hs5_out _ (Or.inl (by rw [htn]; unfold scratchY0 scratchW0; omega))
            (Or.inl (by rw [htn]; unfold scratchY0 scratchState offTmpD; omega))
            (Or.inl (by rw [htn]; unfold scratchY0 scratchState offSavedRound; omega)),
          hs4_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchY0; omega))
            (Or.inl (by rw [htn]; unfold scratchY0 scratchState offTR; omega))
            (Or.inl (by rw [htn]; unfold scratchY0 scratchState offGamma; omega))])]
    exact hs3_y0 cap hc
  · intro idx hidx
    rw [readDigest_congr s5 s3 _ (fun j hj => by
      have htn : (BitVec.ofNat 64 (scratchC0 + 32 * idx + 8 * j)).toNat = scratchC0 + 32 * idx + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchC0; omega)]
      rw [hs5_out _ (Or.inr (by rw [htn]; unfold scratchW0 scratchC0; omega))
            (Or.inl (by rw [htn]; unfold scratchC0 scratchState offTmpD; omega))
            (Or.inl (by rw [htn]; unfold scratchC0 scratchState offSavedRound; omega)),
          hs4_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchC0; omega))
            (Or.inl (by rw [htn]; unfold scratchC0 scratchState offTR; omega))
            (Or.inl (by rw [htn]; unfold scratchC0 scratchState offGamma; omega))])]
    exact hs3_c0 idx hidx
  · intro u hu1 hu64
    rw [readDigest_congr s5 s3 _ (fun j hj => by
      have htn : (BitVec.ofNat 64 (scratchMT0 + 32 * u + 8 * j)).toNat = scratchMT0 + 32 * u + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchMT0; omega)]
      rw [hs5_out _ (Or.inr (by rw [htn]; unfold scratchW0 scratchMT0; omega))
            (Or.inl (by rw [htn]; unfold scratchMT0 scratchState offTmpD; omega))
            (Or.inl (by rw [htn]; unfold scratchMT0 scratchState offSavedRound; omega)),
          hs4_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchMT0; omega))
            (Or.inl (by rw [htn]; unfold scratchMT0 scratchState offTR; omega))
            (Or.inl (by rw [htn]; unfold scratchMT0 scratchState offGamma; omega))])]
    exact hs3_mt0 u hu1 hu64
  · rw [readDigest_congr s5 s3 _ (fun j hj => by
      have htn : (BitVec.ofNat 64 (scratchState + offRT + 8 * j)).toNat = scratchState + offRT + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offRT; omega)]
      rw [hs5_out _ (Or.inr (by rw [htn]; unfold scratchW0 scratchState offRT; omega))
            (Or.inl (by rw [htn]; unfold offRT offTmpD; omega))
            (Or.inl (by rw [htn]; unfold offRT offSavedRound; omega)),
          hs4_mem _ (Or.inr (by rw [htn]; unfold scratchCompress scratchState offRT; omega))
            (Or.inl (by rw [htn]; unfold offRT offTR; omega))
            (Or.inl (by rw [htn]; unfold offRT offGamma; omega))])]
    exact hs3_rt
  · rw [readDigest_congr s5 s4 _ (fun j hj => by
      have htn : (BitVec.ofNat 64 (scratchState + offTR + 8 * j)).toNat = scratchState + offTR + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offTR; omega)]
      exact hs5_out _ (Or.inr (by rw [htn]; unfold scratchW0 scratchState offTR; omega))
        (Or.inl (by rw [htn]; unfold offTR offTmpD; omega))
        (Or.inl (by rw [htn]; unfold offTR offSavedRound; omega)))]
    exact hs4_tr
  · rw [readDigest_congr s5 s4 _ (fun j hj => by
      have htn : (BitVec.ofNat 64 (scratchState + offGamma + 8 * j)).toNat = scratchState + offGamma + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scratchState offGamma; omega)]
      exact hs5_out _ (Or.inr (by rw [htn]; unfold scratchW0 scratchState offGamma; omega))
        (Or.inl (by rw [htn]; unfold offGamma offTmpD; omega))
        (Or.inl (by rw [htn]; unfold offGamma offSavedRound; omega)))]
    exact hs4_gam
  · intro k hk
    rw [readDigest_congr s5 s2 _ (fun j hj => by
      have htn : (BitVec.ofNat 64 (openProofAddr + 32 * k + 8 * j)).toNat = openProofAddr + 32 * k + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold openProofAddr; omega)]
      rw [hs5_out _ (Or.inr (by rw [htn]; unfold scratchW0 openProofAddr; omega))
            (Or.inr (by rw [htn]; unfold scratchState offTmpD openProofAddr; omega))
            (Or.inr (by rw [htn]; unfold scratchState offSavedHalfCode openProofAddr; omega)),
          hs4_mem _ (Or.inr (by rw [htn]; unfold scratchCompress openProofAddr; omega))
            (Or.inr (by rw [htn]; unfold scratchState offTR openProofAddr; omega))
            (Or.inr (by rw [htn]; unfold scratchState offGamma openProofAddr; omega)),
          hs3_mem _ (Or.inr (by rw [htn]; unfold scratchCompress openProofAddr; omega))
            (Or.inr (by rw [htn]; unfold scratchC0 openProofAddr; omega))
            (Or.inr (by rw [htn]; unfold scratchMT0 openProofAddr; omega))
            (Or.inr (by rw [htn]; unfold scratchState offRT openProofAddr; omega))
            (Or.inr (by rw [htn]; unfold scratchState offTmpA openProofAddr; omega))
            (ne_ofNat_of_ne _ _ (by unfold openProofAddr scratchState offSavedRA; omega) (by unfold openProofAddr; omega) (by unfold scratchState offSavedRA; omega))
            (ne_ofNat_of_ne _ _ (by unfold openProofAddr scratchState offSavedL; omega) (by unfold openProofAddr; omega) (by unfold scratchState offSavedL; omega))
            (ne_ofNat_of_ne _ _ (by unfold openProofAddr scratchState offSavedR; omega) (by unfold openProofAddr; omega) (by unfold scratchState offSavedR; omega))])]
    exact hs2_pf k hk
  · have hs5_sim : simulateQ impl (execute (submission.image .opening) (om1W0InitSteps t) s4 false) =
        pure ⟨.unfinished, s5, om1W0InitSteps t, 0⟩ := by rw [hs5_ex, simulateQ_pure]
    have h45 := sim_execute_compose_eq impl (submission.image .opening) (om1FsSteps t) (om1W0InitSteps t)
      s3 s4 s5 .unfinished (om1FsCycles t) (1 + t) (om1W0InitSteps t) 0 hs4_ex hs5_sim
    have h345 := sim_execute_compose_eq impl (submission.image .opening) om1EncodeTreeSteps _
      s2 s3 s5 .unfinished om1EncodeTreeCycles 63 _ _ hs3_ex h45
    have h2345 := sim_execute_compose_pure impl (submission.image .opening) (om1CapsSteps t) _
      s1 s2 s5 .unfinished (om1CapsSteps t) _ _ hs2_ex h345
    have h12345 := sim_execute_compose_pure impl (submission.image .opening) (om1MaskSteps positions.card) _
      s s1 s5 .unfinished (om1MaskSteps positions.card) _ _ hs1_ex h2345
    have hst : om1SetupSteps positions.card t =
        om1MaskSteps positions.card + (om1CapsSteps t + (om1EncodeTreeSteps + (om1FsSteps t + om1W0InitSteps t))) := by
      unfold om1SetupSteps; omega
    have hcy : om1MaskSteps positions.card + (om1CapsSteps t + (om1EncodeTreeCycles + (om1FsCycles t + om1W0InitSteps t))) =
        om1SetupCycles positions.card t := by
      unfold om1SetupCycles; omega
    have hca : 63 + (1 + t + 0) = om1SetupCalls t := by unfold om1SetupCalls; omega
    rw [hst, h12345, hcy, hca]

end CommitGolfCandidate.OpeningSetup
