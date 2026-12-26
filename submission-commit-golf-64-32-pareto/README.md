# Canopy Sumcheck-VCR + BaseFold Submission (`commit-golf-64-32-pareto`)

This submission formalizes the **Phase 2 Canopy Sumcheck-VCR + BaseFold** vector
commitment scheme in Lean 4 and delivers certified RV64IM machine images (`commit`,
`opening`, `check`) against the `commit-golf-64-32-pareto` contract (64→32-byte
compression at 8 cycles, 30-cycle permutation, 120-bit adaptive binding and hiding).

## Scheme Architecture

1. **Salted Bottom Merkle Forest (`h = 20`)**:
   Each of the \(2^{24}\) leaves absorbs eight 32-byte message blocks starting from a
   fresh 32-byte private salt. Bottom-forest internal nodes compress pairs of child
   digests up to level 4, producing 16 subtree cap roots `heap[16..31]`.
2. **BaseFold / Reed–Solomon Rate-1/4 Encoding (`16 → 64`) over \(\mathrm{GF}(2^{256})\)**:
   The 16 cap roots are interpreted as elements of
   \(\mathrm{GF}(2^{256}) \cong \mathbb{F}_2[x]/(x^{256} + x^{10} + x^5 + x^2 + 1)\)
   and encoded via the 4-layer additive FFT / BaseFold encoder (`bfEncode 0`) into a
   64-symbol Reed–Solomon codeword. Its 32 coset pairs are hashed in a 63-node binary
   coset Merkle tree (`cosetTreeRoot 0`) whose root is the 32-byte commitment.
3. **Adaptive Two-Mode Opening & Verification**:
   - **Empty opening (`|Q| = 0`)**: emits 0 bytes.
   - **Mode 0 (`1 ≤ |Q| < 32`)**: emits the 16 cap roots (512 bytes) followed by `|Q|`
     per-position bottom records of 672 bytes each (32-byte salt + 20 bottom-subtree
     sibling digests).
   - **Mode 1 (`|Q| ≥ 32`)**: emits `t ≤ 16` touched cap roots, a 4-round Fiat–Shamir
     Sumcheck-VCR + BaseFold folding transcript (12 header digests + 350 coset query
     openings across levels 0–3, 608 bytes each), and `|Q|` bottom opening records of
     672 bytes each. For 128 openings touching all 16 caps, the proof is `299,712` bytes.

## Certified Bounds (128 Openings)

| Metric | Certified Claim |
| --- | ---: |
| Proof bytes (`proofBytes`) | **299,712** |
| Commitment cycles (`commitCycles`) | **3,960,257,368** |
| Opening cycles (`openingCycles`) | **2,222,089** |

## Key Formalization Modules (`CommitGolfCandidate/`)

- `CanopyField.lean`, `CanopyBaseFoldRS.lean`, `CanopyProximity.lean`, `CanopySumcheck.lean`, `CanopyVCRSpec.lean`:
  \(\mathrm{GF}(2^{256})\) field laws, rate-1/4 BaseFold/RS encoding, correlated-agreement proximity bound,
  4-round Sumcheck-VCR soundness, and full upper-layer prover/verifier specification.
- `Programs.lean`, `Properties.lean`, `CommitExec.lean`, `Opening*.lean`, `Check*.lean`, `CanopyHonest.lean`:
  RV64IM machine images (`commit`, `opening`, `check`), admission, termination, exact cycle/query budgets,
  completeness, and proof-size proofs.
- `CanopyROMTrace.lean`, `CanopyROMSoundness.lean`, `CanopyBinding.lean`:
  120-bit adaptive **Binding** proof combining BaseFold + Sumcheck-VCR Fiat–Shamir ROM soundness with
  Merkle collision extraction (`CanopyBinding.submission_binding`).
- `Hiding*.lean`, `CanopyHiding.lean`:
  120-bit adaptive two-stage **Hiding** proof over the complete Phase 2 Canopy transcript
  (`CanopyHiding.submission_hiding`).

## Verification

From the `commit.golf` repository root:

```sh
python3 verifier/check_submission.py submission-commit-golf-64-32-pareto
```

And to replay the full certificate through the Lean `comparator`:

```sh
python3 verifier/verify.py --local submission-commit-golf-64-32-pareto --track commit-golf-64-32-pareto
```
