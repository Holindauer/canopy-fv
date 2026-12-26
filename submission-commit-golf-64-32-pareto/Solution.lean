import CommitGolfCandidate.Properties
import CommitGolfCandidate.CanopyHonest
import CommitGolfCandidate.CanopyBinding
import CommitGolfCandidate.CanopyHiding
import CommitGolf.Artifact

/-! Certified Phase 2 Canopy Sumcheck-VCR + BaseFold vector commitment submission for
`commit-golf-64-32-pareto`. Every requirement below is proved directly for the delivered
RV64IM machine images: salted height-20 bottom Merkle forest (`heap[16..31]`), 16-cap
BaseFold / Reed-Solomon rate-1/4 encoding over `GF(2^256)` (`16 -> 64`), 4-round
Sumcheck-VCR + BaseFold upper proof with 350 Fiat-Shamir coset queries (Mode 1 for
`|Q| >= 32`, raw cap roots in Mode 0 for `1 <= |Q| < 32`), and exact batch opening size
`299,712` bytes. The comparator replays this theorem against the fixed challenge statement. -/
namespace CommitGolf.Challenge

def submission : CommitGolf.Submission := CommitGolfCandidate.submission

set_option maxRecDepth 100000 in
theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := by
  rfl

theorem certificate : CommitGolf.Certificate submission 299712 3960257368 2222089 where
  admission := CommitGolfCandidate.submission_admission
  machineSuccess := CommitGolfCandidate.CanopyHonest.submission_machine_success
  termination := CommitGolfCandidate.CanopyHonest.submission_termination
  completeness := CommitGolfCandidate.CanopyHonest.submission_completeness
  honestBudgets := CommitGolfCandidate.CanopyHonest.submission_honest_budgets
  proofSize := CommitGolfCandidate.CanopyHonest.submission_proof_size
  proverCycles := CommitGolfCandidate.CanopyHonest.submission_prover_cycles
  binding := CommitGolfCandidate.CanopyBinding.submission_binding
  hidingProperty := CommitGolfCandidate.CanopyHiding.submission_hiding

end CommitGolf.Challenge
