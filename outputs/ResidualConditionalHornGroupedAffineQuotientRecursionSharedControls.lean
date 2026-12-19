import ResidualConditionalHornGroupedAffineQuotientRecursionShared
import ResidualConditionalHornGroupedAffineQuotientRecursionControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 33000
set_option maxHeartbeats 6500000

def twoGates : Rows := Recursion.Controls.twoGates

def firstChild : Rows := AffineCertificate.rows (3,4,5,true)
def secondChild : Rows := AffineCertificate.rows (0,1,2,true)

def twoGateJobs : Jobs := classify (agenda twoGates (selected twoGates))

theorem gate_request_counts :
    (pending twoGateJobs).length = 8 ∧ (keys twoGateJobs).length = 2 ∧
    (pending twoGateJobs).count firstChild = 4 ∧ (keys twoGateJobs).count firstChild = 1 ∧
    (pending twoGateJobs).count secondChild = 4 ∧ (keys twoGateJobs).count secondChild = 1 := by
  decide +kernel

theorem no_reply_transcript_needs_two_keys (seen : List Rows)
    (determines : NullTranscriptDetermines twoGateJobs seen) : 2 ≤ seen.length := by
  rw [← gate_request_counts.2.1]
  exact necessary_queries determines

def closedJobs : Jobs := classify (agenda HeadCover.Controls.allReject (selected HeadCover.Controls.allReject))

theorem resolved_needs_no_calls :
    (keys closedJobs).isEmpty = true ∧
    (batch (fun _ => some true) closedJobs).all rejects = true := by decide +kernel

theorem cached_layer_accepts : run 1 twoGates = some true := by decide +kernel

theorem cached_solver_refutes_opposite :
    solve Recursion.Controls.opposite = false :=
  (solve_eq _).trans Recursion.Controls.solver_refutes_opposite_parity

#print axioms gate_request_counts
#print axioms no_reply_transcript_needs_two_keys
#print axioms resolved_needs_no_calls
#print axioms cached_layer_accepts
#print axioms cached_solver_refutes_opposite

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Controls
