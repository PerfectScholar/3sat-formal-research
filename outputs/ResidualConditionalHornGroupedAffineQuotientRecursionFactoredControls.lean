import ResidualConditionalHornGroupedAffineQuotientRecursionFactored
import ResidualConditionalHornGroupedAffineQuotientRecursionSharedControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts)

set_option maxRecDepth 26000
set_option maxHeartbeats 6900000

def twoGates : Rows := Shared.Controls.twoGates
def linked : Rows := twoGates ++ [[(0,true),(3,true)]]
def inconsistent : Rows := twoGates ++ [[(6,true)],[(6,false)]]

theorem disjoint_comparison :
    (parts twoGates).length = 2 ∧ (requests twoGates).length = 2 ∧
    (splitRequests twoGates).isEmpty = true ∧ run 0 twoGates = some true := by decide +kernel

theorem connected_comparison :
    (parts linked).length = 1 ∧ solve linked = true := by
  refine ⟨by decide +kernel,(solve_exact _).mpr ?_⟩
  have width : ∀ r ∈ linked,r.length ≤ 3 := by decide +kernel
  exact ⟨width,⟨(9 : Nat).testBit,by decide +kernel⟩⟩

theorem one_false_component_refutes :
    (parts inconsistent).length = 3 ∧ (splitRequests inconsistent).isEmpty = true ∧
    run 0 inconsistent = some false := by decide +kernel

theorem empty_cases : run 0 [] = some true ∧ run 0 [[]] = some false := by decide +kernel

#print axioms disjoint_comparison
#print axioms connected_comparison
#print axioms one_false_component_refutes
#print axioms empty_cases

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.Controls
