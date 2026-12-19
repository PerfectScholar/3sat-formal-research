import ResidualConditionalHornGroupedAffineQuotientRecursionAutarky
import ResidualConditionalHornGroupedAffineQuotientRecursionBalancedHub

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.AutarkyPreprocess.Controls

open Cslib.Logic.PL Cslib.Complexity
open PurePreprocess.BalancedHub (balanced exampleInput)
open ResidualMass (cube mass)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)

set_option maxRecDepth 35000
set_option maxHeartbeats 9500000

theorem preprocess_balanced {names : List Nat} (away : 0 ∉ names) :
    reduce (balanced names) ⊆ names.flatMap cube := by
  rw [reduce,PurePreprocess.BalancedHub.pure_fixed]
  exact PurePreprocess.BalancedHub.erase_removes_connections away

theorem balanced_control :
    (parts exampleInput).length = 1 ∧
    (parts (reduce exampleInput)).length = 3 ∧
    (requests exampleInput).isEmpty = true ∧
    run 0 exampleInput = some true := by decide +kernel

#eval ((PurePreprocess.requests exampleInput).length,mass (PurePreprocess.requests exampleInput))

#print axioms preprocess_balanced
#print axioms balanced_control

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.AutarkyPreprocess.Controls
