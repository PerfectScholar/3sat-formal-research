import ResidualConditionalHornGroupedAffineQuotientRecursionCoverSearch
import ResidualSeedAutarkyCompactCoverSearchControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.CoverSearchPreprocess.Controls

open Cslib.Logic.PL Cslib.Complexity
open SeedAutarky.Compact.Paired.CoverSearch.Controls (twiceParity)

set_option maxRecDepth 42000
set_option maxHeartbeats 28000000

theorem twiceParity_previous :
    PairedAutarkyPreprocess.reduce twiceParity = twiceParity ∧
    (selected twiceParity).length = 8 ∧ TwoSAT.solve (frame twiceParity) = false := by
  decide +kernel

theorem twiceParity_cleared : reduce twiceParity = [] := by
  decide +kernel

theorem twiceParity_run :
    (requests twiceParity).isEmpty = true ∧ run 0 twiceParity = some true := by
  constructor
  · change (Components.splitRequests (reduce twiceParity)).isEmpty = true
    rw [twiceParity_cleared]
    rfl
  · change (if twiceParity.all (fun r => decide (r.length ≤ 3)) then
      Components.splitStage (fun _ => none) (reduce twiceParity) else none) = some true
    have valid : twiceParity.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
    rw [ite_eq_left valid,twiceParity_cleared]
    rfl

#print axioms twiceParity_previous
#print axioms twiceParity_cleared
#print axioms twiceParity_run

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.CoverSearchPreprocess.Controls
