import ResidualConditionalHornGroupedAffineQuotientRecursionPairedAutarky
import ResidualSeedAutarkyCompactPairedControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.PairedAutarkyPreprocess.Controls

open Cslib.Logic.PL Cslib.Complexity
open SeedAutarky.Compact.Paired.Controls (parity parity_erased)

set_option maxRecDepth 42000
set_option maxHeartbeats 18000000

theorem parity_previous :
    ComponentAutarkyPreprocess.reduce parity = parity ∧
    (selected parity).length = 4 ∧ TwoSAT.solve (frame parity) = false := by
  decide +kernel

theorem parity_run :
    (requests parity).isEmpty = true ∧ run 0 parity = some true := by
  have pure : PureSweep.normalize parity = parity := by decide +kernel
  have cleared : reduce parity = [] := by simpa only [reduce,pure] using parity_erased
  constructor
  · change (Components.splitRequests (reduce parity)).isEmpty = true
    exact (congrArg (fun f => (Components.splitRequests f).isEmpty) cleared).trans rfl
  · change (if parity.all (fun r => decide (r.length ≤ 3)) then
      Components.splitStage (fun _ => none) (reduce parity) else none) = some true
    have valid : parity.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
    rw [ite_eq_left valid,cleared]
    rfl

#print axioms parity_previous
#print axioms parity_run

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.PairedAutarkyPreprocess.Controls
