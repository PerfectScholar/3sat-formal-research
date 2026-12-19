import ResidualConditionalHornGroupedAffineQuotientRecursionComponentAutarky
import ResidualConditionalHornGroupedAffineQuotientRecursionCompactAutarkyControls
import ResidualSeedAutarkyCompactComponentControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.ComponentAutarkyPreprocess.Controls

open Cslib.Logic.PL Cslib.Complexity
open SeedAutarky.Compact.Components.Controls (linked paid_old paid_clears unpaid_stays_connected)
open SeedAutarky.Compact.Controls (repairable)

set_option maxRecDepth 42000
set_option maxHeartbeats 18000000

theorem paid_previous_stage :
    CompactAutarkyPreprocess.reduce (linked true) = repairable ∧
    (selected repairable).length = 3 ∧ TwoSAT.solve (frame repairable) = false := by
  have pure : PureSweep.normalize (linked true) = linked true := by decide +kernel
  have previous : CompactAutarkyPreprocess.reduce (linked true) = repairable := by
    simp only [CompactAutarkyPreprocess.reduce,pure,SeedAutarky.Compact.step,paid_old.1,
      Option.elim_none,paid_old.2]
  have ⟨_,_,count,no⟩ := CompactAutarkyPreprocess.Controls.repairable_old_stage
  exact ⟨previous,count,no⟩

theorem paid_run :
    (requests (linked true)).isEmpty = true ∧ run 0 (linked true) = some true := by
  have pure : PureSweep.normalize (linked true) = linked true := by decide +kernel
  have cleared : reduce (linked true) = [] := by simpa only [reduce,pure] using paid_clears
  constructor
  · change (Components.splitRequests (reduce (linked true))).isEmpty = true
    exact (congrArg (fun f => (Components.splitRequests f).isEmpty) cleared).trans rfl
  · change (if (linked true).all (fun r => decide (r.length ≤ 3)) then
      Components.splitStage (fun _ => none) (reduce (linked true)) else none) = some true
    have valid : (linked true).all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
    rw [ite_eq_left valid,cleared]
    rfl

theorem unpaid_reduce : reduce (linked false) = linked false := by
  have pure : PureSweep.normalize (linked false) = linked false := by decide +kernel
  simpa only [reduce,pure] using unpaid_stays_connected.2.2

#print axioms paid_previous_stage
#print axioms paid_run
#print axioms unpaid_reduce

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.ComponentAutarkyPreprocess.Controls
