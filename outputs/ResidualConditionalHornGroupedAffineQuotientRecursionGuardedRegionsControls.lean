import ResidualConditionalHornGroupedAffineQuotientRecursionGuardedRegions
import ResidualSeedAutarkyCompactGuardedRegionsControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.GuardedRegionsPreprocess.Controls

open Cslib.Logic.PL Cslib.Complexity


open SeedAutarky.Compact.GuardedRegions.Controls (linkedFixture linked_clears_before_fallback)

set_option maxRecDepth 18500
set_option maxHeartbeats 2600000

private theorem normalize_of_unchanged {f : Rows} (once : PureSweep.sweep f = f) :
    PureSweep.normalize f = f := by
  have stable : PureSweep.BothSigns (PureSweep.sweep f) := by
    rw [once]
    exact PureSweep.both_of_sweep_eq once
  exact (PureSweep.normalize_eq_of_sweep_both stable).trans once

private theorem empty_run {f : Rows} (valid : f.all (fun r => decide (r.length ≤ 3)) = true)
    (cleared : reduce f = []) : (requests f).isEmpty = true ∧ run 0 f = some true := by
  constructor
  · change (Components.splitRequests (reduce f)).isEmpty = true
    rw [cleared]
    rfl
  · change (if f.all (fun r => decide (r.length ≤ 3)) then
      Components.splitStage (fun _ => none) (reduce f) else none) = some true
    rw [ite_eq_left valid,cleared]
    rfl

theorem linked_run_zero : (requests linkedFixture).isEmpty = true ∧ run 0 linkedFixture = some true := by
  have kept : linkedFixture.all (PureSweep.keep linkedFixture) = true := by decide +kernel
  have pure : PureSweep.normalize linkedFixture = linkedFixture :=
    normalize_of_unchanged (List.filter_eq_self.mpr (List.all_eq_true.mp kept))
  have clear : reduce linkedFixture = [] := by
    unfold reduce
    rw [pure]
    exact linked_clears_before_fallback.2
  exact empty_run (by decide +kernel) clear

#print axioms linked_run_zero

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.GuardedRegionsPreprocess.Controls





