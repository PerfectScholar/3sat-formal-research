import ResidualConditionalHornGroupedAffineQuotientRecursionRegionalProjection
import ResidualSeedAutarkyCompactRegionalControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.RegionalProjectionPreprocess.Controls

open Cslib.Logic.PL Cslib.Complexity
open SeedAutarky.Compact.Paired.CoverSearch.Controls (thriceNAE)
open SeedAutarky.Compact.Paired.RegionalProjection.Controls (thrice_cleared)

set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

private theorem empty_run {f : Rows}
    (valid : f.all (fun r => decide (r.length ≤ 3)) = true) (cleared : reduce f = []) :
    (requests f).isEmpty = true ∧ run 0 f = some true := by
  constructor
  · change (Components.splitRequests (reduce f)).isEmpty = true
    rw [cleared]
    rfl
  · change (if f.all (fun r => decide (r.length ≤ 3)) then
      Components.splitStage (fun _ => none) (reduce f) else none) = some true
    rw [ite_eq_left valid,cleared]
    rfl

private theorem normalize_of_unchanged {f : Rows} (once : PureSweep.sweep f = f) :
    PureSweep.normalize f = f := by
  have stable : PureSweep.BothSigns (PureSweep.sweep f) := by
    rw [once]
    exact PureSweep.both_of_sweep_eq once
  exact (PureSweep.normalize_eq_of_sweep_both stable).trans once

theorem thrice_run :
    (requests thriceNAE).isEmpty = true ∧ run 0 thriceNAE = some true := by
  have kept : thriceNAE.all (PureSweep.keep thriceNAE) = true := by decide +kernel
  have pure : PureSweep.normalize thriceNAE = thriceNAE :=
    normalize_of_unchanged (List.filter_eq_self.mpr (List.all_eq_true.mp kept))
  have cleared : reduce thriceNAE = [] := by
    change SeedAutarky.Compact.Paired.RegionalProjection.step (PureSweep.normalize thriceNAE) = []
    rw [pure]
    exact thrice_cleared
  exact empty_run (by decide +kernel) cleared

#print axioms thrice_run

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.RegionalProjectionPreprocess.Controls
