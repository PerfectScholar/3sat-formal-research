import ResidualConditionalHornGroupedAffineQuotientRecursionRegionalLocks
import ResidualSeedAutarkyCompactRegionalLocksControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.RegionalLocksPreprocess.Controls

open Cslib.Logic.PL Cslib.Complexity
open SeedAutarky.Compact.Paired.RegionalProjection.Partial.Controls (uneven unresolved leaves_removed previous_declines)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

private theorem normalize_of_unchanged {f : Rows} (once : PureSweep.sweep f = f) :
    PureSweep.normalize f = f := by
  have stable : PureSweep.BothSigns (PureSweep.sweep f) := by
    rw [once]
    exact PureSweep.both_of_sweep_eq once
  exact (PureSweep.normalize_eq_of_sweep_both stable).trans once

theorem uneven_reduce_at_most_four :
    RegionalProjectionPreprocess.reduce uneven = uneven ∧ (reduce uneven).length ≤ 4 := by
  have kept : uneven.all (PureSweep.keep uneven) = true := by decide +kernel
  have pure : PureSweep.normalize uneven = uneven :=
    normalize_of_unchanged (List.filter_eq_self.mpr (List.all_eq_true.mp kept))
  constructor
  · unfold RegionalProjectionPreprocess.reduce
    rw [pure]
    exact previous_declines
  · have left : (reduce uneven).Sublist unresolved := by
      unfold reduce
      rw [pure]
      exact leaves_removed
    exact left.length_le.trans (by decide)

#print axioms uneven_reduce_at_most_four

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.RegionalLocksPreprocess.Controls
