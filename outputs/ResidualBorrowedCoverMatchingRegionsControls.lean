import ResidualBorrowedCoverMatchingRegionsSolver
import ResidualBorrowedCoverSupportedMatchingControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 0

def extra : Rows := loose ++ [[(2,false),(7,false)]]

theorem loose_region_decided :
    solve loose = none ∧ (prepare loose).1.length = 2 ∧ fitsWidth (prepare loose).2 = true ∧
      ((solveRegions loose).getD none).isSome = true := by decide +kernel

theorem three_observations_escape :
    (prepare extra).1.length = 3 ∧ fitsWidth (prepare extra).2 = false ∧ solveRegions extra = none ∧
      extra.eval (fun v => [3,6,9,11].contains v) = true := by decide +kernel

#print axioms loose_region_decided
#print axioms three_observations_escape

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions
