import ResidualBorrowedCoverPairProjectionsSolver
import ResidualBorrowedCoverMatchingRegionsControls
import ResidualBorrowedCoverHornBoundary

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 0

theorem prior_three_mark_example :
    solveRegions extra = none ∧ ((solveProjected extra).getD none).isSome = true := by decide +kernel

def hall : Rows :=
  Oriented.exclusiveGroup [1,2,3] ++ Oriented.exclusiveGroup [4,5,6] ++
  Oriented.exclusiveGroup [7,8,9] ++ Oriented.exclusiveGroup [10,11,12] ++ Oriented.exclusiveGroup [13,14,15] ++
  [[(1,false),(4,false)],[(2,false),(7,false)],[(3,false),(10,false)],
    [(4,false),(13,false)],[(7,false),(13,false)],[(10,false),(13,false)]]

def hallFlags (i : Nat) : Bool :=
  ((prepared hall).1.find? fun m => m.2 == i).any (fun m => m.1.1 != 13)

theorem hall_needs_three_flags :
    (prepared hall).2.any (fun b => b.2.2.length == 3 &&
      (trial b hallFlags).length != b.1.length) = true ∧
      (reduced (collisions hall) (prepared hall).1 (prepared hall).2).eval hallFlags = true ∧
      hall.eval (((prepared hall).2.flatMap (fun b => trial b hallFlags)).map Prod.fst).contains = false ∧
      hall.eval (fun v => [1,5,8,11,14].contains v) = true := by decide +kernel

theorem hall_breaks_majority : ∃ b ∈ (prepared hall).2,¬ MajorityClosed b :=
  validation_failure_barrier (by decide +kernel) hall_needs_three_flags.2.1 hall_needs_three_flags.2.2.1

#print axioms prior_three_mark_example
#print axioms hall_needs_three_flags
#print axioms hall_breaks_majority

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection
