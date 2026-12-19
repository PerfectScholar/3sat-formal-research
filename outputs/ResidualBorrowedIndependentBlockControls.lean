import ResidualBorrowedIndependentBlockSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

def globalControl : Rows :=
  cycleControl ++ [[(12,true),(17,false),(15,false)],
    [(16,true),(13,false),(15,true)],
    [(14,false),(10,false),(16,true)],
    [(10,true),(12,false),(11,false)],
    [(16,true),(11,true),(13,false)],
    [(14,false),(16,false),(12,true)],
    [(12,false),(17,false),(13,true)]]

theorem global_prior_singles_fixed : BoundedElimination.next globalControl = none := by decide +kernel

theorem global_prior_split_fixed : Separated.nextSplit globalControl = none := by decide +kernel

set_option maxHeartbeats 0 in
theorem global_prior_pairs_fixed : Pairs.nextPair globalControl = none := by decide +kernel

theorem global_prior_fixed : Separated.nextExpanded globalControl = none := by
  simp [Separated.nextExpanded,global_prior_singles_fixed,global_prior_split_fixed,global_prior_pairs_fixed]

theorem global_batch_progress :
    globalControl.length = 16 ∧ (nextBatch globalControl).map List.length = some 10 :=
  by decide +kernel

theorem global_batch_decides : tryRaw 0 0 globalControl = some true := by decide +kernel

#print axioms global_prior_singles_fixed
#print axioms global_prior_split_fixed
#print axioms global_prior_pairs_fixed
#print axioms global_prior_fixed
#print axioms global_batch_progress
#print axioms global_batch_decides

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks
