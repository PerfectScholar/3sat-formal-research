import ResidualBorrowedCoverExposureSurvey

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1500000

def optionsWithDifferentExposure (n : Nat) : Profile :=
  ((((List.range n).map fun i => [(i+1,false),(i+20,false)]),
    (1,(List.range n).map fun i => (i+1,rowKey 0,rowKey (i+1)))),(List.range n).map (·+20))

def status (r : Report) : Option (Bool × Nat) := r.map fun pair => (pair.1,pair.2.length)

theorem shared_pin_suppresses_extensions : pinRows 2 [[4,7],[4]] = [[4]] := by decide +kernel

theorem independent_pins_require_combinations :
    pinRows 2 [[1,2],[3,4]] = [[1,3],[2,3],[1,4],[2,4]] := by decide +kernel

theorem three_profiles_close : status (surveyFour (optionsWithDifferentExposure 3)) = some (true,3) := by
  decide +kernel

theorem four_profiles_close : status (surveyFour (optionsWithDifferentExposure 4)) = some (true,4) := by
  decide +kernel

theorem fifth_profile_refutes_four :
    status (surveyFour (optionsWithDifferentExposure 5)) = some (false,5) := by
  decide +kernel

#print axioms shared_pin_suppresses_extensions
#print axioms independent_pins_require_combinations
#print axioms three_profiles_close
#print axioms four_profiles_close
#print axioms fifth_profile_refutes_four

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey.Controls
