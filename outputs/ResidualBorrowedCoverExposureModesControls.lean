import ResidualBorrowedCoverExposureModesSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

private def jobAt (v r k : Nat) : Job := (v,rowKey r,rowKey k)

private def six : List Job :=
  [jobAt 1 0 10,jobAt 2 0 10,jobAt 3 0 10,jobAt 4 1 20,jobAt 5 1 20,jobAt 6 1 20]

def twoProfiles : Query :=
  ([[(1,false),(4,false)],[(1,false),(6,false)],[(2,false),(5,false)],
    [(3,false),(4,false)],[(3,false),(5,false)],[(3,false),(6,false)]],([0,1],six))

def threeProfiles : Query :=
  ([[(1,false),(4,false)],[(2,false),(5,false)],[(3,false),(6,false)]],twoProfiles.2)

private def unsafeCheapest : Profile :=
  (([[(1,false),(3,false)],[(2,false),(9,false)],[(4,false),(9,false)]],
    (2,[jobAt 1 0 1,jobAt 2 0 8,jobAt 3 1 3,jobAt 4 1 8])),[9])

theorem three_matchings_stop_the_previous_closure :
    (admitted twoProfiles).isEmpty = true ∧ (closed twoProfiles).2.2.isEmpty = true := by
  decide +kernel

theorem dominated_and_identical_profiles_save_two_jobs :
    ((compress twoProfiles).2.2.length == 4) = true ∧
    (!(compress twoProfiles).2.2.contains (jobAt 3 0 10)) = true ∧
    ((admitted (compress twoProfiles)).map Prod.fst == [0,1]) = true := by
  decide +kernel

theorem compressed_solver_returns_sat :
    ((runExposure twoProfiles).getD none).isSome = true := by decide +kernel

theorem three_incomparable_profiles_are_retained :
    ((compress threeProfiles).2.2 == six) = true := by decide +kernel

theorem unsafe_relaxed_profile_is_rejected :
    (profileModes unsafeCheapest).isSome = true ∧
    (safeProfileModes unsafeCheapest).isNone = true := by decide +kernel

theorem formula_entry_replays :
    ((solveExposure [[(1,true),(2,true)],[(3,true),(4,true)]]).getD none).isSome = true := by
  decide +kernel

#print axioms three_matchings_stop_the_previous_closure
#print axioms dominated_and_identical_profiles_save_two_jobs
#print axioms compressed_solver_returns_sat
#print axioms three_incomparable_profiles_are_retained
#print axioms unsafe_relaxed_profile_is_rejected
#print axioms formula_entry_replays

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure
