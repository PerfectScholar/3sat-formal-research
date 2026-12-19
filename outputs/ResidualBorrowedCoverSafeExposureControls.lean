import ResidualBorrowedCoverSafeExposureSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

private def jobAt (v r k : Nat) : Job := (v,rowKey r,rowKey k)

private def innerJobs : List Job :=
  [jobAt 1 0 1,jobAt 2 0 8,jobAt 3 1 3,jobAt 4 1 8]

private def table : Rows := [[(1,false),(3,false)],[(2,false),(9,false)],[(4,false),(9,false)]]

private def target : Profile := ((table,(2,innerJobs)),[9,10])

def openExterior : Query :=
  (table,([0,1,2],innerJobs ++ [jobAt 9 2 20,jobAt 10 2 20]))

def forcedExterior : Query := (table,([0,1,2],innerJobs ++ [jobAt 9 2 20]))

theorem safe_minimum_changes_after_internal_denials :
    (safeProfileModes target).isNone = true ∧ (safeTry target [9] == some none) = true ∧
    (match safeMinimal target [] with
      | some (some chosen) => exposure target chosen == [9]
      | _ => false) = true := by decide +kernel

theorem usable_mode_replaces_the_invalid_relaxed_witness :
    (match chosenModes target with
      | some (some xs,none) => xs.length == 2 && !incompatible table xs xs
      | _ => false) = true := by decide +kernel

theorem missing_local_reply_stays_unresolved :
    findReply [none,some none] = none := by decide +kernel

theorem stronger_compression_keeps_one_legal_inner_pair :
    (compress openExterior).2.2.length = 5 ∧ (compressCertified openExterior).2.2.length = 3 ∧
    ((runCertifiedExposure openExterior).getD none).isSome = true := by decide +kernel

theorem forcing_the_new_minimum_to_be_avoided_refutes :
    runCertifiedExposure forcedExterior = some none := by decide +kernel

theorem formula_entry_replays :
    ((solveCertifiedExposure [[(1,true),(2,true)],[(3,true),(4,true)]]).getD none).isSome = true := by
  decide +kernel

#print axioms safe_minimum_changes_after_internal_denials
#print axioms usable_mode_replaces_the_invalid_relaxed_witness
#print axioms missing_local_reply_stays_unresolved
#print axioms stronger_compression_keeps_one_legal_inner_pair
#print axioms forcing_the_new_minimum_to_be_avoided_refutes
#print axioms formula_entry_replays

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe
