import ResidualBorrowedCoverLocalPruning

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

private def jobAt (v r key : Nat) : Job := (v,rowKey r,rowKey key)

private def endpoint : Job := jobAt 1 0 1
private def alternative : Job := jobAt 7 0 8
private def first : Job := jobAt 2 1 2
private def second : Job := jobAt 8 1 8
private def remote : Job := jobAt 11 2 11

private def bridge : Clause' := [(1,false),(11,false)]

def screenedBridge : Query :=
  ([[(1,false),(2,false)],[(1,false),(8,false)],bridge],
    ([0,1,2],[endpoint,alternative,first,second,remote]))

def liveBridgeControl : Query := ([bridge],screenedBridge.2)

theorem bridge_passes_old_matching_support :
    coSupports 3 screenedBridge.2.2 (endpoint.2,remote.2) = true ∧
    (groups (supportedLabels screenedBridge) screenedBridge.2.1 == [0]) = true := by decide +kernel

theorem resource_component_refutes_endpoint :
    (groups (resourceLabels screenedBridge) screenedBridge.2.1 == [0,2]) = true ∧
    (refutedJobs screenedBridge == [endpoint,second]) = true := by decide +kernel

theorem pruned_bridge_opens_three_factors :
    (groups (supportedLabels (pruned screenedBridge)) screenedBridge.2.1 == [0,1,2]) = true := by
  have removed : refutedJobs screenedBridge = [endpoint,second] :=
    beq_iff_eq.mp resource_component_refutes_endpoint.2
  rw [pruned,removed]
  decide +kernel

theorem screened_bridge_solves_sat :
    runPruned screenedBridge = some (some [7,2,11]) := by
  have removed : refutedJobs screenedBridge = [endpoint,second] :=
    beq_iff_eq.mp resource_component_refutes_endpoint.2
  rw [runPruned,removed]
  decide +kernel

theorem bridge_stays_when_both_endpoints_survive :
    (refutedJobs liveBridgeControl).isEmpty = true ∧
    (groups (supportedLabels liveBridgeControl) liveBridgeControl.2.1 == [0]) = true := by decide +kernel

theorem formula_entry_replays :
    ((solveLocalPruning [[(1,true),(2,true)],[(3,true),(4,true)]]).getD none).isSome = true := by
  decide +kernel

#print axioms bridge_passes_old_matching_support
#print axioms resource_component_refutes_endpoint
#print axioms pruned_bridge_opens_three_factors
#print axioms screened_bridge_solves_sat
#print axioms bridge_stays_when_both_endpoints_survive
#print axioms formula_entry_replays

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning
