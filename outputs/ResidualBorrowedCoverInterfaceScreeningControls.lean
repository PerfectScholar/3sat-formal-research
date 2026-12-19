import ResidualBorrowedCoverInterfaceScreening

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

private def jobAt (v r key : Nat) : Job := (v,rowKey r,rowKey key)

private def pivot : Job := jobAt 1 0 10
private def twin : Job := jobAt 7 0 10
private def alternative : Job := jobAt 2 0 10
private def x : Job := jobAt 3 1 3
private def u : Job := jobAt 4 1 8
private def y : Job := jobAt 5 2 5
private def v : Job := jobAt 6 2 8

private def baseTable : Rows := [[(3,false),(5,false)],[(1,false),(4,false)],[(7,false),(4,false)]]

def jointBarrier : Query :=
  (baseTable ++ [[(1,false),(6,false)],[(7,false),(6,false)]],
    ([0,1,2],[pivot,twin,alternative,x,u,y,v]))

def singleBarrier : Query := (baseTable,jointBarrier.2)

theorem home_only_preserves_all_seven :
    (refutedJobs jointBarrier).isEmpty = true := by decide +kernel

theorem two_pivots_share_a_foreign_test :
    let records := boundaryRecords jointBarrier
    (records.flatMap Prod.snd).length == 7 && (distinctRequests records).length == 4 := by
  decide +kernel

theorem foreign_matching_exists_but_internal_denial_refutes :
    reaches 2 [x,y] = true ∧ runLearned ((jointBarrier.1,2),[x,y]) = some none := by
  decide +kernel

theorem whole_pivots_screened :
    (rejectedPlacements jointBarrier == [pivot,twin]) = true := by decide +kernel

theorem joint_screening_opens_two_factors :
    (groups (supportedLabels jointBarrier) jointBarrier.2.1 == [0]) = true ∧
    (groups (supportedLabels (screened jointBarrier)) jointBarrier.2.1 == [0,1]) = true := by
  constructor
  · decide +kernel
  · have removed : rejectedPlacements jointBarrier = [pivot,twin] := beq_iff_eq.mp whole_pivots_screened
    rw [screened,removed]
    decide +kernel

theorem screened_board_is_sat :
    ((runScreened jointBarrier).getD none).isSome = true := by
  have removed : rejectedPlacements jointBarrier = [pivot,twin] := beq_iff_eq.mp whole_pivots_screened
  rw [runScreened,removed]
  decide +kernel

theorem single_barrier_preserves_the_pivots :
    (rejectedPlacements singleBarrier).isEmpty = true := by decide +kernel

theorem formula_entry_replays :
    ((solveInterfaceScreened [[(1,true),(2,true)],[(3,true),(4,true)]]).getD none).isSome = true := by
  decide +kernel

#print axioms home_only_preserves_all_seven
#print axioms two_pivots_share_a_foreign_test
#print axioms foreign_matching_exists_but_internal_denial_refutes
#print axioms whole_pivots_screened
#print axioms joint_screening_opens_two_factors
#print axioms screened_board_is_sat
#print axioms single_barrier_preserves_the_pivots
#print axioms formula_entry_replays

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface
