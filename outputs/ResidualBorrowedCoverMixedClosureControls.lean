import ResidualBorrowedCoverMixedClosureSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

private def jobAt (v r key : Nat) : Job := (v,rowKey r,rowKey key)

private def choices : List Job :=
  [jobAt 1 0 10,jobAt 2 0 10,
   jobAt 3 1 20,jobAt 4 1 20,jobAt 5 1 20,
   jobAt 6 2 30,jobAt 7 2 30,jobAt 8 2 30]

private def middleLinks : Rows := [[(3,false),(8,false)],[(4,false),(8,false)]]

def threeRoundControl : Query :=
  ([[(1,false),(5,false)],[(2,false),(5,false)]] ++ middleLinks,([0,1,2],choices))

def stoppedControl : Query :=
  ([[(1,false),(5,false)]] ++ middleLinks,threeRoundControl.2)

def blockedControl : Query :=
  ([[(1,false),(5,false)],[(2,false),(5,false)],
    [(3,false),(6,false)],[(3,false),(7,false)],[(3,false),(8,false)],
    [(4,false),(6,false)],[(4,false),(7,false)],[(4,false),(8,false)]],threeRoundControl.2)

theorem initial_two_mode_plan_is_one_block :
    ((admitted threeRoundControl).map Prod.fst == [0]) = true := by decide +kernel

theorem three_rounds_reopen_two_blocks :
    let final := closed threeRoundControl
    !final.1 && (final.2.1.2.1.isEmpty) &&
      (final.2.2.map (fun q => q.2.1) == [[2],[1,2],[0,1,2]]) := by decide +kernel

theorem severed_denial_stops_after_one_wave :
    let final := closed stoppedControl
    !final.1 && (final.2.1.2.1 == [1,2]) && (final.2.2.length == 1) := by decide +kernel

theorem full_replay_restores_each_of_three_rows :
    let vs := ((runClosed threeRoundControl).getD none).getD []
    (vs.contains 1 || vs.contains 2) && (vs.contains 3 || vs.contains 4) &&
      (vs.contains 6 || vs.contains 7) := by decide +kernel

theorem later_wave_detects_contradiction :
    (closed blockedControl).1 = true ∧ runClosed blockedControl = some none := by decide +kernel

theorem formula_entry_replays :
    ((solveMixedClosure [[(1,true),(2,true)],[(3,true),(4,true)]]).getD none).isSome = true := by
  decide +kernel

#print axioms initial_two_mode_plan_is_one_block
#print axioms three_rounds_reopen_two_blocks
#print axioms severed_denial_stops_after_one_wave
#print axioms full_replay_restores_each_of_three_rows
#print axioms later_wave_detects_contradiction
#print axioms formula_entry_replays

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure
