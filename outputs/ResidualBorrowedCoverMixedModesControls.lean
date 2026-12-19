import ResidualBorrowedCoverMixedModesSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxRecDepth 19500
set_option maxHeartbeats 0

private def jobAt (v r key : Nat) : Job := (v,rowKey r,rowKey key)

private def placements : List Job :=
  [jobAt 1 0 10,jobAt 2 0 10,jobAt 3 0 10,
   jobAt 4 1 20,jobAt 5 1 20,jobAt 6 2 30,jobAt 7 2 30,
   jobAt 8 3 40,jobAt 9 3 40,jobAt 10 3 40]

private def wires : Rows := [[(4,false),(7,false)],[(5,false),(6,false)]]

def mixedControl : Query :=
  (wires ++ [[(1,false),(5,false)],[(8,false),(6,false)]],([0,1,2,3],placements))

def impossibleExterior : Query :=
  (wires ++ [[(1,false),(5,false)],[(2,false),(5,false)],[(3,false),(5,false)],
    [(8,false),(6,false)],[(9,false),(6,false)],[(10,false),(6,false)]],mixedControl.2)

def severedWire : Query := ([[(5,false),(6,false)],[(1,false),(5,false)],[(8,false),(6,false)]],mixedControl.2)

private def projected (q : Query) :=
  reducedQuery q (admitted q) (build (compileModes q.1 (admitted q)))

theorem mixed_shape_removes_two_blocks :
    ((admitted mixedControl).map Prod.fst == [1,2]) = true ∧
    ((projected mixedControl).2.1 == [0,3]) = true := by decide +kernel

theorem chain_projects_a_pair_beyond_unary :
    clash mixedControl.1 1 8 = false ∧
    (projected mixedControl).2.2.contains (jobAt 1 0 10) = true ∧
    (projected mixedControl).2.2.contains (jobAt 8 3 40) = true ∧
    clash (projected mixedControl).1 1 8 = true := by decide +kernel

theorem severing_the_wire_removes_the_learned_pair :
    clash (projected severedWire).1 1 8 = false := by decide +kernel

theorem completed_mixed_entry_restores_hidden_jobs :
    let picked := ((runMixed mixedControl).getD none).getD []
    (picked.contains 4 || picked.contains 5) && (picked.contains 6 || picked.contains 7) := by decide +kernel

theorem complete_exterior_denials_refute_the_mixed_board :
    runMixed impossibleExterior = some none := by decide +kernel

theorem mixed_original_formula_replays :
    ((solveMixed [[(1,true),(2,true)],[(3,true),(4,true)]]).getD none).isSome = true := by
  decide +kernel

#print axioms mixed_shape_removes_two_blocks
#print axioms chain_projects_a_pair_beyond_unary
#print axioms severing_the_wire_removes_the_learned_pair
#print axioms completed_mixed_entry_restores_hidden_jobs
#print axioms complete_exterior_denials_refute_the_mixed_board
#print axioms mixed_original_formula_replays

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed
