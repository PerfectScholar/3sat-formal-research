import ResidualBorrowedCoverTwoModesSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

private def jobAt (v r key : Nat) : Job := (v,rowKey r,rowKey key)

private def firstPin : Job := jobAt 1 0 10
private def otherFirst : Job := jobAt 2 0 10
private def lastPin : Job := jobAt 9 4 14
private def otherLast : Job := jobAt 10 4 14

def cycleJobs : List Job :=
  [jobAt 3 1 31,jobAt 4 1 32,jobAt 5 2 32,jobAt 6 2 33,jobAt 7 3 33,jobAt 8 3 31]

private def crossTable : Rows :=
  [[(1,false),(3,false)],[(1,false),(5,false)],[(1,false),(7,false)],
   [(9,false),(4,false)],[(9,false),(6,false)],[(9,false),(8,false)]]

def openPins : Query :=
  (crossTable,([0,1,2,3,4],[firstPin,otherFirst] ++ cycleJobs ++ [lastPin,otherLast]))

def forcedPins : Query :=
  (crossTable,([0,1,2,3,4],[firstPin] ++ cycleJobs ++ [lastPin]))

theorem six_observations_two_modes :
    (localMarks [1,2,3] (observed crossTable openPins.2.2)).length = 6 ∧
    (match classifyModes 3 cycleJobs with
      | some (some _,some _) => true
      | _ => false) = true := by decide +kernel

theorem single_pins_extend_but_joint_pin_does_not :
    reaches 3 (keptAgainst crossTable firstPin cycleJobs) = true ∧
    reaches 3 (keptAgainst crossTable lastPin cycleJobs) = true ∧
    reaches 3 (keptAgainst crossTable lastPin (keptAgainst crossTable firstPin cycleJobs)) = false := by
  decide +kernel

theorem open_pins_solver_returns_sat :
    ((runModes openPins).getD none).isSome = true := by decide +kernel

theorem forced_pins_solver_returns_unsat :
    runModes forcedPins = some none := by decide +kernel

theorem three_names_on_the_same_slot_escape :
    (classifyModes 1 [jobAt 21 8 80,jobAt 22 8 80,jobAt 23 8 80]).isNone = true := by
  decide +kernel

theorem original_formula_replays :
    ((solveTwoModes [[(1,true),(2,true)],[(3,true),(4,true)]]).getD none).isSome = true := by
  decide +kernel

#print axioms six_observations_two_modes
#print axioms single_pins_extend_but_joint_pin_does_not
#print axioms open_pins_solver_returns_sat
#print axioms forced_pins_solver_returns_unsat
#print axioms three_names_on_the_same_slot_escape
#print axioms original_formula_replays

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes
