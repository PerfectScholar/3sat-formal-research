import ResidualBorrowedCoverChoiceSolver
import ResidualBorrowedCoverGraphControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice

open Cslib.Logic.PL

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

def binaryAfterPin : Rows :=
  [[(0,true)],[(0,false),(1,true),(2,true)],[(1,false),(2,false)]]

theorem binary_after_pin_control :
    binaryReady binaryAfterPin = false ∧ binaryReady binaryAfterPin.unitPropagate = true ∧
      !binaryAfterPin.unitPropagate.isEmpty = true ∧
      (recover binaryAfterPin [0,1,2]).isSome = true := by
  decide +kernel

def persistsTernary : Rows :=
  [[(0,true)],[(1,true),(2,true),(3,true)]]

theorem ternary_residue_control :
    persistsTernary.eval (fun _ => true) = true ∧
      binaryReady persistsTernary.unitPropagate = false ∧
      recover persistsTernary [0,1,2,3] = none := by
  decide +kernel

theorem competing_choice_control :
    nextLinked competingControl = none ∧
      (offerChoice (prepare competingControl) 4).map List.length = some 5 := by
  decide +kernel

def globalChoiceControl : Rows := renamedControl ++
  [[(20,true),(3,true)],[(20,false),(16,true),(17,true)],
    [(20,true),(4,true),(3,true)],[(20,true),(5,true),(15,true)]]

theorem global_singles_fixed : BoundedElimination.next globalChoiceControl = none := by decide +kernel

theorem global_splits_fixed : Separated.nextSplit globalChoiceControl = none := by decide +kernel

set_option maxHeartbeats 0 in
theorem global_pairs_fixed : Pairs.nextPair globalChoiceControl = none := by decide +kernel

theorem global_cuts_fixed : Blocks.nextBatch globalChoiceControl = none := by decide +kernel

theorem global_graph_fixed : nextLinked globalChoiceControl = none := by decide +kernel

theorem global_previous_fixed : CoverGraph.nextLinkedOrPrior globalChoiceControl = none := by
  simp [CoverGraph.nextLinkedOrPrior,Blocks.nextBatchOrPrior,Separated.nextExpanded,
    global_singles_fixed,global_splits_fixed,global_pairs_fixed,global_cuts_fixed,global_graph_fixed]

theorem global_choice_progress :
    globalChoiceControl.length = 20 ∧ (nextChoice globalChoiceControl).isSome = true :=
  by decide +kernel

theorem global_choice_decides : tryRaw 0 0 globalChoiceControl = some true := by decide +kernel

#print axioms binary_after_pin_control
#print axioms ternary_residue_control
#print axioms competing_choice_control
#print axioms global_singles_fixed
#print axioms global_splits_fixed
#print axioms global_pairs_fixed
#print axioms global_cuts_fixed
#print axioms global_graph_fixed
#print axioms global_previous_fixed
#print axioms global_choice_progress
#print axioms global_choice_decides

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice
