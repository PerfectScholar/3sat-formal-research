import ResidualBorrowedCoverGraphSolver
import ResidualBorrowedIndependentBlockControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph

open Cslib.Logic.PL

set_option maxRecDepth 18000
set_option maxHeartbeats 2300000

private def interleave : Nat → Nat
  | 1 => 2
  | 2 => 4
  | 4 => 10
  | 10 => 1
  | 3 => 6
  | 6 => 11
  | 11 => 3
  | 5 => 12
  | 12 => 5
  | v => v

def renamedControl : Rows := globalControl.relabel interleave

theorem recovers_missed_block :
    (selectedNames (prepare interleavedCycle) 2).toFinset = {2,4,6} ∧
      (offer (prepare interleavedCycle) 2).map List.length = some 3 := by
  decide +kernel

def competingControl : Rows := interleavedCycle ++
  [[(20,true),(3,true)],[(20,false),(16,true),(17,true)],[(20,true),(4,true),(3,true)]]

theorem competing_lender_can_block_closure :
    (selectedNames (prepare competingControl) 2).toFinset = {2,4,6,20} ∧
      disjointRows competingControl (selectedNames (prepare competingControl) 2) = false ∧
      (attemptBlock competingControl [2,4,6]).map List.length = some 5 ∧
      nextLinked competingControl = none := by
  decide +kernel

theorem renamed_singles_fixed : BoundedElimination.next renamedControl = none := by decide +kernel

theorem renamed_split_fixed : Separated.nextSplit renamedControl = none := by decide +kernel

set_option maxHeartbeats 0 in
theorem renamed_pairs_fixed : Pairs.nextPair renamedControl = none := by decide +kernel

theorem renamed_cuts_fixed : Blocks.nextBatch renamedControl = none := by decide +kernel

theorem renamed_prior_fixed : Blocks.nextBatchOrPrior renamedControl = none := by
  simp [Blocks.nextBatchOrPrior,Separated.nextExpanded,renamed_singles_fixed,renamed_split_fixed,
    renamed_pairs_fixed,renamed_cuts_fixed]

theorem renamed_graph_progress :
    renamedControl.length = 16 ∧ (nextLinked renamedControl).map List.length = some 10 :=
  by decide +kernel

theorem renamed_graph_decides : tryRaw 0 0 renamedControl = some true := by decide +kernel

#print axioms recovers_missed_block
#print axioms competing_lender_can_block_closure
#print axioms renamed_singles_fixed
#print axioms renamed_split_fixed
#print axioms renamed_pairs_fixed
#print axioms renamed_cuts_fixed
#print axioms renamed_prior_fixed
#print axioms renamed_graph_progress
#print axioms renamed_graph_decides

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph
