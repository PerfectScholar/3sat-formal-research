import ResidualBorrowedCoverSupportedFactorsSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

private def jobAt (v r key : Nat) : Job := (v,rowKey r,rowKey key)

def maskedFactors : Query :=
  ([[(1,false),(2,false)],[(7,false),(11,false)]],
   ([0,1,2,3],[jobAt 1 0 1,jobAt 7 0 8,jobAt 2 1 2,jobAt 8 2 8,jobAt 11 3 11]))

theorem dead_bridge_has_no_matching_support :
    reaches 4 maskedFactors.2.2 = true ∧
    blocked maskedFactors.1 (jobAt 7 0 8) (jobAt 11 3 11) = true ∧
    coSupports 4 maskedFactors.2.2 ((jobAt 7 0 8).2,(jobAt 11 3 11).2) = false := by decide +kernel

theorem support_separates_visible_component :
    (groups (labels maskedFactors) maskedFactors.2.1 == [0]) = true ∧
    (groups (supportedLabels maskedFactors) maskedFactors.2.1 == [0,3]) = true := by decide +kernel

theorem hidden_factor_refutes_whole_board : runSupported maskedFactors = some none := by
  have old : groups (labels maskedFactors) maskedFactors.2.1 = [0] :=
    beq_iff_eq.mp support_separates_visible_component.1
  have split : groups (supportedLabels maskedFactors) maskedFactors.2.1 = [0,3] :=
    beq_iff_eq.mp support_separates_visible_component.2
  have hit : piece maskedFactors (supportedLabels maskedFactors) 0 = some none := by decide +kernel
  exact refined_refutation (by rw [old,split]; decide) (by rw [split]; simp) hit

def liveBridge : Query :=
  ([[(1,false),(2,false)]],([0,1],[jobAt 1 0 1,jobAt 2 1 2]))

theorem supported_bridge_keeps_its_rows_together :
    coSupports 2 liveBridge.2.2 ((jobAt 1 0 1).2,(jobAt 2 1 2).2) = true ∧
    (groups (supportedLabels liveBridge) liveBridge.2.1 == [0]) = true := by decide +kernel

def smallFormula : Rows := [[(1,true),(2,true)],[(3,true),(4,true)]]

theorem formula_entry_retains_sat :
    ((solveSupportedFactors smallFormula).getD none).isSome = true := by decide +kernel

#print axioms dead_bridge_has_no_matching_support
#print axioms support_separates_visible_component
#print axioms hidden_factor_refutes_whole_board
#print axioms supported_bridge_keeps_its_rows_together
#print axioms formula_entry_retains_sat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported
