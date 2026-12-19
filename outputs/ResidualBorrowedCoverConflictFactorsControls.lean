import ResidualBorrowedCoverConflictFactorsSolver
import ResidualBorrowedCoverRekeyedComponentsControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

private def jobAt (v r key : Nat) : Job := (v,rowKey r,rowKey key)

private def paletteTail : List Job :=
  [jobAt 21 3 21,jobAt 22 3 22,jobAt 23 4 23,jobAt 24 4 24,
   jobAt 25 5 25,jobAt 26 5 26]

private def paletteTailTable : Rows :=
  [[(21,false),(23,false)],[(21,false),(25,false)],[(23,false),(25,false)],
   [(22,false),(24,false)],[(22,false),(26,false)],[(24,false),(26,false)]]

def mixed : Query := (pathDenials ++ paletteTailTable,([0,1,2,3,4,5],pathOptions ++ paletteTail))

private abbrev pathRequest : Request := ((mixed.1,3),pathOptions)
private abbrev pathCandidates := seed pathRequest
private abbrev pathFirst := advance pathRequest pathCandidates pathCandidates

private theorem pathFirst_fixed :
    advance pathRequest pathCandidates pathFirst = pathFirst :=
  beq_iff_eq.mp (by decide +kernel)

private theorem path_table_stable :
    strengthened pathRequest = working pathRequest.1.1 pathCandidates pathFirst := by
  have count : pathCandidates.length = 12 + 1 := by decide +kernel
  have closed : settle pathRequest pathCandidates = pathFirst := by
    unfold settle
    rw [count,Function.iterate_succ_apply]
    change (advance pathRequest pathCandidates)^[12] pathFirst = pathFirst
    exact Function.iterate_fixed pathFirst_fixed 12
  exact congrArg (working pathRequest.1.1 pathCandidates) closed

private theorem pathPiece_open : piece mixed (labels mixed) 0 = none := by
  have count : (rowsIn (labels mixed) mixed.2.1 0).length = 3 := by decide +kernel
  have jobs : jobsIn mixed (labels mixed) 0 = pathOptions :=
    beq_iff_eq.mp (by decide +kernel)
  unfold piece
  rw [count,jobs]
  change runLearned pathRequest = none
  have old : runConditional pathRequest = none := by decide +kernel
  unfold runLearned
  rw [old]
  change finish pathRequest = none
  unfold finish
  rw [path_table_stable]
  decide +kernel

theorem one_unknown_factor_one_refutation :
    (groups (labels mixed) mixed.2.1 == [0,3]) = true ∧
    piece mixed (labels mixed) 0 = none ∧ piece mixed (labels mixed) 3 = some none := by
  exact ⟨by decide +kernel,pathPiece_open,by decide +kernel⟩

theorem a_refuted_factor_controls_outcome : runFactored mixed = some none := by
  have names : groups (labels mixed) mixed.2.1 = [0,3] :=
    beq_iff_eq.mp one_unknown_factor_one_refutation.1
  unfold runFactored
  dsimp only []
  rw [names]
  have first := one_unknown_factor_one_refutation.2.1
  have other := one_unknown_factor_one_refutation.2.2
  have verdict : solvePieces mixed (labels mixed) [0,3] = some none := by
    simp [solvePieces,combine,first,other,rejected]
  unfold dispatch
  rw [ite_eq_left (show decide (1 < ([0,3] : List Nat).length) = true by decide),verdict]

def bothEdgeKinds : Query :=
  ([[(11,false),(12,false)]],([0,1,2,3],
    [jobAt 11 0 100,jobAt 12 1 101,jobAt 13 2 102,jobAt 14 3 102]))

theorem both_constraints_connect_rows :
    (parts bothEdgeKinds.2.1 bothEdgeKinds.2.2).length = 3 ∧
    (groups (labels bothEdgeKinds) bothEdgeKinds.2.1).length = 2 ∧
    owner bothEdgeKinds 0 = owner bothEdgeKinds 1 ∧
    owner bothEdgeKinds 2 = owner bothEdgeKinds 3 := by decide +kernel

def noOptionRow : Query := ([],([0,1],[jobAt 1 0 1]))

theorem an_empty_row_is_a_factor :
    (groups (labels noOptionRow) noOptionRow.2.1 == [0,1]) = true ∧
      runFactored noOptionRow = some none := by decide +kernel

def pairOfFormulas : Rows := [[(1,true),(2,true)],[(3,true),(4,true)]]

theorem factor_models_are_reassembled :
    ((solveFactored pairOfFormulas).getD none).isSome = true := by decide +kernel

#print axioms one_unknown_factor_one_refutation
#print axioms a_refuted_factor_controls_outcome
#print axioms both_constraints_connect_rows
#print axioms an_empty_row_is_a_factor
#print axioms factor_models_are_reassembled

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors
