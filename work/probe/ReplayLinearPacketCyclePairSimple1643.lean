import ResidualLinearPacketCyclePairSimpleNative
import ReplayLinearPacketCyclePair1639
import ReplayPairClauseSignSplit1640
import ReplayPairClauseCycleHardness1642

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple.Replay

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

private def mark (edge : SignedEdge) : SignedEdge := (edge.1,edge.1 == (0,2))

def singleShared : Menus := Batch.Replay.sharedChord.map fun m => (mark m.1,mark m.2)

private def requestSizes (ms : Menus) : List Nat :=
  let blocks := blocksFor (Batch.fullBoard ms)
  (demands (trueKeys (Batch.catalogue ms)) blocks).map List.length

theorem two_common_edges : requestSizes Batch.Replay.sharedChord = [2] ∧
    attempt Batch.Replay.sharedChord = some true := by
  decide +kernel

theorem one_common_edge : requestSizes singleShared = [2,2] ∧ attempt singleShared = some true := by
  decide +kernel

theorem formerly_undecided : PairBatch.attempt PairBatch.Replay.swappedChord = none ∧
    attempt PairBatch.Replay.swappedChord = some true := by
  exact ⟨PairBatch.Replay.mixed_polarity_declined.2,by decide +kernel⟩

theorem nonHorn_decided : ¬ CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation.Renamable
      (SignSplit.Replay.selectorOf SignSplit.Replay.connectedChord) ∧
    attempt SignSplit.Replay.connectedChord = some true := by
  exact ⟨SignSplit.Replay.connected_nonrenamable,by decide +kernel⟩

theorem loop_boundary : PairBatch.attempt Batch.Replay.conflictingLoops = some false ∧
    attempt Batch.Replay.conflictingLoops = none := by
  decide +kernel

private def flip (s : SignedEdge) : SignedEdge := ((s.1.2,s.1.1),s.2)

theorem reversed_options_decided :
    attempt (singleShared.map fun m => (flip m.1,m.2)) = some true := by
  decide +kernel

theorem original_negative_outside :
    let ms := menusFor SignSplit.Graph.Replay.contradictory
    layoutCheck (Batch.fullBoard ms) (blocksFor (Batch.fullBoard ms)) = false := by
  apply original_negative_layout_fails
  intro tst
  have neg := SignSplit.Graph.Replay.contradictory_recognized_unsat
  exact neg.2 ⟨neg.1,(SignSplit.Graph.reduction_exact _).mpr tst⟩

#eval (requestSizes Batch.Replay.sharedChord,requestSizes singleShared,
  attempt PairBatch.Replay.swappedChord,attempt SignSplit.Replay.connectedChord,
  attempt Batch.Replay.conflictingLoops)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple.Replay
