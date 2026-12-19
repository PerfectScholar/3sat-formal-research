import ResidualLinearPacketCyclePairDecision
import ReplayLinearPacketCycleBatch1638

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 6500000
set_option maxRecDepth 20000

abbrev sharedChord := Batch.Replay.sharedChord

def rejection : Clause Nat := [(0,true),(1,true),(2,true),(3,true)]

theorem shared_chord_precomputed :
    let rows := Batch.fullBoard sharedChord
    let blocks := blocksFor rows
    rows.length = 2 ∧ blocks.length = 1 ∧ layoutCheck rows blocks = true ∧
      (selector sharedChord blocks).contains rejection = true ∧
      (selector sharedChord blocks).eval (bitAt []) = false := by
  decide +kernel

theorem shared_chord_decided : Batch.attempt sharedChord = none ∧ attempt sharedChord = some true := by
  decide +kernel

theorem conflicting_picks_decided : attempt Batch.Replay.conflictingLoops = some false := by
  decide +kernel

def swappedChord : Menus := (sharedChord.take 2).map Prod.swap ++ sharedChord.drop 2

theorem mixed_polarity_declined :
    let rows := Batch.fullBoard swappedChord
    layoutCheck rows (blocksFor rows) = true ∧ attempt swappedChord = none := by
  decide +kernel

private def fano := CanonicalResidual.NonGrowingPivot.Overlap.PairModes.PacketBarrier.Replay.source

def threeOverlapping : Menus :=
  sharedChord ++ [(((0,4),true),((30,31),true)),(((2,4),true),((32,33),true))]

theorem three_overlapping_declined :
    let ms := threeOverlapping
    let rows := Batch.fullBoard ms
    layoutCheck rows (blocksFor rows) = false ∧ attempt ms = none := by
  decide +kernel

private def trace (ms : Menus) : Nat × Nat × CNF Nat × Option Bool :=
  let rows := Batch.fullBoard ms
  let blocks := blocksFor rows
  (rows.length,blocks.length,selector ms blocks,attempt ms)

#eval trace sharedChord
#eval trace swappedChord
#eval
  let ms := read (compiled fano)
  let rows := Batch.fullBoard ms
  (rows.length,layoutCheck rows (blocksFor rows),attempt ms)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Replay
