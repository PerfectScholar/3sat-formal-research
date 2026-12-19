import ResidualNonGrowingPivotLinearPacketCycles
import ReplayNonGrowingPivotPacketBarrier1633

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Replay

open Cslib.Logic.PL
open PacketBarrier
open ParityElimination.WidthTwo.SupportForest

set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

theorem source_linear : SourceLinear PacketBarrier.Replay.source := by
  unfold SourceLinear
  decide +kernel

theorem flipped_linear : SourceLinear PacketBarrier.Replay.flipped := by
  unfold SourceLinear
  decide +kernel

theorem independent_both :
    (toTwoCNF (Direct.compileRaw (raw PacketBarrier.Replay.source))).Satisfiable ∧
    (toTwoCNF (Direct.compileRaw (raw PacketBarrier.Replay.flipped))).Satisfiable :=
  ⟨independent_satisfiable PacketBarrier.Replay.source_shape source_linear,
    independent_satisfiable PacketBarrier.Replay.flipped_shape flipped_linear⟩

theorem cycles_conflict :
    let c := Direct.compileRaw (raw PacketBarrier.Replay.source)
    ¬ ∃ a, (Cycles.cycleBoard (supportEdges c)).Holds a ∧ (Cycles.labelFrame c).eval a = true :=
  fun h => PacketBarrier.Replay.source_unsat
    ((direct_cycles_exact PacketBarrier.Replay.source_shape).mp h)

theorem cycles_fit :
    let c := Direct.compileRaw (raw PacketBarrier.Replay.flipped)
    ∃ a, (Cycles.cycleBoard (supportEdges c)).Holds a ∧ (Cycles.labelFrame c).eval a = true :=
  (direct_cycles_exact PacketBarrier.Replay.flipped_shape).mpr PacketBarrier.Replay.flipped_sat

def dense : CNF Nat :=
  ([[1,2,3],[1,2,4],[1,3,4],[2,3,4]] : List (List Nat)).map (List.map (·,true))

theorem dense_shape : dense.IsExactThreeDistinct := by decide +kernel

theorem dense_not_linear : ¬ SourceLinear dense := by
  unfold SourceLinear
  decide +kernel

private def anchorRow : Clause Nat := [(5,true),(6,true),(7,true)]
private def anchorTriple : Anchor := ((5,true),(6,true),(7,true))
def allVisible : PairModes.Edge := leg anchorTriple (8,true)

theorem extra_packet : allVisible ∈ extract (raw dense) ∧ allVisible ∉ plant dense := by
  refine ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨anchorRow,by decide +kernel,?_⟩),by decide +kernel⟩
  have frame : framed (raw dense,anchorRow) = (raw dense,anchorTriple) := by decide +kernel
  have ready : base (raw dense,anchorTriple) = true := by decide +kernel
  have tail : (8,true) ∈ tails (raw dense,anchorTriple) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_dedup.mpr (by decide +kernel),by decide +kernel⟩
  rw [fromRow,frame,show anchorRow.length = 3 from rfl,show ((3 : Nat) == 3) = true from rfl,
    ready,Bool.and_self,ite_eq_left (rfl : true = true)]
  exact List.mem_map.mpr ⟨(8,true),List.mem_filter.mpr ⟨tail,by decide +kernel⟩,rfl⟩

#eval ((plant dense).length,(extract (raw dense)).length)

private def sourceGraph := supportEdges (Direct.compileRaw (raw PacketBarrier.Replay.source))
private def flippedGraph := supportEdges (Direct.compileRaw (raw PacketBarrier.Replay.flipped))

#eval (sourceGraph.length,flippedGraph.length,sourceGraph == flippedGraph)

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Replay
