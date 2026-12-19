import ResidualLinearPacketCycleBatchNative
import ReplayNonGrowingPivotPacketBarrier1633

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Batch.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 5400000
set_option maxRecDepth 20000

def disjointTriangles : Menus :=
  [(((0,1),true),((4,5),true)),
   (((1,2),true),((5,6),true)),
   (((0,2),true),((4,6),true))]

def conflictingLoops : Menus :=
  [(((0,0),true),((1,1),true))]

def sharedChord : Menus :=
  [(((0,1),true),((20,21),true)),
   (((1,2),true),((22,23),true)),
   (((2,3),true),((24,25),true)),
   (((0,3),false),((26,27),true)),
   (((10,11),true),((0,2),false))]

private def survived (ms : Menus) (bs : List Bool) : Bool :=
  (badRows ms).all fun r =>
    (involved (catalogue ms) r).any fun p => !(p.1.2 == bitAt bs p.1.1)

theorem disjoint_triangles_decided : attempt disjointTriangles = some true := by decide +kernel

theorem bad_loops_compete : attempt conflictingLoops = some false := by decide +kernel

theorem overlapping_false_positive :
    attempt sharedChord = none ∧ survived sharedChord [] = true ∧ (learn sharedChord []).isSome = true := by
  decide +kernel

def anchoredSource : CNF Nat :=
  [[(0,true),(1,true),(3,true)],[(1,true),(2,true),(4,true)],[(0,true),(2,true),(5,true)]]

theorem anchored_source_model : anchoredSource.NAESatisfiable :=
  ⟨fun v => [0,2].contains v,by decide +kernel⟩

theorem anchored_source_linear :
    CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.SourceLinear anchoredSource := by
  unfold CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.SourceLinear
  decide +kernel

private def trace (f : CNF Nat) : Nat × Nat × Option Bool :=
  let ms := read (compiled f)
  ((fullBoard ms).length,(badRows ms).length,attempt ms)

#eval
  (trace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.PacketBarrier.Replay.source,
   trace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.PacketBarrier.Replay.flipped)

#eval (conflictBody disjointTriangles,conflictBody conflictingLoops,
  (fullBoard sharedChord).length,(badRows sharedChord).length,survived sharedChord [],learn sharedChord [])

#eval (trace anchoredSource)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Batch.Replay
