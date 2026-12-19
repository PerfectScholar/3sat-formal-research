import ResidualLinearPacketCycleLearning
import ReplayNonGrowingPivotPacketBarrier1633

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Replay

open Cslib.Logic.PL

set_option maxRecDepth 13000
set_option maxHeartbeats 4000000

def oddTriangle : Menus :=
  [(((0,1),true),((4,5),true)),(((1,2),true),((6,7),true)),
    (((0,2),true),((8,9),true)),(((10,11),true),((12,13),true))]

def evenTriangle : Menus :=
  [(((0,1),false),((4,5),true)),(((1,2),true),((6,7),true)),
    (((0,2),true),((8,9),true)),(((10,11),true),((12,13),true))]

def shortBan : Clause Nat := [(0,true),(1,true),(2,true)]

theorem short_conflict : learn oddTriangle [] = some shortBan := by decide +kernel

theorem still_rejects_off_cycle_change : shortBan.eval (bitAt [false,false,false,true]) = false := by
  decide +kernel

theorem on_cycle_change_fits :
    learn oddTriangle [false,false,true] = none ∧ shortBan.eval (bitAt [false,false,true]) = true := by
  decide +kernel

theorem identical_edges_opposite_results :
    edges (select oddTriangle []) = edges (select evenTriangle []) ∧ learn evenTriangle [] = none := by
  decide +kernel

private def trace (f : CNF Nat) :=
  let ms := read (compiled f)
  (ms.length, learn ms [])

#eval
  (trace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.PacketBarrier.Replay.source,
   trace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.PacketBarrier.Replay.flipped)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Replay
