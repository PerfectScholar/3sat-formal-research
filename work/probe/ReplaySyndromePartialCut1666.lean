import ResidualLinearPacketSyndromePartialCut

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.Replay

open _root_.BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

def squareMenus : Menus :=
  [(((0,2),true),((0,3),true)),(((1,2),true),((1,3),true)),
   (((0,1),true),((0,4),true)),(((2,3),true),((2,4),true))]

def left : Board := [((0,2),true),((0,3),false)]
def oddRight : Board := [((1,2),true),((1,3),true)]
def evenRight : Board := [((1,2),true),((1,3),false)]

theorem square_closure :
    (allEdges squareMenus).Nodup ∧
      (Closure.closed squareMenus).2.map List.length = [3,1,3,1,3,1,3,1] := by
  decide +kernel

theorem square_detects_joint_conflict :
    check left = true ∧ check oddRight = true ∧ check evenRight = true ∧
      check (left ++ oddRight) = false ∧ check (left ++ evenRight) = true := by
  decide +kernel

#eval ((Closure.closed squareMenus).2.map List.length,
  [check left,check oddRight,check evenRight,check (left ++ oddRight),check (left ++ evenRight)])

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.Replay
