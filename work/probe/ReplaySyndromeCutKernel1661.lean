import ResidualLinearPacketSyndromeClosureNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.Replay

open _root_.BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 4500000

def sample : Menus :=
  [(((0,1),false),((1,2),false)), (((0,2),false),((20,21),false)),
   (((3,4),false),((6,7),false)), (((4,5),false),((7,8),false)),
   (((3,5),false),((6,8),false))]

theorem active_round :
    let q := Closure.staged sample
    let out := PairClosure.close q
    (allEdges sample).Nodup ∧ q.2.1.length = 5 ∧ out.2.1.length = 3 ∧
      (PairClosure.asInstance out).2 =
        [[[false,false,false],[false,true,false],[false,false,true]],[[false,false,false]],
         [[false,false,false],[false,true,false],[false,false,true]],[[false,false,false]],
         [[false,false,false],[false,true,false],[false,false,true]],[[false,false,false]]] := by
  decide +kernel

#eval ((Closure.staged sample).1, (Closure.staged sample).2.1.length, Closure.closed sample)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.Replay
