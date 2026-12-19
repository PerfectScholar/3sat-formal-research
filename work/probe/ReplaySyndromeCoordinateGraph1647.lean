import AffineConditionalSyndromeCoordinateComponentsNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.Split.Replay

open BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 5000000
set_option maxRecDepth 15500

private def triangleEdge (room axis other : Nat) : Edge :=
  let u := 12*room + 3*axis
  let port := if other < axis then other else other-1
  if port == 0 then (u,u+1) else if port == 1 then (u,u+2) else (u+1,u+2)

private def paired (room i j : Nat) : Menu :=
  ((triangleEdge room i j,false),(triangleEdge room j i,false))

def graph (n : Nat) : Menus :=
  (List.range n).flatMap (fun room => [paired room 0 1,paired room 0 2,paired room 0 3]) ++
  (List.range n).flatMap (fun room => [paired room 1 2,paired room 1 3,paired room 2 3])

theorem sample_simple : PairBatch.Simple.simpleCheck (allEdges (graph 2)) = true := by decide +kernel

private def graphTrace (n : Nat) :=
  let m := graph n
  let data := Closure.closed m
  (m.length,data.2.length,(CoordinateComponents.layout data.2).map List.length,
    (RePair.findPair data).isNone, RePair.solve 2 data,CoordinateComponents.attempt data)

#eval graphTrace 1
#eval graphTrace 2

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.Split.Replay

