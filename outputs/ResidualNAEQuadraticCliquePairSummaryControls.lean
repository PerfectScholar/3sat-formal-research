import ResidualNAEQuadraticCliquePairSummarySweep

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary.Summary.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 13000000
set_option maxRecDepth 46000

private def core : List Coupling :=
  [((0,1),4),((0,2),-4),((0,3),-8),((0,4),-4),((1,2),-8),((1,3),-4),((1,4),-4),
    ((2,3),-4),((2,4),-4),((3,4),-4)]

private def wing : List Coupling := [((0,5),-8),((1,5),-8)]
private def graph : List Coupling := core ++ wing

private def report (threshold : Int) (rows : List Coupling) :=
  let e : Energy := (threshold,rows)
  let new := close 24 e
  let chosen := (candidates e.2).find? (fun p => (rewriteAt 24 e p).isSome)
  (PairBoundary.fast 24 e,PairBoundary.run 24 e,chosen,(next 24 e).map (fun r =>
    (r.1,r.2.length,((r.2.find? (fun x => x.1 == (0,1))).map Prod.snd))),
    (new.1,new.2.length),run 24 e)

private def rawEdge (z : Nat) (r : Coupling) : CNF Nat :=
  let clause := [(r.1.1,true),(r.1.2,decide (0 < r.2)),(z,true)]
  let alternate := [(r.1.1,true),(r.1.2,decide (0 < r.2)),(z,false)]
  (List.replicate (r.2.natAbs/4) [clause,clause.map flipLiteral,alternate,alternate.map flipLiteral]).flatten

private def raw : CNF Nat := graph.flatMap (rawEdge 100)

private def packedRaw : CNF Nat :=
  let c : Clause Nat := [(0,true),(1,true),(2,false)]
  let d := c.map flipLiteral
  let remaining := graph.filter (fun r => !([(0,1),(0,2),(1,2)] : List Key).contains r.1)
  [c,d,c,d] ++ (remaining ++ [((1,2),-4)]).flatMap (rawEdge 100)

private def doubled (n : Nat) : List Coupling :=
  let rs := (uniform (List.range n) 2).map (fun r =>
    if r.1 == (0,1) || r.1 == (2,3) then (r.1,-2) else r)
  rs ++ [((0,n),4),((1,n),-4),((2,n+1),4),((3,n+1),-4)]

private def doubledRaw : CNF Nat :=
  let triangles : List (Clause Nat) := [
    [(0,true),(2,true),(4,true)],[(0,true),(3,true),(5,true)],
    [(1,true),(2,true),(5,true)],[(1,true),(3,true),(4,true)],
    [(0,true),(1,false),(6,true)],[(2,true),(3,false),(7,true)]]
  let rest : List Coupling := [((4,5),4),((0,6),4),((1,6),-4),((2,7),4),((3,7),-4)]
  triangles.flatMap (fun c => let d := c.map flipLiteral; [c,d,c,d]) ++ rest.flatMap (rawEdge 100)

#eval [report (-56) graph,report (-57) graph]
#eval [(compile raw).map (fun e => report e.1 e.2),(compile packedRaw).map (fun e => report e.1 e.2)]
#eval (compile doubledRaw).map (fun e => report e.1 e.2)

theorem incompatible_core_is_retained :
    patch 24 (0,1) core = (0,core) ∧ patch 24 (0,1) wing = (-8,[((0,1),-8)]) := by
  decide +kernel

theorem first_summary_coalesces_with_the_existing_edge :
    (next 24 ((-56),graph)).map (fun r => (r.1,r.2.length,(r.2.find? (fun x => x.1 == (0,1))).map Prod.snd)) =
      some (-48,10,some (-4)) := by
  decide +kernel

#guard PairBoundary.run 24 (-14,doubled 6) = none ∧ PairBoundary.run 24 (-15,doubled 6) = none ∧
  run 24 (-14,doubled 6) = some true ∧ run 24 (-15,doubled 6) = some false

#guard (next 24 (-14,doubled 6)).map (fun r => (r.1,r.2.length)) = some (-10,17) ∧
  close 24 (-14,doubled 6) = (0,[]) ∧ close 24 (-15,doubled 6) = (-1,[])

#print axioms incompatible_core_is_retained
#print axioms first_summary_coalesces_with_the_existing_edge

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary.Summary.Controls
