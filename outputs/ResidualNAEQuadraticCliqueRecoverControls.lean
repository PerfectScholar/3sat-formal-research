import ResidualNAEQuadraticCliqueRecoveredThreshold

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 8500000
set_option maxRecDepth 30000

private def names : List Nat := [7,42,66,12,18,101]
private def baseline : Nat := 2^24
private def entries : List VertexWeight := names.zip (NarrowBand.shift baseline [0,1,1,1,1,4])
private def edges : List Coupling := (weightedRows entries).reverse
private def input (slack : Int) : Energy := (slack-(diagonal entries : Int),edges)

private def changed : List Coupling := edges.map (fun r =>
  if r.1 == edge 18 101 then (r.1,r.2+1) else r)

private def paired (r : Clause Nat) : CNF Nat := [r,r.map flipLiteral]

private def plainRow : Clause Nat := [(0,true),(1,true),(2,true)]

private def raw : CNF Nat := paired plainRow ++ paired plainRow ++
  paired [(1,true),(2,true),(3,true)] ++ paired [(1,true),(2,true),(3,false)]

#eval ((fast 2 (input 3),fast 2 (input 4),fast 0 (input (-1))),
  ((recoverOn edges names).isSome,(recoverOn changed names).isSome),
  (compile raw,solve 1 raw))

theorem same_anchor_distinct_global_support :
    guess edges names = guess changed names ∧ recoverOn edges names = some entries ∧
      recoverOn changed names = none := by
  decide +kernel

theorem nearby_thresholds : fast 2 (input 3) = some false ∧ fast 2 (input 4) = some true := by
  decide +kernel

theorem negative_slack_without_table : fast 0 (input (-1)) = some false := by
  decide +kernel

theorem raw_new_branch :
    compile raw = some (-8,[((0,1),4),((0,2),4),((1,2),8)]) ∧
      (compile raw).bind (fast 1) = some true ∧ solve 1 raw = some true := by
  exact ⟨rfl,rfl,rfl⟩

#print axioms same_anchor_distinct_global_support
#print axioms nearby_thresholds
#print axioms negative_slack_without_table
#print axioms raw_new_branch

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Controls
