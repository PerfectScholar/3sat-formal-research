import ResidualNAEQuadraticCliqueFiveSelectNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Select.Controls

set_option maxHeartbeats 4800000

private def cut : Names := ((0,1,2,3),4)

private def star (center : Nat) (weights : List Int) : List Coupling :=
  weights.zipIdx |>.map fun (w,i) => ((i,center),w)

private def graph : List Coupling :=
  star 5 [3,1,-1,1,3] ++ star 6 [-2,1,-1,1,2] ++ star 7 [3,1,-1,1,3]

private def witness : Nat → Bool := fun v => v == 2 || decide (5 ≤ v)

private def selected (threshold : Int) : Option Energy := rewriteAt 20 (threshold,graph) cut

theorem cut_ordered : Ordered cut := by
  unfold Ordered FourBoundary.Ordered cut
  decide

theorem selected_preserves {target : Int} {r : Energy} (hit : selected target = some r) :
    Iteration.Feasible r ↔ Iteration.Feasible (target,graph) :=
  rewrite_exact cut_ordered hit

#guard (records 20 cut graph).map (fun r => highMasks.map (value r)) =
  [[0,-4,4,-4,0],[0,4,-4,4,0],[0,-4,4,-4,0]]
#guard FiveBoundary.rewriteAt 20 (-21,graph) cut = none
#guard let chosen := selectedRecords (128*20) 20 cut graph
       ((chosen.map covered).sum,vanishes (pooled chosen)) = (10,true)
#guard (selected (-21)).map (fun e => e.2.length) = some 12
#guard ((selected (-21)).bind (FourBoundary.Closure.run 20)) = some true
#guard ((selected (-22)).bind (FourBoundary.Closure.run 20)) = some false
#guard (next 20 (-21,graph)).isSome
#guard Iteration.evalInteger graph witness = -21

#eval let chosen := selectedRecords (128*20) 20 cut graph
      ((chosen.map covered).sum,chosen.map (fun r => highMasks.map (value r)),selected (-21))

#print axioms selected_preserves

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Select.Controls
