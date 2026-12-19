import ResidualNAEQuadraticCliqueFiveNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Controls

set_option maxHeartbeats 3800000

private def cut : Names := ((0,1,2,3),4)

private def left : List Coupling :=
  [((0,5),3),((1,5),1),((2,5),-1),((3,5),1),((4,5),3)]

private def right : List Coupling :=
  [((0,6),-2),((1,6),1),((2,6),-1),((3,6),1),((4,6),2)]

private def graph : List Coupling := left ++ right

private def showHigh (r : Record) : Option (List Int) :=
  r.1.map fun m => highMasks.map (numerator m)

theorem ordered_cut : Ordered cut := by
  unfold Ordered cut FourBoundary.Ordered
  decide

theorem rewrites_preserve_feasibility {r : Energy} (h : rewriteAt 20 (-12,graph) cut = some r) :
    Iteration.Feasible r ↔ Iteration.Feasible (-12,graph) := by
  obtain ⟨hdegree,heq,_⟩ := rewriteAt_read h
  rw [heq]
  exact (Budget.normalize_feasible _).trans (assembly_exact ordered_cut _ hdegree)

#guard (records 20 cut graph).all (fun r => (r.1.map vanishes) == some false)
#guard vanishes (pooled (records 20 cut graph)) = true
#guard scale (pooled (records 20 cut graph)) = 2
#guard rewriteAt 20 (-12,left) cut = none
#guard rewriteAt 20 (-12,right) cut = none
#guard ((rewriteAt 20 (-12,graph) cut).map fun e => e.2.length) = some 7
#guard ((rewriteAt 20 (-12,graph) cut).bind (FourBoundary.Closure.run 20)) = some true
#guard ((rewriteAt 20 (-13,graph) cut).bind (FourBoundary.Closure.run 20)) = some false
#guard (next 20 (-12,graph)).isSome
#guard solve [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]] = some true

#eval ((records 20 cut graph).map showHigh,
  scale (pooled (records 20 cut graph)),rewriteAt 20 (-12,graph) cut)

#print axioms rewrites_preserve_feasibility

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Controls
