import ResidualNAEQuadraticTriangleClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.TrianglePacking.Controls

set_option maxHeartbeats 3700000
set_option maxRecDepth 18000

def clique (consistent : Bool) : Energy :=
  (-8,[((0,1),1),((0,2),1),((0,3),-1),((0,4),1),((1,2),1),((1,3),-1),
     ((1,4),1),((2,3),1),((2,4),if consistent then -1 else 1),((3,4),1)])

def sharedVertex : Energy :=
  (-5,[((0,1),2),((0,2),2),((1,2),2),((0,3),3),((0,4),3),((3,4),3)])

private def trace (e : Energy) :=
  let ts := selected e.2
  ((ts.map edges),baseline ts,slack e ts,(pins e).length,Dominance.run e,run e)

#eval (trace (clique true),trace (clique false),trace sharedVertex)

theorem shared_vertex_does_not_double_count :
    (selected sharedVertex.2).length = 2 ∧ baseline (selected sharedVertex.2) = 10 := by
  decide +kernel

theorem only_external_edges_pinned (consistent : Bool) :
    selected (clique consistent).2 = [(((0,1),1),((0,2),1),((1,2),1))] ∧
      Budget.pins (clique consistent) = [] ∧ (pins (clique consistent)).length = 7 := by
  cases consistent <;> decide +kernel

theorem consistent_outside_accepts :
    Dominance.run (clique true) = none ∧ run (clique true) = some true := by
  decide +kernel

theorem inconsistent_outside_rejects :
    Dominance.run (clique false) = none ∧ run (clique false) = some false := by
  decide +kernel

#print axioms shared_vertex_does_not_double_count
#print axioms only_external_edges_pinned
#print axioms consistent_outside_accepts
#print axioms inconsistent_outside_rejects

end CanonicalResidual.NAE.QuadraticStar.Batch.TrianglePacking.Controls
