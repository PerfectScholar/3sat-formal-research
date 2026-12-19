import ResidualNAEQuadraticParityCoreClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Controls

set_option maxHeartbeats 3900000
set_option maxRecDepth 18000

def bipartite (single : Bool) : Energy :=
  (-7,[((0,3),1),((0,4),-1),((0,5),-1),((1,3),-1),
     ((1,4),if single then -1 else 1),((1,5),-1),((2,3),-1),((2,4),-1),((2,5),-1)])

def theta (frustrated : Bool) : Energy :=
  (-4,[((0,1),if frustrated then 2 else -2),((0,2),-1),((2,3),-1),((1,3),-1),
     ((0,4),-1),((4,5),-1),((1,5),-1)])

private def shared (s : Account) : Option Nat :=
  (s.2.find? (fun r => r.1.1 == (0,1))).map Prod.snd

private def steps (f : Energy) :=
  let first := tick (0,initial f.2)
  let second := tick first
  ((first.1,shared first),(second.1,shared second))

private def trace (e : Energy) :=
  let cs := initial e.2
  let paid := account e
  ((core (cs.map Prod.fst)).length,paid.1,paid.2.length,(pins e).length,
    TrianglePacking.run e,run e)

#eval (trace (bipartite true),trace (bipartite false))
#eval (steps (theta true),steps (theta false))

theorem two_conflicts_spend_the_same_edge_in_successive_rounds :
    steps (theta true) = ((2,some 2),(4,none)) ∧
      steps (theta false) = ((0,some 4),(0,some 4)) := by
  decide +kernel

theorem triangle_free_controls_locate_four_rows (single : Bool) :
    TrianglePacking.selected (bipartite single).2 = [] ∧
      (core ((initial (bipartite single).2).map Prod.fst)).length = 4 := by
  cases single <;> decide +kernel

theorem one_expensive_parity_accepts :
    TrianglePacking.run (bipartite true) = none ∧ run (bipartite true) = some true := by
  decide +kernel

theorem second_expensive_parity_rejects :
    TrianglePacking.run (bipartite false) = none ∧ run (bipartite false) = some false := by
  decide +kernel

#print axioms two_conflicts_spend_the_same_edge_in_successive_rounds
#print axioms triangle_free_controls_locate_four_rows
#print axioms one_expensive_parity_accepts
#print axioms second_expensive_parity_rejects

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Controls
