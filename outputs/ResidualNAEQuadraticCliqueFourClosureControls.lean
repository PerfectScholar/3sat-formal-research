import ResidualNAEQuadraticCliqueFourClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Closure.Controls

open Iteration (Feasible)

private def p : Ports := (0,1,2,3)
private def q : Ports := (0,1,2,10)

private theorem p_ordered : Ordered p := by unfold Ordered p; decide
private theorem q_ordered : Ordered q := by unfold Ordered q; decide

private def wing (ports : Ports) (u v : Nat) (k : Int) (flip : Bool) : List Coupling :=
  [((ports.1,u),k),((ports.2.1,u),if flip then -2*k else k),
    ((ports.2.2.1,v),if flip then k else 2*k),((ports.2.2.2,v),k),((u,v),-2*k)]

private def graph : List Coupling :=
  wing p 4 5 1 true ++ wing p 6 7 1 false ++
    wing q 11 12 2 true ++ wing q 13 14 2 false ++ [((3,10),2)]

private def first (target : Int) : Option Energy := Select.rewriteAt 60 (target,graph) p

private def second (target : Int) : Option Energy := (first target).bind (fun e => Select.rewriteAt 60 e q)

private def path : Energy := (-3,[((0,1),-1),((1,2),1),((2,3),-1)])

attribute [local irreducible] Select.rewriteAt in
theorem overlap_feasible {target : Int} {a b : Energy} (ha : first target = some a)
    (hb : Select.rewriteAt 60 a q = some b) : Feasible b ↔ Feasible (target,graph) := by
  change Select.rewriteAt 60 (target,graph) p = some a at ha
  exact (Select.rewrite_exact (clauses := 60) (e := a) (p := q) q_ordered hb).trans
    (Select.rewrite_exact (clauses := 60) (e := (target,graph)) (p := p) p_ordered ha)

attribute [local irreducible] Select.rewriteAt Select.selectedScale in
theorem overlap_second_unscaled {target : Int} {a : Energy} (ha : first target = some a)
    (two : Select.selectedScale (64*60) 60 (target,graph) p = 2) :
    Select.selectedScale (64*60) 60 a q = 1 := by
  change Select.rewriteAt 60 (target,graph) p = some a at ha
  exact Select.selected_scale_of_uniform (64*60) 60 a q_ordered
    (Select.rewrite_doubled_uniform (clauses := 60) (e := (target,graph)) (p := p)
      p_ordered ha two)

#guard Select.selectedScale (64*60) 60 (-34,graph) p = 2
#guard (first (-34)).map (fun e => (e.1,e.2.length,Select.selectedScale (64*60) 60 e q)) = some (-51,16,1)
#guard (second (-34)).map (fun e => (e.1,e.2.length)) = some (-13,5)

#guard (second (-34)).bind (PairBoundary.run 60) = some true
#guard (second (-35)).bind (PairBoundary.run 60) = some false
#guard (close 8 path).2.length < path.2.length
#guard (next 8 (close 8 path)).isNone
#guard solve [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]] = some true

#eval (Select.selectedScale (64*60) 60 (-34,graph) p,
  (first (-34)).map (fun e => (e.1,e.2.length,Select.selectedScale (64*60) 60 e q)),second (-34))

#print axioms overlap_feasible
#print axioms overlap_second_unscaled

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Closure.Controls
