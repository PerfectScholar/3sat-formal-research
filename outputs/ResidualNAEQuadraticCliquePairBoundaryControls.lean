import ResidualNAEQuadraticCliquePairBoundaryEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 9000000
set_option maxRecDepth 42000

private def paired (c : Clause Nat) : CNF Nat := [c,c.map flipLiteral]

private def wing (x : Nat) (positive : Bool) : CNF Nat :=
  let main := paired [(0,true),(1,positive),(x,true)]
  main ++ main ++ paired [(0,true),(1,positive),(x,false)]

private def sat : CNF Nat := wing 2 true ++ wing 3 true
private def unsat : CNF Nat := wing 2 true ++ wing 3 false

private def report (f : CNF Nat) := (compile f).map (fun e =>
  let c := Articulation.reduced e
  let bs := pieces (0,1) c.2
  let picked := (candidates c.2).find? (fun p => (attempt f.length c.2 p).isSome)
  (c.1,(Articulation.splitAll c.2).length,Articulation.fast f.length e,picked,bs.map List.length,
    arm f.length (0,1) bs false,arm f.length (0,1) bs true,search f.length c.2,solve f))

private def wingCosts (f : CNF Nat) := (compile f).map (fun e =>
  let bs := pieces (0,1) (Articulation.reduced e).2
  bs.map (fun ys => (localCost f.length (0,1) false ys,localCost f.length (0,1) true ys)))

#eval (report sat,report unsat,wingCosts sat,wingCosts unsat)

theorem raw_inputs_reach_the_pair_branch :
    (compile sat).bind (Articulation.fast sat.length) = none ∧
    (compile unsat).bind (Articulation.fast unsat.length) = none ∧
    solve sat = some true ∧ solve unsat = some false := by
  decide +kernel

theorem raw_pair_discovery :
    (compile sat).map (fun e => let c := Articulation.reduced e
      (candidates c.2).find? (fun p => (attempt sat.length c.2 p).isSome)) = some (some (0,1)) ∧
    (compile unsat).map (fun e => let c := Articulation.reduced e
      (candidates c.2).find? (fun p => (attempt unsat.length c.2 p).isSome)) = some (some (0,1)) := by
  decide +kernel

theorem incompatible_local_minima :
    wingCosts unsat = some [(some (-4),some 0),(some 0,some (-4))] ∧
    (compile unsat).bind (fun e => search unsat.length (Articulation.reduced e).2) = some (-4) ∧
    (compile unsat).bind (fun e => fast unsat.length (-6,e.2)) = some false := by
  decide +kernel

private def dense : List Coupling := uniform [0,1,2,3] 2

theorem boundary_edge_alone_is_not_a_split :
    (pieces (0,1) dense).length = 2 ∧ properSplit (0,1) (pieces (0,1) dense) = false ∧
      search 12 dense = none := by
  decide +kernel

#print axioms raw_inputs_reach_the_pair_branch
#print axioms raw_pair_discovery
#print axioms incompatible_local_minima
#print axioms boundary_edge_alone_is_not_a_split

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary.Controls
