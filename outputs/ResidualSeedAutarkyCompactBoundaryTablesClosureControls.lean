import ResidualSeedAutarkyCompactBoundaryTablesClosure
import ResidualSeedAutarkyCompactBoundaryTablesGaugeControls

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Closure.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

set_option maxRecDepth 27000
set_option maxHeartbeats 5700000

def irrelevantPort : CoverEliminate.Table :=
  CoverEliminate.tableOf 3 [0,1,2] (fun key => if key.contains 0 != key.contains 1 then 0 else 1)

theorem emitting_drops_irrelevant_port :
    (CoverEliminate.Clauses.emit irrelevantPort).length = 2 ∧
    2 ∉ (CoverEliminate.Clauses.emit irrelevantPort).distinctVars := by
  decide +kernel

def lines : List (Nat × Nat × Nat) :=
  [(0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),
   (0,4,8),(3,7,2),(6,1,5),(0,7,5),(3,1,8),(6,4,2)]

def evenRows (p : Nat × Nat × Nat) : CNF Nat :=
  [[(p.1,false),(p.2.1,true),(p.2.2,true)],
   [(p.1,true),(p.2.1,false),(p.2.2,true)],
   [(p.1,true),(p.2.1,true),(p.2.2,false)],
   [(p.1,false),(p.2.1,false),(p.2.2,false)]]

def evenEq (p : Nat × Nat × Nat) : AffineEquation Nat := ⟨[p.1,p.2.1,p.2.2],false⟩

def plane : CNF Nat := lines.flatMap evenRows

def equations : XORSAT.System := lines.map evenEq

private theorem even_exact (p : Nat × Nat × Nat) (a : Nat → Bool) :
    (evenRows p).eval a = true ↔ (evenEq p).Holds a := by
  cases x : a p.1 <;> cases y : a p.2.1 <;> cases z : a p.2.2 <;>
    simp [evenRows,evenEq,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
      AffineEquation.Holds,x,y,z,Bool.add_eq_xor,Bool.zero_eq_false]

theorem plane_affine (a : Nat → Bool) : plane.eval a = true ↔ equations.Holds a := by
  simp only [plane,equations,CNF.eval_eq_true_iff,List.forall_mem_flatMap,AffineSystem.Holds,List.forall_mem_map]
  exact forall_congr' (fun p => forall_congr' (fun _ => (CNF.eval_eq_true_iff ..).symm.trans (even_exact p a)))

theorem plane_satisfiable : plane.Satisfiable :=
  ⟨fun _ => false,by decide +kernel⟩

/-- The nine coordinates are fixed even when the binary restriction closure leaves them in place. -/
theorem plane_forces_zero {a : Nat → Bool} (model : plane.eval a = true) {v : Nat} (hv : v < 9) :
    a v = false := by
  have blocked : (List.range 9).all (fun x =>
      !XORSAT.solve (equations ++ [CoverEliminate.Stabilizer.fixed x true])) = true := by
    decide +kernel
  have no := List.all_eq_true.mp blocked v (List.mem_range.mpr hv)
  by_contra other
  have on : a v = true := by simpa only [Bool.ne_false_iff] using other
  have yes : XORSAT.solve (equations ++ [CoverEliminate.Stabilizer.fixed v true]) = true := by
    apply (XORSAT.solve_eq_true_iff _).mpr
    refine ⟨a,?_⟩
    simp only [AffineSystem.Holds,List.forall_mem_append,List.forall_mem_singleton]
    refine ⟨(plane_affine a).mp model,?_⟩
    simp [CoverEliminate.Stabilizer.fixed,AffineEquation.Holds,on]
  rw [yes] at no
  contradiction

#print axioms emitting_drops_irrelevant_port
#print axioms plane_affine
#print axioms plane_satisfiable
#print axioms plane_forces_zero

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Closure.Controls
