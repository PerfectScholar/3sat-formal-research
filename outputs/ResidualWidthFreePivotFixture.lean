import ResidualWidthFreePivot

/-! A pair of one-sided projections can make an initially sparse pivot ineligible. -/
namespace CanonicalResidual.WidthFreePivot

open Cslib.Logic.PL
open BoundedPivot (phase localRows output)

private def ring : CNF Nat :=
  [[(3,true),(4,false)],[(3,false),(4,true)],
   [(4,true),(5,false)],[(4,false),(5,true)],
   [(5,true),(6,false)],[(5,false),(6,true)],
   [(6,true),(7,false)],[(6,false),(7,true)],
   [(7,true),(8,false)],[(7,false),(8,true)],
   [(8,true),(3,false)],[(8,false),(3,true)]]

private def tail : CNF Nat :=
  [[(1,true),(2,false)],[(0,false),(3,true)],[(0,false),(4,true)],[(0,false),(5,true)],
   [(1,false),(6,true)],[(1,false),(7,true)],[(1,false),(8,true)]] ++ ring

private def fixture : CNF Nat := [(0,true),(2,true)] :: tail
private def reorder : CNF Nat := [(2,true),(0,true)] :: tail

theorem first_two_replicate (b : Bool) :
    pick fixture = some 0 ∧ pick (reduce fixture) = some 1 ∧
    (phase (fixture,0) false).length = 1 ∧ (phase (fixture,0) true).length = 3 ∧
    (phase (reduce fixture,1) false).length = 1 ∧ (phase (reduce fixture,1) true).length = 3 ∧
    (phase (fixture,2) b).length = 1 ∧ (phase (reduce (reduce fixture),2) b).length = 3 := by
  cases b <;> decide

set_option maxRecDepth 8192 in
theorem initially_sparse_survives :
    (∀ r ∈ fixture, r.length = 2) ∧ fixture.Nodup ∧ fixture.eval (fun _ => true) = true ∧
    SinglePairPivot.eligible (fixture,2) = true ∧ 2 ∈ (prepare fixture).vars ∧ pick (prepare fixture) = none := by
  refine ⟨?_,by decide,by decide,by decide,by decide,prepare_fixed _⟩
  intro r hr
  have checked : fixture.all (fun row => decide (row.length = 2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checked r hr)

set_option maxRecDepth 8192 in
theorem reordering_one_clause_removes_pivot :
    (∀ a : Nat → Bool, fixture.eval a = reorder.eval a) ∧ pick reorder = some 2 ∧ 2 ∉ (prepare reorder).vars := by
  refine ⟨?_,by decide,by decide⟩
  intro a
  simp only [fixture,reorder,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false]
  rw [Bool.or_comm]

theorem equality_step_is_accepted :
    let f : CNF Nat := [[(0,true),(1,true)],[(0,true),(2,true)],[(0,false),(3,true)],[(0,false),(4,true)]]
    (phase (f,0) false).length * (phase (f,0) true).length = (localRows (f,0)).length ∧
      pick f = some 0 ∧ (reduce f).length = f.length ∧ 0 ∉ (reduce f).vars := by
  decide

end CanonicalResidual.WidthFreePivot

#print axioms CanonicalResidual.WidthFreePivot.first_two_replicate
#print axioms CanonicalResidual.WidthFreePivot.initially_sparse_survives
#print axioms CanonicalResidual.WidthFreePivot.reordering_one_clause_removes_pivot
#print axioms CanonicalResidual.WidthFreePivot.equality_step_is_accepted
