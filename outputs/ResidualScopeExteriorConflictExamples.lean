import ResidualScopeExteriorConflictDecision

/-! A common inside variable can join the unsigned graph without joining the possible contradictions. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.ConflictComponents.Examples

open Cslib.Logic.PL

def opposite (v w : Nat) : CNF Nat := [[(v,true),(w,true)],[(v,false),(w,false)]]

def connected : CNF Nat := opposite 1 4 ++ opposite 2 5 ++ opposite 3 6 ++
  [[(0,true),(1,true)],[(0,true),(2,true)],[(0,true),(3,true)]]

def query : Query := (connected,[0,1,2,3])

set_option maxHeartbeats 1200000 in
theorem parts_exact : (parts query).Perm [opposite 1 4,opposite 2 5,opposite 3 6] := by decide +kernel

theorem global_bipolar : (Polarity.bipolar query.1 query.2).length = 3 := by decide +kernel

theorem local_bipolar : ∀ g ∈ parts query, (Polarity.bipolar g query.2).length = 1 := by
  have tested : [opposite 1 4,opposite 2 5,opposite 3 6].all
      (fun g => decide ((Polarity.bipolar g query.2).length = 1)) = true := by decide +kernel
  intro g found
  exact of_decide_eq_true (List.all_eq_true.mp tested g (parts_exact.mem_iff.mp found))

theorem connected_universal : Universal query.1 query.2 := by
  intro a
  let x (v : Nat) := v == 0 || !(a (v+3))
  refine ⟨x,?_⟩
  have u0 : blend query.2 x a 0 = true := by simp [query,blend,x]
  have u1 : blend query.2 x a 1 = !a 4 := by simp [query,blend,x]
  have u2 : blend query.2 x a 2 = !a 5 := by simp [query,blend,x]
  have u3 : blend query.2 x a 3 = !a 6 := by simp [query,blend,x]
  have a4 : blend query.2 x a 4 = a 4 := by simp [query,blend]
  have a5 : blend query.2 x a 5 = a 5 := by simp [query,blend]
  have a6 : blend query.2 x a 6 = a 6 := by simp [query,blend]
  change CNF.eval (blend query.2 x a) connected = true
  cases b4 : a 4 <;> cases b5 : a 5 <;> cases b6 : a 6 <;>
    simp [connected,opposite,CNF.eval_cons,Clause.eval_cons,Literal.eval,u0,u1,u2,u3,a4,a5,a6,b4,b5,b6]

theorem budget_two : Polarity.check 2 query = none ∧ check 2 query = some true := by
  have narrow : Polarity.binaryInside query.1 query.2 = true := by decide +kernel
  have no : (Polarity.check 2 query).isSome = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have limit := ((Polarity.check_ready 2 query).mp yes).1
    simp [global_bipolar] at limit
  have yes : (check 2 query).isSome = true := check_ready narrow (fun g hg => by simp [local_bipolar g hg])
  refine ⟨by simpa using no,?_⟩
  cases h : check 2 query with
  | none => simp [h] at yes
  | some bit => rw [(check_exact h).mpr connected_universal]

end CanonicalResidual.PinSummary.ExteriorScope.ConflictComponents.Examples
