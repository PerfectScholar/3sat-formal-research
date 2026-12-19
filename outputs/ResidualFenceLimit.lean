import ResidualFenceRecovery

/-! Three extra clauses preserve the source projection but defeat the link proposals. -/
namespace CanonicalResidual.FenceLinks

open Cslib.Logic.PL ScopePadding

theorem add_positive_fence_projects (k : Nat) (f extra : CNF Nat)
    (covered : ∀ r ∈ extra, ∃ u < fenceSize (autarkyCap k), (u,true) ∈ r)
    (x : Nat → Bool) :
    (∃ a : Nat → Bool, (autarkyPad k f ++ extra).eval a = true ∧ a ∘ renamed (autarkyCap k) = x) ↔
      f.eval x = true := by
  constructor
  · rintro ⟨a,checked,reading⟩
    have old : (autarkyPad k f).eval a = true := by
      rw [CNF.eval_append,Bool.and_eq_true] at checked
      exact checked.1
    rw [← reading]
    exact autarkyPad_projects k f a old
  · intro model
    let a := lift (autarkyCap k) x
    refine ⟨a,?_,lift_read _ _⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨autarkyPad_lift k f x model,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨u,small,marked⟩ := covered r hr
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(u,true),marked,by simp [a,lift,small]⟩

def negativeSource : CNF Nat := [[(0,false),(1,false),(2,false)]]

def redundantRows : CNF Nat :=
  [[(0,true),(18,false),(19,false)],[(0,true),(18,false),(20,false)],[(0,true),(19,false),(20,false)]]

def blocked : CNF Nat := autarkyPad 1 negativeSource ++ redundantRows

theorem blocked_projection (x : Nat → Bool) :
    (∃ a : Nat → Bool, blocked.eval a = true ∧ a ∘ renamed (autarkyCap 1) = x) ↔
      negativeSource.eval x = true := by
  apply add_positive_fence_projects
  intro r hr
  refine ⟨0,by decide,?_⟩
  simp only [redundantRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp

def smallSource : Clause Nat := [(4,false),(5,false),(6,false)]

def smallPad : CNF Nat :=
  [smallSource,[(0,false),(1,true),(4,true)],[(0,true),(2,true),(4,true)],[(0,true),(3,true),(4,true)],
    [(0,false),(1,true),(5,true)],[(0,true),(2,true),(5,true)],[(0,true),(3,true),(5,true)],
    [(0,false),(1,true),(6,true)],[(0,true),(2,true),(6,true)],[(0,true),(3,true),(6,true)],
    [(0,false),(1,true),(2,true)],[(0,false),(1,true),(3,true)],[(0,true),(2,true),(3,true)]]

def smallBlocked : CNF Nat :=
  smallPad ++ [[(0,true),(4,false),(5,false)],[(0,true),(4,false),(6,false)],
    [(0,true),(5,false),(6,false)]]

theorem small_projection (x : Nat → Bool) :
    (∃ a : Nat → Bool, smallBlocked.eval a = true ∧ ∀ n : Nat, 4 ≤ n → a n = x n) ↔
      smallSource.eval x = true := by
  constructor
  · rintro ⟨a,model,agree⟩
    have row : smallSource.eval a = true := (CNF.eval_eq_true_iff ..).mp model _ (by simp [smallBlocked,smallPad])
    simpa [smallSource,Clause.eval_cons,Literal.eval,agree 4 (by decide),agree 5 (by decide),
      agree 6 (by decide)] using row
  · intro model
    let a (n : Nat) := if n < 4 then true else x n
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,fun n hn => by simp [a,not_lt_of_ge hn]⟩
    have checked : smallBlocked.all (fun r => r == smallSource ||
        r.any (fun l => decide (l.1 < 4) && l.2)) = true := by decide
    intro r hr
    have admissible := List.all_eq_true.mp checked r hr
    simp only [Bool.or_eq_true] at admissible
    rcases admissible with source | other
    · have same := eq_of_beq source
      subst r
      simpa [smallSource,Clause.eval_cons,Literal.eval,a] using model
    · obtain ⟨l,hl,hbit⟩ := List.any_eq_true.mp other
      simp only [Bool.and_eq_true] at hbit
      obtain ⟨small,positive⟩ := hbit
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [a,of_decide_eq_true small,positive]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem small_blocked_test :
    step smallPad = [smallSource] ∧ smallBlocked.length = 16 ∧ step smallBlocked = smallBlocked := by decide

end CanonicalResidual.FenceLinks

#print axioms CanonicalResidual.FenceLinks.blocked_projection
#print axioms CanonicalResidual.FenceLinks.small_projection
#print axioms CanonicalResidual.FenceLinks.small_blocked_test
