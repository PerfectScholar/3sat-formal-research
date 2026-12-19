import ResidualGuardedLayerBankHardness

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Controls

open Cslib.Logic.PL

def plans (changed : Bool) : Plans :=
  [[[(1,false)],[(1,changed),(2,true)]],[[(2,false)]]]

def context (pin : Bool) : CNF Nat := [[(1,pin)],[(0,true),(1,false),(2,false)]]

def fixture (pin changed : Bool) : Query := (context pin,plans changed)

theorem prunes_redundant (pin : Bool) : (normalize (fixture pin false)).2 = [[[(1,false)]],[[(2,false)]]] := by
  cases pin <;> decide +kernel

theorem unpruned_no_mask (pin : Bool) : ¬ ∃ m, Compatible (fixture pin false) m := by
  rintro ⟨m,ready⟩
  have first := ready.2 (2,true) (by cases pin <;> decide +kernel)
  have second := ready.2 (2,false) (by cases pin <;> decide +kernel)
  simp [Literal.eval] at first second
  exact Bool.false_ne_true (second.symm.trans first)

theorem same_exterior_supports : (source (fixture true false)).map (List.map Prod.fst) =
    (source (fixture false false)).map (List.map Prod.fst) := rfl

theorem checked_pair (pin : Bool) : checked (source (fixture pin false),fixture pin false) = some (!pin) := by
  cases pin <;> decide +kernel

theorem paired_models (pin : Bool) : (source (fixture pin false)).Satisfiable ↔ pin = false := by
  have result := checked_exact (checked_pair pin)
  cases pin <;> simpa using result.symm

theorem changed_supports : (source (fixture false true)).map (List.map Prod.fst) =
    (source (fixture false false)).map (List.map Prod.fst) := rfl

theorem changed_declines : checked (source (fixture false true),fixture false true) = none := by
  decide +kernel

theorem changed_still_sat : (source (fixture false true)).Satisfiable := by
  apply (source_sat _).mpr
  refine ⟨fun _ => false,by decide +kernel,?_⟩
  intro p used
  simp only [fixture,plans,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact ⟨[(1,false)],List.mem_cons_self,by simp [Literal.eval]⟩
  · exact ⟨[(2,false)],List.mem_cons_self,by simp [Literal.eval]⟩

def oppositePlans : Query := ([],[[[(0,true)],[(1,true)]],[[(0,false)],[(1,false)]]])

theorem opposite_locally_compatible : ∀ p ∈ oppositePlans.2, ∃ m, Compatible ([],[p]) m := by
  intro p used
  simp only [oppositePlans,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact local_orientation (r := [(0,true),(1,true)]) (by decide +kernel)
  · exact local_orientation (r := [(0,false),(1,false)]) (by decide +kernel)

theorem opposite_declines : checked (source oppositePlans,oppositePlans) = none := by decide +kernel

theorem opposite_sat : (source oppositePlans).Satisfiable := by
  apply (source_sat _).mpr
  refine ⟨fun v => v == 0,rfl,?_⟩
  intro p here
  simp only [oppositePlans,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl
  · exact ⟨[(0,true)],List.mem_cons_self,by simp [Literal.eval]⟩
  · exact ⟨[(1,false)],List.mem_cons_of_mem _ List.mem_cons_self,by simp [Literal.eval]⟩

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Controls
