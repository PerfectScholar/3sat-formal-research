import AffineConditionalSyndromeSharedPureNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedPure

open Cslib.Logic.PL Cslib.Complexity SharedChoice

private def x : Clause Nat := [(0,true)]
private def y : Clause Nat := [(1,false)]
private def r₁ : Clause Nat := [(2,true),(3,true)]
private def r₂ : Clause Nat := [(2,false),(4,true)]

private def complete : Groups := [(x,r₁),(x,r₂),(y,r₁),(y,r₂)]

private def missingPair : Groups := [(x,r₁),(x,r₂),(y,r₁)]

private def mixedHead : Groups := [(x,[(5,true)]),([(1,true)],[(0,false)])]

theorem complete_accepted : commonTest complete = false ∧ decideSafety complete = some true := by
  decide +kernel

theorem missing_pair_detected : commonTest missingPair = false ∧ decideSafety missingPair = some false := by
  decide +kernel

theorem missing_pair_query : query missingPair y r₂ = [r₁,[(1,true)],[(2,true)],[(4,false)]] := by
  decide +kernel

theorem mixed_head_declined : pureTest mixedHead = false ∧ decideSafety mixedHead = none := by
  decide +kernel

theorem mixed_head_is_safe : Safe mixedHead := by
  intro a
  refine ⟨fun yes => ?_,shared_sound⟩
  have exactBase := (independent_exact ..).mp yes
  have first := exactBase (x,[(5,true)]) (by simp [mixedHead])
  have second := exactBase ([(1,true)],[(0,false)]) (by simp [mixedHead])
  have binary : ∀ l r : Clause Nat, (∃ b : Bool, (row (l,r) b).eval a = true) ↔
      l.eval a = true ∨ r.eval a = true := by
    intro l r
    constructor
    · rintro ⟨b,yes⟩
      cases b
      · exact Or.inl yes
      · exact Or.inr yes
    · rintro (yes | yes)
      · exact ⟨false,yes⟩
      · exact ⟨true,yes⟩
  apply (shared_iff mixedHead a).mpr
  simp [panel,mixedHead,row,x,CNF.eval_cons,Clause.eval_cons,Literal.eval]
  have u := (binary x [(5,true)]).mp first
  have v := (binary [(1,true)] [(0,false)]).mp second
  simp [x,Clause.eval_cons,Literal.eval] at u v
  cases phase : a 0 <;> simp [phase] at u v ⊢ <;> assumption

theorem purity_needed_for_query_rule :
    TwoSAT.solve (query mixedHead [(1,true)] [(5,true)]) = true ∧
      TwoSAT.solve (countercheck (independent mixedHead) [(1,true)] [(5,true)]) = false := by
  decide +kernel

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedPure
