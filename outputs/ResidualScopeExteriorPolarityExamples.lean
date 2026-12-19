import ResidualScopeExteriorPolarity

/-! A common completion follows from one-sign exterior variables and fails with two signs. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.Polarity

open Cslib.Logic.PL

theorem unate_common_completion {f : CNF Nat} {s : List Nat} (oneSign : bipolar f s = []) :
    Universal f s ↔ ∃ x : Nat → Bool, ∀ a : Nat → Bool, f.eval (blend s x a) = true := by
  constructor
  · intro cover
    let a₀ : Nat → Bool := fun _ => false
    obtain ⟨x,yes⟩ := cover (adverse f (bipolar f s) a₀)
    have hit : (trim f s []).eval (blend s x a₀) = true := by
      have same := trim_eval f s x a₀
      dsimp only at same
      rw [oneSign] at same yes
      exact same.trans yes
    refine ⟨x,fun a => trim_model (s := s) (b := []) ?_⟩
    rw [trim_exterior_congr f s [] x a a₀ (by simp)]
    exact hit
  · rintro ⟨x,all⟩ a
    exact ⟨x,all a⟩

namespace Examples

def opposite : CNF Nat := [[(0,true),(1,true)],[(0,false),(1,false)]]

theorem opposite_eval (a : Nat → Bool) : opposite.eval a = (a 0 != a 1) := by
  cases p : a 0 <;> cases q : a 1 <;> simp [opposite,CNF.eval_cons,Clause.eval_cons,Literal.eval,p,q]

theorem opposite_universal : Universal opposite [0] := by
  intro a
  refine ⟨fun _ => !a 1,?_⟩
  rw [opposite_eval]
  cases h : a 1 <;> simp [blend,h]

theorem opposite_no_common : ¬∃ x : Nat → Bool, ∀ a : Nat → Bool,
    opposite.eval (blend [0] x a) = true := by
  rintro ⟨x,yes⟩
  have found := yes (fun _ => x 0)
  rw [opposite_eval] at found
  simp [blend] at found

theorem opposite_budget : check 1 (opposite,[0]) = none ∧ check 2 (opposite,[0]) = some true := by
  have names : bipolar opposite [0] = [1] := by decide +kernel
  have inner : binaryInside (prepare (opposite,[0])).1.1 [0] = true := by decide +kernel
  have rejected : (check 1 (opposite,[0])).isSome = false := by
    apply Bool.eq_false_of_not_eq_true
    intro ok
    have room := ((check_ready 1 (opposite,[0])).mp ok).1
    simp [names] at room
  have accepted : (check 2 (opposite,[0])).isSome = true :=
    (check_ready 2 (opposite,[0])).mpr ⟨by simp [names],inner⟩
  constructor
  · simpa using rejected
  · cases h : check 2 (opposite,[0]) with
    | none => simp [h] at accepted
    | some b => rw [(check_exact h).mpr opposite_universal]

end Examples

end CanonicalResidual.PinSummary.ExteriorScope.Polarity
