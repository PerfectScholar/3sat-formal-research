import ResidualClosedComponentSaturation
import ResidualClosedComponentProvenance

/-! The first forced port exposes a second one, with an unchanged binary tail. -/
namespace CanonicalResidual.ClosedComponentSqueeze.Saturation

open Cslib.Logic.PL

private def start : CNF Nat :=
  [[(0,false),(1,true)],[(0,false),(1,false)],
   [(0,true),(2,false),(3,true)],[(0,true),(2,false),(3,false)],
   [(2,true),(4,true),(5,true)]]

private def medium : CNF Nat :=
  [[(2,false),(3,true)],[(2,false),(3,false)],[(2,true),(4,true),(5,true)]]

private def tail : CNF Nat := [[(4,true),(5,true)]]

set_option maxRecDepth 4200 in
set_option maxHeartbeats 1800000 in
theorem two_distinct_rounds :
    normalize 1 start = medium ∧ normalize 1 medium = tail ∧
      result 1 start = tail := by
  have first : normalize 1 start = medium := by decide
  have second : normalize 1 medium = tail := by decide
  refine ⟨first,second,?_⟩
  have s₁ : advance 1 (start,false) = (medium,false) := by
    simp only [advance,Bool.false_eq_true,ite_false,first]
    decide
  have s₂ : advance 1 (medium,false) = (tail,false) := by
    simp only [advance,Bool.false_eq_true,ite_false,second]
    decide
  have noChange : normalize 1 tail = tail := by decide
  have done : advance 1 (tail,false) = (tail,true) := by
    simp only [advance,Bool.false_eq_true,ite_false,noChange]
    decide
  have firstThree : (advance 1)^[3] (start,false) = (tail,true) := by
    calc
      (advance 1)^[3] (start,false) = (advance 1)^[2] (advance 1 (start,false)) :=
        Function.iterate_succ_apply _ _ _
      _ = (advance 1)^[1] (advance 1 (medium,false)) := by
        rw [s₁]
        exact Function.iterate_succ_apply _ _ _
      _ = (tail,true) := by rw [s₂,Function.iterate_one,done]
  have stopped (n : Nat) : (advance 1)^[n] (tail,true) = (tail,true) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
  change ((advance 1)^[7] (start,false)).1 = tail
  rw [show 7 = 4 + 3 by decide,Function.iterate_add_apply,firstThree,stopped]

theorem two_round_live_slice :
    (result 1 start).vars = [4,5] ∧
      Provenance.slice (result 1 start) [(2,true),(4,true),(5,true)] = [(4,true),(5,true)] ∧
      Provenance.From (result 1 start) start := by
  have residual := two_distinct_rounds.2.2
  exact ⟨by rw [residual]; decide,by rw [residual]; decide,Provenance.Repeated.result_from 1 start⟩

end CanonicalResidual.ClosedComponentSqueeze.Saturation
