import AffineConditionalSyndromeSharedTernaryNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTernary

open Cslib.Logic.PL SharedChoice

private def oneUnit : CNF Nat := [[(0,true)]]

private def opposedUnits : CNF Nat := [[(0,true)],[(0,false)]]

private def emptyRow : CNF Nat := [[]]

private def fixedAssignment (v : Nat) : Bool := v == 0 || v == 1 || v == 7

theorem oneUnit_counterexample :
    (independent (challenge oneUnit)).eval fixedAssignment = true ∧
      (panel (challenge oneUnit) false).eval fixedAssignment = false ∧
      (panel (challenge oneUnit) true).eval fixedAssignment = false := by
  decide +kernel

theorem opposedUnits_safe : Safe (challenge opposedUnits) := by
  by_contra failure
  obtain ⟨a,eval⟩ := unsafe_implies_sat (by simp [opposedUnits]) failure
  simp [opposedUnits,CNF.eval_cons,Clause.eval_cons,Literal.eval] at eval

theorem emptyRow_safe : Safe (challenge emptyRow) := by
  by_contra failure
  obtain ⟨a,eval⟩ := unsafe_implies_sat (by simp [emptyRow]) failure
  simp [emptyRow,CNF.eval_cons] at eval

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTernary
