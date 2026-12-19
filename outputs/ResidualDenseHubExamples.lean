import ResidualDenseHubNative

namespace CanonicalResidual.DenseHub.Examples

open Cslib.Logic.PL Cslib.Complexity

private def privateModel (a b : Nat) (sa sb : Bool) (v : Nat) : Bool :=
  if v == 5 then sa else if v == 11 then sb else (v != a) && (v != 6+b)

private def deletionModel (i : Nat) : Nat → Bool :=
  if i < 2 then privateModel 3 0 (i == 1) false
  else if i < 4 then privateModel 0 3 false (i == 3)
  else
    let a := (i-4)/3
    let b := (i-4)%3
    privateModel a b (a == 2) (b == 2)

theorem every_single_deletion_sat (i : Fin 13) : CNF.Satisfiable (fragment.eraseIdx i.val) := by
  have replay : ∀ j : Fin 13, CNF.eval (deletionModel j.val) (fragment.eraseIdx j.val) = true := by decide +kernel
  exact ⟨deletionModel i.val,replay i⟩

theorem both_phase_outcomes : certify ([] : CNF Nat) ∈ phaseSAT ∧ certify ([[]] : CNF Nat) ∉ phaseSAT := by
  rw [certify_exact,certify_exact]
  change ((∀ r ∈ ([] : CNF Nat), r.length ≤ 3) ∧ CNF.Satisfiable ([] : CNF Nat)) ∧
    ¬ ((∀ r ∈ ([[]] : CNF Nat), r.length ≤ 3) ∧ CNF.Satisfiable ([[]] : CNF Nat))
  refine ⟨⟨by simp,fun _ => true,rfl⟩,?_⟩
  rintro ⟨_,a,ha⟩
  have falseCase : false = true := ha
  exact Bool.noConfusion falseCase

end CanonicalResidual.DenseHub.Examples
