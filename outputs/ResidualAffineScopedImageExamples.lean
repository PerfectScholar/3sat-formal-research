import ResidualAffineScopedImageQuiet

/-! A matched pair of residuals differs in satisfiability while retaining the same widths. -/
namespace CanonicalResidual.AffineScopedImage.Examples

open Cslib.Logic.PL Cslib.Complexity

private def twins (b : Bool) : CNF Nat := [[(0,true)],[(0,b)]]

theorem twins_same_size (b : Bool) :
    (image (twins b)).2.1.length = 8 ∧ (image (twins b)).2.2.length = 6 := by
  have ready : PhaseJoin.AffinePropagationBarrier.admissible (twins b) = true := by
    cases b <;> decide +kernel
  rw [image_layout,ite_eq_left ready]
  cases b <;> decide +kernel

theorem twins_quiet_and_binary (b : Bool) :
    ComponentCutAffineQuotient.report (source (twins b)) = (true,[]) ∧
    (image (twins b)).1 = true ∧ ∀ r ∈ (image (twins b)).2.2, r.length = 2 :=
  ⟨source_report_quiet _,image_live _,image_binary _⟩

theorem twins_opposite_answers (b : Bool) : Satisfiable (image (twins b)) ↔ b = true := by
  rw [image_exact]
  cases b
  · constructor
    · rintro ⟨_,a,model⟩
      cases bit : a 0 <;> simp [twins,Clause.eval_cons,Literal.eval,CNF.eval_cons,bit] at model
    · intro h
      contradiction
  · refine ⟨fun _ => rfl,fun _ => ⟨?_,fun _ => true,?_⟩⟩
    · intro r hr
      simp [twins] at hr
      subst r
      decide
    · decide +kernel

end CanonicalResidual.AffineScopedImage.Examples
