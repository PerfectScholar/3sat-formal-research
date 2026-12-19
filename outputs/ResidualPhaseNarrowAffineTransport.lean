import ResidualPhaseProductParityInvariant
import SignedPropagationSubstitution

namespace CanonicalResidual.ProjectionWidth.NarrowAffine

open Cslib.Logic.PL
open ProductParityInvariant (ClosedPairs ValidClause validate_split validate_subsumption)
open SignedPropagationSubstitution (Substitution signedValue)

private theorem rename_subset (s : Substitution Nat) {p q : Clause Nat} (h : p ⊆ q) :
    p.map (SignedPropagationSubstitution.rename s) ⊆ q.map (SignedPropagationSubstitution.rename s) := by
  intro l hl
  obtain ⟨old,present,rfl⟩ := List.mem_map.mp hl
  exact List.mem_map_of_mem (h present)

/-- A signed substitution need not be injective. The parity invariant is checked
    on the image of each proof clause, whose list length is unchanged. -/
theorem transported_valid {rules : List ProductParityInvariant.Equation} (closed : ClosedPairs rules)
    (s : Substitution Nat) {u : List ProductAlphabet.Key} {ts : ProductPlan.Table}
    (width : ∀ q ∈ u, q.2.length ≤ 4)
    (base : ∀ q, (q,some true) ∈ ts → ValidClause rules (q.2.map (SignedPropagationSubstitution.rename s))) :
    ∀ q, ProductAlphabet.Derives u ts q → ValidClause rules (q.2.map (SignedPropagationSubstitution.rename s)) := by
  intro q proof
  induction proof with
  | initial hit =>
    obtain ⟨⟨p,b⟩,live,test⟩ := List.any_eq_true.mp (List.mem_filter.mp hit).2
    simp only [ProductPlan.coversYes,Bool.and_eq_true,beq_iff_eq,ProductPlan.subsetCheck_exact] at test
    obtain ⟨⟨_,rfl⟩,incl⟩ := test
    exact validate_subsumption (rename_subset s incl) (base p live)
  | weaken _ rel _ earlier =>
    exact validate_subsumption (rename_subset s
      ((ProductPlan.subsetCheck_exact _ _).mp (Bool.and_eq_true_iff.mp rel).2)) earlier
  | @resolve e r v p₀ p₁ live _ lo hi _ _ ih₀ ih₁ =>
    have small : (r.map (SignedPropagationSubstitution.rename s)).length ≤ 4 := by simpa only [List.length_map] using width _ live
    have left := rename_subset s ((ProductPlan.subsetCheck_exact _ _).mp (Bool.and_eq_true_iff.mp lo).2)
    have right := rename_subset s ((ProductPlan.subsetCheck_exact _ _).mp (Bool.and_eq_true_iff.mp hi).2)
    cases bit : (s v).2
    · exact validate_split (v := (s v).1) closed small
        (by simpa [SignedPropagationSubstitution.rename,signedValue,bit] using left)
        (by simpa [SignedPropagationSubstitution.rename,signedValue,bit] using right) ih₀ ih₁
    · exact validate_split (v := (s v).1) closed small
        (by simpa [SignedPropagationSubstitution.rename,signedValue,bit] using right)
        (by simpa [SignedPropagationSubstitution.rename,signedValue,bit] using left) ih₁ ih₀

end CanonicalResidual.ProjectionWidth.NarrowAffine

#print axioms CanonicalResidual.ProjectionWidth.NarrowAffine.transported_valid
