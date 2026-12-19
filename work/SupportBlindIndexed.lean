import SupportBlindShape

/-! Uniformly encode the reduction in consecutive finite variable labels. -/
namespace SupportBlindReduction

open Cslib.Logic.PL DistinctSupports

def pack {n m : Nat} : Labels m (Fin n) → Fin (n + 3 * m + 8)
  | .inl v => ⟨v.val, by have := v.isLt; omega⟩
  | .inr (.inl (i, j)) => ⟨n + 3 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  | .inr (.inr v) => ⟨n + 3 * m + v.val, by have := v.isLt; omega⟩

theorem pack_injective {n m : Nat} : Function.Injective (pack (n := n) (m := m)) := by
  intro a b same
  have value := congrArg Fin.val same
  rcases a with v | (⟨i, j⟩ | p) <;> rcases b with w | (⟨k, l⟩ | q)
  all_goals simp only [pack] at value
  · exact congrArg Sum.inl (Fin.ext value)
  · have := v.isLt
    omega
  · have := v.isLt
    omega
  · have := w.isLt
    omega
  · have ji := j.isLt
    have li := l.isLt
    have a : i = k := Fin.ext (by omega)
    have b : j = l := Fin.ext (by omega)
    simp [a, b]
  · have := i.isLt
    have := j.isLt
    omega
  · have := w.isLt
    omega
  · have := k.isLt
    have := l.isLt
    omega
  · have same : p = q := Fin.ext (by omega)
    simp [same]

def indexed {n : Nat} (f : CNF (Fin n)) : CNF (Fin (n + 3 * f.length + 8)) :=
  (encoded f).relabel pack

theorem indexed_exact {n : Nat} (f : CNF (Fin n)) (width : ∀ c ∈ f, c.length ≤ 3)
    (a : Fin n → Bool) :
    f.eval a = true ↔ ∃ b, (indexed f).eval b = true ∧ (fun v => b (pack (source v))) = a := by
  constructor
  · intro model
    let b := Function.extend (pack (n := n) (m := f.length)) (lift f a) (fun _ => false)
    have agrees : b ∘ pack = lift f a := Function.extend_comp pack_injective _ _
    refine ⟨b, ?_, ?_⟩
    · rw [indexed, CNF.eval_relabel, agrees]
      exact lifted_model f width a model
    · funext v
      exact congrFun agrees (source v)
  · rintro ⟨b, model, same⟩
    rw [indexed, CNF.eval_relabel] at model
    change project (b ∘ pack) = a at same
    rw [← same]
    exact projected_model f width _ model

theorem indexed_sat {n : Nat} (f : CNF (Fin n)) (width : ∀ c ∈ f, c.length ≤ 3) :
    (indexed f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b, model⟩
    exact ⟨_, (indexed_exact f width _).mpr ⟨b, model, rfl⟩⟩
  · rintro ⟨a, model⟩
    obtain ⟨b, holds, _⟩ := (indexed_exact f width a).mp model
    exact ⟨b, holds⟩

theorem indexed_shape {n : Nat} (f : CNF (Fin n)) : DistinctThree (indexed f) :=
  distinct_relabel pack pack_injective (encoded f) (encoded_distinct f)

theorem indexed_clause_bound {n : Nat} (f : CNF (Fin n)) :
    (indexed f).length ≤ 7 * f.length + 13 := by
  simpa [indexed, CNF.relabel] using encoded_clause_bound f

theorem indexed_no_xor {n : Nat} (f : CNF (Fin n)) :
    AffineGateRows.extract (indexed f) = [] :=
  extraction_empty _ (indexed_shape f)

theorem indexed_affine_fixed {n : Nat} (f : CNF (Fin n)) :
    MixedAffineProjection.detach (indexed f) = ⟨[], indexed f⟩ :=
  affine_stage_retains_all _ (indexed_shape f)

private theorem empty_reduction {n : Nat} (hidden : List (Fin n)) :
    (AffineAuxiliaryProjection.reduce hidden []).1 = [] := by
  induction hidden with
  | nil => rfl
  | cons i tail ih =>
    simpa [AffineAuxiliaryProjection.reduce, AffineAuxiliaryProjection.select,
      AffineAuxiliaryProjection.after] using ih

private theorem empty_basis {n : Nat} (coordinates : List (AffineGateRows.Coord n)) :
    AffineGateRows.denseBasis coordinates [] = [] := by
  induction coordinates with
  | nil => rfl
  | cons i tail ih => simpa [AffineGateRows.denseBasis] using ih

theorem projection_fixed_of_distinct {n : Nat} (f : CNF (Fin n)) (shape : DistinctThree f) :
    (MixedAffineProjection.transform f).constraints = ⟨[], f⟩ := by
  simp [MixedAffineProjection.transform, affine_stage_retains_all f shape, MixedAffineProjection.project,
    AffineAuxiliaryProjection.compactRows, empty_reduction, empty_basis]

theorem indexed_projection_fixed {n : Nat} (f : CNF (Fin n)) :
    (MixedAffineProjection.transform (indexed f)).constraints = ⟨[], indexed f⟩ :=
  projection_fixed_of_distinct _ (indexed_shape f)

end SupportBlindReduction

#print axioms SupportBlindReduction.indexed_exact
#print axioms SupportBlindReduction.indexed_sat
#print axioms SupportBlindReduction.indexed_clause_bound
#print axioms SupportBlindReduction.indexed_no_xor
#print axioms SupportBlindReduction.indexed_affine_fixed
#print axioms SupportBlindReduction.indexed_projection_fixed
