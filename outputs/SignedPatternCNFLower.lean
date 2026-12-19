import GroupedBooleanIdentity
import Mathlib.Data.Fintype.Powerset

/-! A disjoint family of clauses needs exponentially many signed products. -/

namespace SignedPatternCNFLower

open AffinePivotDefect (F₂)
open BooleanSquarefree BooleanSignedPatterns BooleanPatternSpan
open GroupedBooleanSubstitution (scaled_value)
open Module Submodule
open scoped BigOperators

noncomputable section

variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]

def accept (x y : A → F₂) : F₂ := ∏ i, if x i = 1 then 1 else y i

private def side (embedding : A → (A ⊕ A)) (p : Pattern (A ⊕ A)) : Pattern A :=
  ⟨Finset.univ.filter (fun i => embedding i ∈ p.positive),
    Finset.univ.filter (fun i => embedding i ∈ p.negative)⟩

private theorem split_pattern (p : Pattern (A ⊕ A)) (x y : A → F₂) :
    patternValue (Sum.elim x y) p =
      patternValue x (side Sum.inl p) * patternValue y (side Sum.inr p) := by
  rw [← mask_product p Finset.univ (Finset.subset_univ _) (Finset.subset_univ _) (Sum.elim x y)]
  rw [Fintype.prod_sum_type]
  have l (i : A) : mask p (.inl i) (x i) = mask (side Sum.inl p) i (x i) := by simp [mask, side]
  have r (i : A) : mask p (.inr i) (y i) = mask (side Sum.inr p) i (y i) := by simp [mask, side]
  simp only [Sum.elim_inl, Sum.elim_inr, l, r,
    mask_product _ _ (Finset.subset_univ _) (Finset.subset_univ _)]

private def zeroAt (s : Finset A) (i : A) : F₂ := if i ∈ s then 0 else 1

private theorem accept_restriction (s : Finset A) (y : A → F₂) :
    accept (zeroAt s) y = term y s := by
  unfold accept term
  have check (i : A) : (if zeroAt s i = 1 then (1 : F₂) else y i) =
      if i ∈ s then y i else 1 := by
    by_cases h : i ∈ s <;> simp [zeroAt, h]
  simp_rw [check]
  rw [← Finset.prod_filter]
  have whereZero : Finset.univ.filter (fun i => i ∈ s) = s := by
    ext i
    simp
  rw [whereZero]

theorem group_lower_bound (patterns : J → Pattern (A ⊕ A)) (weight : J → F₂)
    (represents : ∀ x y : A → F₂, (∑ j, weight j * patternValue (Sum.elim x y) (patterns j)) =
      accept x y) :
    2 ^ Fintype.card A ≤ Fintype.card J := by
  classical
  let right : J → NormalForm A := fun j => expand (side Sum.inr (patterns j))
  let W : Submodule F₂ (NormalForm A) := Submodule.span F₂ (Set.range right)
  have each (s : Finset A) : Finsupp.single s (1 : F₂) ∈ W := by
    let x := zeroAt s
    let expression := ∑ j, (weight j * patternValue x (side Sum.inl (patterns j))) • right j
    have same : expression = Finsupp.single s 1 := by
      apply ext_of_values
      intro y
      have original := represents x y
      rw [accept_restriction s y] at original
      simp_rw [split_pattern, ← mul_assoc] at original
      simpa only [expression, map_sum, scaled_value, right, value_expand, value_single, one_mul]
        using original
    rw [← same]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ <| Submodule.subset_span ⟨j, rfl⟩)
  have full : W = ⊤ := by
    apply eq_top_iff.mpr
    intro p _
    have eq : (∑ s ∈ p.support, p s • Finsupp.single s (1 : F₂)) = p := by
      simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using Finsupp.sum_single p
    rw [← eq]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (each s)
  calc
    _ = finrank F₂ (NormalForm A) := by
      change 2 ^ Fintype.card A = finrank F₂ (Finset A →₀ F₂)
      rw [Module.finrank_finsupp_self, Fintype.card_finset]
    _ = finrank F₂ W := by rw [full, finrank_top]
    _ ≤ _ := finrank_range_le_card right

private def pairedNegative (s : Finset A) : Pattern (A ⊕ A) :=
  ⟨∅, s.image Sum.inl ∪ s.image Sum.inr⟩

theorem matching_expansion (x y : A → F₂) :
    accept x y = ∑ s ∈ (Finset.univ : Finset A).powerset,
      patternValue (Sum.elim x y) (pairedNegative s) := by
  have localValue (a b : F₂) : (if a = 1 then 1 else b) = (1 - a) * (1 - b) + 1 := by
    rcases AffinePivotDefect.bit_cases a with ha | ha <;>
      rcases AffinePivotDefect.bit_cases b with hb | hb <;> rw [ha, hb] <;> decide
  simp_rw [accept, localValue]
  rw [Finset.prod_add_one]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib]
  symm
  have left : side Sum.inl (pairedNegative s) = ⟨∅, s⟩ := by
    unfold side
    apply congrArg₂ Pattern.mk
    · simp [pairedNegative]
    · ext i
      simp [pairedNegative]
  have right : side Sum.inr (pairedNegative s) = ⟨∅, s⟩ := by
    unfold side
    apply congrArg₂ Pattern.mk
    · simp [pairedNegative]
    · ext i
      simp [pairedNegative]
  rw [split_pattern, left, right]
  simp [patternValue, term]

end
end SignedPatternCNFLower

#print axioms SignedPatternCNFLower.group_lower_bound
#print axioms SignedPatternCNFLower.matching_expansion
