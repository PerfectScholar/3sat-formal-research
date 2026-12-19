import ResidualMonotoneGuardRectangles

namespace CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable

variable {aux : Finset Nat} {blocks : Bool → Finset Nat} {C : Choices Bool aux}

theorem productive_double_of_five (valid : Valid aux blocks C) (sizes : ∀ i, 6 ≤ (blocks i).card)
    (few : aux.card ≤ 5) : ∃ i q, 2 ≤ (C i q).card ∧ (C (!i) q).Nonempty := by
  classical
  by_contra missing
  push Not at missing
  let phases : Finset (Phase aux) := Finset.univ
  have count : phases.card ≤ 32 := by
    have h := phase_bound_of_fixed phases ∅ (by simp)
    simp only [Finset.card_empty, Nat.sub_zero] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) few)
  have coverage : ∀ v ∈ blocks false, ∀ w ∈ blocks true,
      ∃ q ∈ phases, v ∈ C false q ∧ w ∈ C true q := by
    intro v hv w hw
    obtain ⟨q, yesL, yesR⟩ := pair_covered valid hv hw
    exact ⟨q, Finset.mem_univ _, yesL, yesR⟩
  have lower := (Nat.mul_le_mul (sizes false) (sizes true)).trans (covered_rectangle_bound C phases coverage)
  have upper := sum_rectangle_cap C (blocks false) (blocks true) phases 1 (by
    intro q _
    by_cases liveL : (C false q).Nonempty
    · by_cases liveR : (C true q).Nonempty
      · have smallL : (C false q).card ≤ 1 := by
          by_contra h
          exact liveR.ne_empty (missing false q (by omega))
        have smallR : (C true q).card ≤ 1 := by
          by_contra h
          exact liveL.ne_empty (missing true q (by omega))
        exact rectangle_cap C _ _ q smallL smallR
      · have zero : (C true q).card ≤ 0 := by simpa [Finset.card_pos] using liveR
        exact (rectangle_cap C _ _ q (Nat.le_refl _) zero).trans (by simp)
    · have zero : (C false q).card ≤ 0 := by simpa [Finset.card_pos] using liveL
      exact (rectangle_cap C _ _ q zero (Nat.le_refl _)).trans (by simp))
  omega

theorem productive_pair_forces_half_of_five (valid : Valid aux blocks C)
    (sizes : ∀ i, 6 ≤ (blocks i).card) (few : aux.card ≤ 5) :
    ∃ i q x, 2 ≤ (C i q).card ∧ (C (!i) q).Nonempty ∧ BoundedHalf C i x (q x) (C i q) := by
  obtain ⟨i, q, two, other⟩ := productive_double_of_five valid sizes few
  obtain ⟨x, s, half⟩ := two_choices_force_half valid i q two
  have incl := half.2 q rfl
  have eq : C i q = s := Finset.eq_of_subset_of_card_le incl (half.1.trans two)
  exact ⟨i, q, x, two, other, eq.symm ▸ half⟩

end CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable.productive_pair_forces_half_of_five
