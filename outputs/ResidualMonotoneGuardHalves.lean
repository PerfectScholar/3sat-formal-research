import ResidualMonotoneGuardExact

/-! A two-element offer forces a halfcube with at most two distinct choices. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable

variable {I : Type} {aux : Finset Nat} {blocks : I → Finset Nat} {C : Choices I aux}

def BoundedHalf (C : Choices I aux) (i : I) (x : ↥aux) (b : Bool) (s : Finset Nat) : Prop :=
  s.card ≤ 2 ∧ ∀ q : Phase aux, q x = b → C i q ⊆ s

theorem choices_subset_support (C : Choices I aux) (i : I) {g : Guard aux} {q : Phase aux}
    (on : active g q) : C i q ⊆ support C i g := by
  intro v seen
  exact mem_support.mpr ⟨q, on, seen⟩

theorem choices_card_le_two (valid : Valid aux blocks C) (i : I) (q : Phase aux) :
    (C i q).card ≤ 2 := by
  obtain ⟨g, good, on, cost⟩ := valid.cuts i q
  have room := Finset.card_le_card (choices_subset_support C i on)
  have atLeastOne := Finset.card_pos.mpr good.1
  omega

theorem two_choices_force_half (valid : Valid aux blocks C) (i : I) (q : Phase aux)
    (two : 2 ≤ (C i q).card) : ∃ x s, BoundedHalf C i x (q x) s := by
  obtain ⟨g, good, on, cost⟩ := valid.cuts i q
  have room := Finset.card_le_card (choices_subset_support C i on)
  have atLeastOne := Finset.card_pos.mpr good.1
  obtain ⟨literal, single⟩ := Finset.card_eq_one.mp (by omega : g.card = 1)
  subst g
  refine ⟨literal.1, support C i {literal}, by simp at cost; omega, ?_⟩
  intro p agrees
  apply choices_subset_support C i
  intro l seen
  have same : l = literal := Finset.mem_singleton.mp seen
  subst l
  rw [agrees]
  exact on literal (Finset.mem_singleton_self literal)

theorem one_choice_covered [DecidableEq I] (valid : Valid aux blocks C)
    (live : ∀ i, (blocks i).Nonempty) {i : I} {v : Nat} (inBlock : v ∈ blocks i) :
    ∃ q : Phase aux, v ∈ C i q := by
  classical
  let p : Picks blocks := fun j => if same : j = i then ⟨v, same.symm ▸ inBlock⟩ else
    ⟨(live j).choose, (live j).choose_spec⟩
  obtain ⟨q, yes⟩ := valid.cover p
  exact ⟨q, by simpa [p] using yes i⟩

theorem halves_no_opposites [DecidableEq I] (valid : Valid aux blocks C)
    (live : ∀ i, (blocks i).Nonempty) {i : I} (large : 4 < (blocks i).card)
    {x : ↥aux} {a b : Bool} {s t : Finset Nat}
    (left : BoundedHalf C i x a s) (right : BoundedHalf C i x b t) : a = b := by
  by_contra different
  have covered : blocks i ⊆ s ∪ t := by
    intro v used
    obtain ⟨q, offered⟩ := one_choice_covered valid live used
    by_cases same : q x = a
    · exact Finset.mem_union_left _ (left.2 q same offered)
    · have other : q x = b := (by decide : ∀ p a b : Bool, a ≠ b → p ≠ a → p = b) _ _ _ different same
      exact Finset.mem_union_right _ (right.2 q other offered)
  have low := (Finset.card_le_card covered).trans (Finset.card_union_le s t)
  have first := left.1
  have second := right.1
  omega

noncomputable def avoidHalf (C : Choices I aux) (i : I) : Phase aux := by
  classical
  exact fun x => if ∃ s, BoundedHalf C i x true s then false else true

theorem avoidHalf_avoids [DecidableEq I] (valid : Valid aux blocks C)
    (live : ∀ i, (blocks i).Nonempty) {i : I} (large : 4 < (blocks i).card)
    {x : ↥aux} {b : Bool} {s : Finset Nat} (h : BoundedHalf C i x b s) : avoidHalf C i x ≠ b := by
  classical
  by_cases yes : ∃ t, BoundedHalf C i x true t
  · obtain ⟨t, other⟩ := yes
    have same := halves_no_opposites valid live large h other
    simp [avoidHalf, same, show ∃ t, BoundedHalf C i x true t from ⟨t, other⟩]
  · cases b with
    | false => simp [avoidHalf, yes]
    | true => exact (yes ⟨s, h⟩).elim

end CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable
