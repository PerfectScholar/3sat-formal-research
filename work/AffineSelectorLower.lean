import AffinePairedCover
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A lower bound for exact affine-clause descriptions of a union with a
conflicting shared selector. On the coordinate slice with selector zero, the
left syndrome has to vanish. With selector one, the right syndrome has to
vanish. A basis of the right tests can be defeated simultaneously. -/

namespace AffineSelectorLower

open AffinePivotDefect AffinePairedCover AffineUnionProjection Module

variable {A C Y : Type}
  [AddCommGroup A] [Module F₂ A] [FiniteDimensional F₂ A]
  [AddCommGroup C] [Module F₂ C]
  [AddCommGroup Y] [Module F₂ Y] [FiniteDimensional F₂ Y]

private theorem vanishing_witness {V I : Type} [AddCommGroup V] [Module F₂ V]
    [FiniteDimensional F₂ V] [Fintype I] (tests : I → Dual F₂ V)
    (small : Fintype.card I < finrank F₂ V) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, tests i x = 0 := by
  let map := LinearMap.pi tests
  by_contra absent
  have inj : Function.Injective map := by
    intro a b same
    apply sub_eq_zero.mp
    by_contra distinct
    apply absent
    refine ⟨a - b, distinct, fun i => ?_⟩
    have here := congrFun same i
    change tests i a = tests i b at here
    rw [map_sub, here, sub_self]
  have rangeBound := Submodule.finrank_le (LinearMap.range map)
  rw [LinearMap.finrank_range_of_inj inj, Module.finrank_pi] at rangeBound
  omega

private theorem span_of_separating {m : Nat} (tests : Fin m → Dual F₂ Y)
    (separates : ∀ y, y ≠ 0 → ∃ i, tests i y = 1) :
    Submodule.span F₂ (Set.range tests) = ⊤ := by
  by_contra proper
  obtain ⟨functional, nonzero, vanishes⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr proper) inferInstance
  let y := (Module.evalEquiv F₂ Y).symm functional
  have result : Module.evalEquiv F₂ Y y = functional :=
    (Module.evalEquiv F₂ Y).apply_symm_apply functional
  have nonzeroY : y ≠ 0 := by
    intro falseZero
    apply nonzero
    rw [falseZero, map_zero] at result
    exact result.symm
  obtain ⟨i, one⟩ := separates y nonzeroY
  have image : functional (tests i) ∈ (Submodule.span F₂ (Set.range tests)).map functional :=
    ⟨tests i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
  rw [vanishes, Submodule.mem_bot, ← result] at image
  change tests i y = 0 at image
  exact one_ne_zero (one.symm.trans image)

/-- Independent right tests can all be made to take prescribed values.
    The other tests must then be numerous enough to separate the left space. -/
theorem selector_tests_lower {m : Nat} (left : Fin m → Dual F₂ A) (right : Fin m → Dual F₂ Y)
    (offset : Fin m → A → F₂)
    (rightSeparates : ∀ y, y ≠ 0 → ∃ i, right i y = 1)
    (leftCovers : ∀ a, a ≠ 0 → ∀ y, ∃ i, left i a = 1 ∧ right i y ≠ offset i a) :
    finrank F₂ A + finrank F₂ Y ≤ m := by
  classical
  obtain ⟨I, selected, injective, span, independent⟩ :=
    exists_linearIndependent' F₂ right
  let _ : Fintype I := Fintype.ofInjective selected injective
  let basis : Basis I F₂ (Dual F₂ Y) :=
    Basis.mk independent (by rw [span, span_of_separating right rightSeparates])
  have countBasis : Fintype.card I = finrank F₂ Y := by
    rw [← Module.finrank_eq_card_basis basis, Subspace.dual_finrank_eq]
  let outside : Type := ↥(Set.range selected)ᶜ
  let _ : Fintype outside := Fintype.ofFinite _
  have countOutside : Fintype.card outside + finrank F₂ Y = m := by
    let _ : Fintype (Set.range selected) := Fintype.ofFinite _
    have sizeRange : Fintype.card (Set.range selected) = finrank F₂ Y :=
      (Fintype.card_congr (Equiv.ofInjective selected injective)).symm.trans countBasis
    have partition : Fintype.card outside = m - Fintype.card (Set.range selected) := by
      simpa only [outside, Fintype.card_fin] using Fintype.card_compl_set (Set.range selected)
    have enough := Fintype.card_le_of_injective selected injective
    rw [countBasis, Fintype.card_fin] at enough
    rw [partition, sizeRange]
    omega
  by_contra few
  obtain ⟨a, nonzero, notHit⟩ := vanishing_witness
    (fun i : outside => left i.val) (by omega)
  let prescribed : Dual F₂ (Dual F₂ Y) := basis.constr F₂ (fun i => offset (selected i) a)
  let y := (Module.evalEquiv F₂ Y).symm prescribed
  have exactRight (i : I) : right (selected i) y = offset (selected i) a := by
    change right (selected i) ((Module.evalEquiv F₂ Y).symm prescribed) = offset (selected i) a
    rw [Module.apply_evalEquiv_symm_apply]
    have atBasis := basis.constr_basis F₂ (fun i => offset (selected i) a) i
    simpa only [basis, Basis.mk_apply, Function.comp_apply] using atBasis
  obtain ⟨i, hitsLeft, hitsRight⟩ := leftCovers a nonzero y
  by_cases used : i ∈ Set.range selected
  · obtain ⟨j, rfl⟩ := used
    exact hitsRight (exactRight j)
  · exact one_ne_zero (hitsLeft.symm.trans (notHit ⟨i, used⟩))

section Selector

abbrev Domain (A Y : Type) := (F₂ × A) × Y

def leftObservation : Domain A Y →ₗ[F₂] (F₂ × A) := LinearMap.fst F₂ (F₂ × A) Y

def rightObservation (common : A →ₗ[F₂] C) : Domain A Y →ₗ[F₂] (F₂ × (C × Y)) where
  toFun x := (x.1.1, (common x.1.2, x.2))
  map_add' x y := by simp
  map_smul' a x := by simp

def rightOrigin : F₂ × (C × Y) := (1, 0)

def Rejected (common : A →ₗ[F₂] C) (x : Domain A Y) : Prop :=
  leftObservation x ≠ 0 ∧ rightObservation common x ≠ rightOrigin

private def shifted {W : Type} [AddCommGroup W] [Module F₂ W] (p : Flat W) (offset : W) :
    Flat W := ⟨p.center - offset, p.direction⟩

private theorem shifted_has {W : Type} [AddCommGroup W] [Module F₂ W] (p : Flat W)
    (offset x : W) : (shifted p offset).Has (x - offset) ↔ p.Has x := by
  change (x - offset) - (p.center - offset) ∈ p.direction ↔ x - p.center ∈ p.direction
  rw [show (x - offset) - (p.center - offset) = x - p.center by abel]

/-- Exact minimum for independent coordinates with a selector and two affine
    branches. Clause rejection sets may be arbitrary affine flats. -/
theorem affine_selector_cover_lower {m : Nat} (common : A →ₗ[F₂] C)
    (parts : Fin m → Flat (Domain A Y))
    (exactCover : ∀ x, (∃ i, (parts i).Has x) ↔ Rejected common x) :
    finrank F₂ A + finrank F₂ Y ≤ m := by
  let aMap : Domain A Y →ₗ[F₂] (F₂ × A) := leftObservation
  let bMap := rightObservation (Y := Y) common
  let offset : F₂ × (C × Y) := rightOrigin
  have tests (i : Fin m) : ∃ a : Dual F₂ (F₂ × A), ∃ b : Dual F₂ (F₂ × (C × Y)),
      ∀ x, (parts i).Has x → a (aMap x) = 1 ∧ b (bMap x - offset) = 1 := by
    obtain ⟨a, left⟩ := flat_separated_by_one ((parts i).map aMap) (by
      rintro hit
      obtain ⟨x, h, zero⟩ := (Flat.has_map aMap _ 0).mp hit
      exact ((exactCover x).mp ⟨i, h⟩).1 zero)
    obtain ⟨b, right⟩ := flat_separated_by_one (shifted ((parts i).map bMap) offset) (by
      intro zero
      have included : ((parts i).map bMap).Has offset := (shifted_has _ _ _).mp (by
        rw [sub_self]
        exact zero)
      obtain ⟨x, h, atOrigin⟩ := (Flat.has_map bMap _ offset).mp included
      exact ((exactCover x).mp ⟨i, h⟩).2 atOrigin)
    refine ⟨a, b, fun x member => ⟨left _ ((Flat.has_map aMap _ _).mpr ⟨x, member, rfl⟩), ?_⟩⟩
    exact right _ ((shifted_has _ _ _).mpr ((Flat.has_map bMap _ _).mpr ⟨x, member, rfl⟩))
  choose first second certified using tests
  let testLeft (i : Fin m) : Dual F₂ A := (first i).comp (LinearMap.inr F₂ F₂ A)
  let testRight (i : Fin m) : Dual F₂ Y := (second i).comp
    ((LinearMap.inr F₂ F₂ (C × Y)).comp (LinearMap.inr F₂ C Y))
  let target (i : Fin m) (a : A) : F₂ := - second i ((0 : F₂), (common a, (0 : Y))) +
    second i offset
  apply selector_tests_lower testLeft testRight target
  · intro y nonzero
    let x : Domain A Y := ((1, 0), y)
    have leftNonzero : aMap x ≠ 0 := by
      intro zero
      have firstZero := congrArg Prod.fst zero
      exact (one_ne_zero : (1 : F₂) ≠ 0) firstZero
    have rightNonzero : bMap x ≠ offset := fun equal => nonzero (congrArg (Prod.snd ∘ Prod.snd) equal)
    obtain ⟨i, rejected⟩ := (exactCover x).mpr ⟨leftNonzero, rightNonzero⟩
    have one := (certified i x rejected).2
    change second i ((1, (common 0, y)) - (1, 0)) = 1 at one
    refine ⟨i, ?_⟩
    change second i (0, (0, y)) = 1
    simpa using one
  · intro a nonzero y
    let x : Domain A Y := ((0, a), y)
    have leftNonzero : aMap x ≠ 0 := fun equal => nonzero (congrArg Prod.snd equal)
    have rightNonzero : bMap x ≠ offset := by
      intro equal
      have firstZero := congrArg Prod.fst equal
      exact (zero_ne_one : (0 : F₂) ≠ 1) firstZero
    obtain ⟨i, rejected⟩ := (exactCover x).mpr ⟨leftNonzero, rightNonzero⟩
    obtain ⟨oneLeft, oneRight⟩ := certified i x rejected
    refine ⟨i, oneLeft, fun equal => ?_⟩
    change second i ((0 : F₂), ((0 : C), y)) =
      -second i ((0 : F₂), (common a, (0 : Y))) + second i offset at equal
    have sum : bMap x = ((0 : F₂), (common a, (0 : Y))) + ((0 : F₂), ((0 : C), y)) := by
      change ((0 : F₂), (common a, y)) =
        ((0 : F₂), (common a, (0 : Y))) + ((0 : F₂), ((0 : C), y))
      simp
    rw [map_sub, sum, map_add, equal] at oneRight
    have zero : second i ((0 : F₂), (common a, (0 : Y))) +
        (-second i ((0 : F₂), (common a, (0 : Y))) + second i offset) -
        second i offset = 0 := by abel
    rw [zero] at oneRight
    exact zero_ne_one oneRight

/-- The same lower bound holds on any affine section that realizes the normalized
    selector coordinates. A clause restricts to one affine flat or disappears. -/
theorem affine_selector_section_lower {W : Type} [AddCommGroup W] [Module F₂ W]
    (common : A →ₗ[F₂] C) (sectionMap : Domain A Y →ₗ[F₂] W) (base : W)
    (parts : List (Flat W))
    (realizes : ∀ x, Covers parts (sectionMap x + base) ↔ Rejected common x) :
    finrank F₂ A + finrank F₂ Y ≤ parts.length := by
  let restricted := parts.filterMap fun part => (shifted part base).pull sectionMap
  have same (x : Domain A Y) : Covers restricted x ↔ Covers parts (sectionMap x + base) := by
    constructor
    · rintro ⟨part, member, fits⟩
      obtain ⟨original, inList, pulled⟩ := List.mem_filterMap.mp member
      have hits := (Flat.pull_exact sectionMap (shifted original base) x).mp ⟨part, pulled, fits⟩
      have moved : (shifted original base).Has ((sectionMap x + base) - base) := by
        rw [add_sub_cancel_right]
        exact hits
      exact ⟨original, inList, (shifted_has _ _ _).mp moved⟩
    · rintro ⟨original, inList, fits⟩
      have hits := (shifted_has original base (sectionMap x + base)).mpr fits
      rw [add_sub_cancel_right] at hits
      obtain ⟨part, pulled, fits'⟩ := (Flat.pull_exact sectionMap (shifted original base) x).mpr hits
      exact ⟨part, List.mem_filterMap.mpr ⟨original, inList, pulled⟩, fits'⟩
  have exactCover (x : Domain A Y) :
      (∃ i, (restricted.get i).Has x) ↔ Rejected common x := by
    rw [← realizes, ← same]
    constructor
    · rintro ⟨i, fits⟩
      exact ⟨_, List.get_mem _ _, fits⟩
    · rintro ⟨part, member, fits⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
      exact ⟨i, fits⟩
  exact (affine_selector_cover_lower common restricted.get exactCover).trans
    (List.length_filterMap_le _ _)

end Selector

section Periods

variable {X : Type} [AddCommGroup X] [Module F₂ X]

def SelectorAccepts (point : Domain (C × X) Y) : Prop :=
  point.1.2.1 = 0 ∧
    ((point.1.1 = 0 ∧ point.1.2.2 = 0) ∨ (point.1.1 = 1 ∧ point.2 = 0))

omit [FiniteDimensional F₂ Y] in
theorem selectorAccepts_iff_not_rejected (point : Domain (C × X) Y) :
    SelectorAccepts point ↔ ¬ Rejected (LinearMap.fst F₂ C X) point := by
  rcases point with ⟨⟨bit, common, left⟩, right⟩
  rcases bit_cases bit with zero | one
  · subst bit
    simp [SelectorAccepts, Rejected, leftObservation, rightObservation, rightOrigin,
      Prod.mk.injEq]
  · subst bit
    simp [SelectorAccepts, Rejected, leftObservation, rightObservation, rightOrigin,
      Prod.mk.injEq]

omit [Module F₂ C] [Module F₂ Y] [FiniteDimensional F₂ Y] [Module F₂ X] in
/-- A selector remains essential whenever at least one branch has a private
    direction. If both private spaces vanish, only the shared equations remain. -/
theorem selector_period_exact (delta : Domain (C × X) Y) :
    (∀ point, SelectorAccepts (point + delta) ↔ SelectorAccepts point) ↔
      delta.1.2.1 = 0 ∧ delta.1.2.2 = 0 ∧ delta.2 = 0 ∧
        (delta.1.1 = 0 ∨ ((∀ x : X, x = 0) ∧ (∀ y : Y, y = 0))) := by
  have two : (1 : F₂) + 1 = 0 := by decide
  rcases delta with ⟨⟨bit, common, left⟩, right⟩
  constructor
  · intro invariant
    have zero := (invariant (((0, (0, 0)), 0) : Domain (C × X) Y)).mpr
      (by simp [SelectorAccepts])
    have one := (invariant (((1, (0, 0)), 0) : Domain (C × X) Y)).mpr
      (by simp [SelectorAccepts])
    rcases bit_cases bit with selectorZero | selectorOne
    · subst bit
      have leftZero : common = 0 ∧ left = 0 := by simpa [SelectorAccepts] using zero
      have rightZero : common = 0 ∧ right = 0 := by simpa [SelectorAccepts] using one
      exact ⟨leftZero.1, leftZero.2, rightZero.2, Or.inl rfl⟩
    · subst bit
      have rightZero : common = 0 ∧ right = 0 := by simpa [SelectorAccepts] using zero
      have leftZero : common = 0 ∧ left = 0 := by simpa [SelectorAccepts, two] using one
      obtain ⟨rfl, rfl⟩ := rightZero
      obtain rfl := leftZero.2
      refine ⟨rfl, rfl, rfl, Or.inr ⟨?_, ?_⟩⟩
      · intro x
        have good := (invariant (((1, (0, x)), 0) : Domain (C × X) Y)).mpr
          (by simp [SelectorAccepts])
        simpa [SelectorAccepts, two] using good
      · intro y
        have good := (invariant (((0, (0, 0)), y) : Domain (C × X) Y)).mpr
          (by simp [SelectorAccepts])
        simpa [SelectorAccepts] using good
  · rintro ⟨rfl, rfl, rfl, rfl | ⟨allX, allY⟩⟩ point
    · change SelectorAccepts (point + 0) ↔ SelectorAccepts point
      rw [add_zero]
    · have accepted (x : Domain (C × X) Y) :
          SelectorAccepts x ↔ x.1.2.1 = 0 := by
        rcases bit_cases x.1.1 with x0 | x1 <;> simp [SelectorAccepts, *]
      rw [accepted, accepted]
      simp

end Periods

end AffineSelectorLower

#print axioms AffineSelectorLower.selector_tests_lower
#print axioms AffineSelectorLower.affine_selector_cover_lower
#print axioms AffineSelectorLower.affine_selector_section_lower
#print axioms AffineSelectorLower.selector_period_exact
