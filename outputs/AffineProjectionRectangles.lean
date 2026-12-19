import AffineMixedProjection

/-! Exact lower bounds for representing a mixed projection by independently
    testing the two child relations and then taking a disjunction. -/

namespace AffineProjectionRectangles

open AffineScopeJoin AffinePivotDefect AffineRelationContraction AffineMixedProjection Module

def Meets {S : Type} (a b : S → Prop) : Prop := ∃ x, a x ∧ b x

structure Rectangle (S : Type) where
  left : (S → Prop) → Prop
  right : (S → Prop) → Prop

def InRectangle {S : Type} (r : Rectangle S) (a b : S → Prop) : Prop :=
  r.left a ∧ r.right b

theorem witness_rectangles {S : Type} (a b : S → Prop) :
    Meets a b ↔ ∃ s : S, InRectangle ⟨fun x => x s, fun x => x s⟩ a b :=
  Iff.rfl

/-- A cover of all positive instances with independently testable cases needs
    one case for each possible common witness. -/
theorem positive_rectangles_minimum {S K : Type} [Finite K] (rect : K → Rectangle S)
    (correct : ∀ a b, Meets a b ↔ ∃ r, InRectangle (rect r) a b) :
    Nat.card S ≤ Nat.card K := by
  classical
  let singleton (s : S) : S → Prop := fun x => x = s
  have each (s : S) : ∃ r, InRectangle (rect r) (singleton s) (singleton s) :=
    (correct (singleton s) (singleton s)).mp ⟨s, rfl, rfl⟩
  choose index fits using each
  apply Nat.card_le_card_of_injective index
  intro x y equal
  have cross : InRectangle (rect (index x)) (singleton x) (singleton y) :=
    ⟨(fits x).1, equal.symm ▸ (fits y).2⟩
  obtain ⟨z, zx, zy⟩ := (correct _ _).mpr ⟨index x, cross⟩
  exact zx.symm.trans zy

/-- A cover of all negative instances needs distinct cases for every subset
    paired with its complement. -/
theorem negative_rectangles_minimum {S K : Type} [Finite S] [Finite K]
    (rect : K → Rectangle S)
    (correct : ∀ a b, (¬ Meets a b) ↔ ∃ r, InRectangle (rect r) a b) :
    2 ^ Nat.card S ≤ Nat.card K := by
  classical
  let present (mask : S → Bool) : S → Prop := fun s => mask s = true
  let absent (mask : S → Bool) : S → Prop := fun s => mask s = false
  have each (mask : S → Bool) : ∃ r, InRectangle (rect r) (present mask) (absent mask) := by
    apply (correct _ _).mp
    rintro ⟨s, yes, no⟩
    exact (by decide : true ≠ false) (yes.symm.trans no)
  choose index fits using each
  have injective : Function.Injective index := by
    intro x y equal
    have xy : ¬ Meets (present x) (absent y) :=
      (correct _ _).mpr ⟨index x, (fits x).1, equal.symm ▸ (fits y).2⟩
    have yx : ¬ Meets (present y) (absent x) :=
      (correct _ _).mpr ⟨index y, (fits y).1, equal ▸ (fits x).2⟩
    funext s
    cases hx : x s <;> cases hy : y s
    · rfl
    · exact False.elim (yx ⟨s, hy, hx⟩)
    · exact False.elim (xy ⟨s, hx, hy⟩)
    · rfl
  let _ := Fintype.ofFinite S
  have size := Nat.card_le_card_of_injective index injective
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    ← Nat.card_eq_fintype_card] at size
  exact size

theorem complement_rectangles {S : Type} (a b : S → Prop) :
    (¬ Meets a b) ↔ ∃ split : S → Prop,
      InRectangle ⟨fun x => ∀ s, x s → split s, fun y => ∀ s, y s → ¬ split s⟩ a b := by
  constructor
  · intro disjoint
    exact ⟨a, fun _ inside => inside, fun s inB inA => disjoint ⟨s, inA, inB⟩⟩
  · rintro ⟨split, allA, noB⟩ ⟨s, inA, inB⟩
    exact noB s inB (allA s inA)

section Diagonal

variable (U : Type) [AddCommGroup U] [Module F₂ U]

def duplicate : U →ₗ[F₂] U × U :=
  (LinearMap.id (R := F₂) (M := U)).prod LinearMap.id

def diagonal : Submodule F₂ (U × U) := LinearMap.range (duplicate U)

theorem diagonal_combines_zero (f g : Witness U) :
    combine (diagonal U) f g = 0 ↔ f = g := by
  constructor
  · intro zero
    apply LinearMap.ext
    intro x
    have sums := LinearMap.congr_fun zero ⟨(x, x), ⟨x, rfl⟩⟩
    change f x + g x = 0 at sums
    exact add_right_cancel (sums.trans (AffineBatchProjection.add_self_zero (g x)).symm)
  · rintro rfl
    apply LinearMap.ext
    intro x
    obtain ⟨u, same⟩ := x.property
    change (u, u) = x.val at same
    change f x.val.1 + f x.val.2 = 0
    rw [← same, AffineBatchProjection.add_self_zero]

theorem diagonal_exact (left right : Witness U → Prop) :
    (∃ f g, left f ∧ right g ∧ combine (diagonal U) f g = 0) ↔ Meets left right := by
  constructor
  · rintro ⟨f, g, goodL, goodR, same⟩
    have eq := (diagonal_combines_zero U f g).mp same
    exact ⟨f, goodL, eq.symm ▸ goodR⟩
  · rintro ⟨f, goodL, goodR⟩
    exact ⟨f, f, goodL, goodR, (diagonal_combines_zero U f f).mpr rfl⟩

theorem diagonal_pure_bottom : pure (diagonal U) = ⊥ := by
  apply sup_eq_bot_iff.mpr
  constructor
  · apply le_antisymm _ bot_le
    intro x hx
    have zr : x.val.2 = 0 := LinearMap.mem_ker.mp hx
    obtain ⟨u, eq⟩ := x.property
    change (u, u) = x.val at eq
    rw [← eq] at zr
    change u = 0 at zr
    exact (Submodule.mem_bot (R := F₂)).mpr (Subtype.ext (by rw [← eq, zr]; rfl))
  · apply le_antisymm _ bot_le
    intro x hx
    have zl : x.val.1 = 0 := LinearMap.mem_ker.mp hx
    obtain ⟨u, eq⟩ := x.property
    change (u, u) = x.val at eq
    rw [← eq] at zl
    change u = 0 at zl
    exact (Submodule.mem_bot (R := F₂)).mpr (Subtype.ext (by rw [← eq, zl]; rfl))

theorem diagonal_rank : finrank F₂ (diagonal U) = finrank F₂ U := by
  have injective : Function.Injective (duplicate U) := by
    intro x y equal
    exact congrArg Prod.fst equal
  exact (LinearEquiv.ofInjective (duplicate U) injective).finrank_eq.symm

theorem witness_count [FiniteDimensional F₂ U] :
    Nat.card (Witness U) = 2 ^ finrank F₂ U := by
  classical
  let basis := Module.finBasis F₂ U
  rw [Nat.card_congr (basis.constr F₂).toEquiv.symm, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem diagonal_positive_minimum [FiniteDimensional F₂ U] {K : Type} [Finite K]
    (rect : K → Rectangle (Witness U))
    (correct : ∀ left right,
      (∃ f g, left f ∧ right g ∧ combine (diagonal U) f g = 0) ↔
        ∃ r, InRectangle (rect r) left right) :
    2 ^ finrank F₂ U ≤ Nat.card K := by
  rw [← witness_count U]
  apply positive_rectangles_minimum rect
  exact fun left right => (diagonal_exact U left right).symm.trans (correct left right)

theorem diagonal_negative_minimum [FiniteDimensional F₂ U] {K : Type} [Finite K]
    (rect : K → Rectangle (Witness U))
    (correct : ∀ left right,
      (¬ ∃ f g, left f ∧ right g ∧ combine (diagonal U) f g = 0) ↔
        ∃ r, InRectangle (rect r) left right) :
    2 ^ (2 ^ finrank F₂ U) ≤ Nat.card K := by
  have : Finite (Witness U) := Nat.finite_of_card_ne_zero (by rw [witness_count]; positivity)
  rw [← witness_count U]
  apply negative_rectangles_minimum rect
  intro left right
  rw [← diagonal_exact U left right]
  exact correct left right

end Diagonal

end AffineProjectionRectangles

#print axioms AffineProjectionRectangles.positive_rectangles_minimum
#print axioms AffineProjectionRectangles.negative_rectangles_minimum
#print axioms AffineProjectionRectangles.complement_rectangles
#print axioms AffineProjectionRectangles.diagonal_exact
#print axioms AffineProjectionRectangles.diagonal_pure_bottom
#print axioms AffineProjectionRectangles.diagonal_rank
#print axioms AffineProjectionRectangles.diagonal_positive_minimum
#print axioms AffineProjectionRectangles.diagonal_negative_minimum
