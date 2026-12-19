import AffineBoundaryTree
import Mathlib.Data.Fintype.EquivFin

/-! A sharp polarity-independent elimination threshold for clauses with a
    common row span. The same theorem applies in a quotient by retained rows. -/

namespace AffineRepeatedScope

open AffineScopeJoin AffinePivotDefect AffineBoundaryTree Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

private theorem bit_eq_of_ne_same {a b c : F₂} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;> simp_all

private theorem opposite_ne (a : F₂) : a ≠ a + 1 := by
  intro equal
  have h : a + 0 = a + 1 := (add_zero a).trans equal
  exact zero_ne_one (add_left_cancel h)

theorem universal_signing_iff [FiniteDimensional F₂ V] (S : Submodule F₂ V)
    {I : Type} [Finite I] {J : I → Type} (row : (i : I) → J i → S)
    (spans : ∀ i, Submodule.span F₂ (Set.range (row i)) = ⊤) :
    (∀ target : (i : I) → J i → F₂,
      ∃ f : Section S, ∀ i, ∃ j, f (row i j) = target i j) ↔
      Nat.card I < 2 ^ finrank F₂ S := by
  classical
  constructor
  · intro every
    by_contra! enough
    have count := signature_count S
    have : Finite (Section S) := Nat.finite_of_card_ne_zero (by rw [count]; positivity)
    let _ := Fintype.ofFinite (Section S)
    let _ := Fintype.ofFinite I
    obtain ⟨label⟩ := Function.Embedding.nonempty_of_card_le
      (α := Section S) (β := I) (by simpa only [← Nat.card_eq_fintype_card, count] using enough)
    let target : (i : I) → J i → F₂ := fun i j =>
      if covered : i ∈ Set.range label then (Classical.choose covered) (row i j) + 1 else 0
    obtain ⟨f, satisfies⟩ := every target
    obtain ⟨j, good⟩ := satisfies (label f)
    have covered : label f ∈ Set.range label := ⟨f, rfl⟩
    have chosen : Classical.choose covered = f := label.injective (Classical.choose_spec covered)
    change f (row (label f) j) =
      (if has : label f ∈ Set.range label then (Classical.choose has) (row (label f) j) + 1 else 0)
      at good
    rw [dite_eq_left covered, chosen] at good
    exact opposite_ne _ good
  · intro fewer target
    by_contra! failure
    choose rejected rejectedBy using failure
    have injective : Function.Injective rejected := by
      intro f g same
      apply LinearMap.ext_on_range (spans (rejected f))
      intro j
      have badG := rejectedBy g
      rw [← same] at badG
      exact bit_eq_of_ne_same (rejectedBy f j) (badG j)
    have cardBound := Nat.card_le_card_of_injective rejected injective
    rw [signature_count] at cardBound
    omega

/-- Adding offsets fixed by the retained witness does not change the exact
    threshold for arbitrary right-hand bits. -/
theorem offset_threshold [FiniteDimensional F₂ V] (S : Submodule F₂ V)
    {I : Type} [Finite I] {J : I → Type} (row : (i : I) → J i → S)
    (spans : ∀ i, Submodule.span F₂ (Set.range (row i)) = ⊤)
    (offset : (i : I) → J i → F₂) :
    (∀ target : (i : I) → J i → F₂,
      ∃ f : Section S, ∀ i, ∃ j, offset i j + f (row i j) = target i j) ↔
      Nat.card I < 2 ^ finrank F₂ S := by
  rw [← universal_signing_iff S row spans]
  constructor
  · intro holds target
    obtain ⟨f, good⟩ := holds (fun i j => offset i j + target i j)
    refine ⟨f, fun i => ?_⟩
    obtain ⟨j, eq⟩ := good i
    exact ⟨j, add_left_cancel eq⟩
  · intro holds target
    obtain ⟨f, good⟩ := holds (fun i j => target i j - offset i j)
    refine ⟨f, fun i => ?_⟩
    obtain ⟨j, eq⟩ := good i
    exact ⟨j, eq ▸ add_sub_cancel (offset i j) (target i j)⟩

end AffineRepeatedScope

#print axioms AffineRepeatedScope.universal_signing_iff
#print axioms AffineRepeatedScope.offset_threshold
