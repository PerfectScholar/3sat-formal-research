import PolarityRejection
import Mathlib.Data.Fintype.BigOperators

/-! Exact number of full states addressed by a consistent literal certificate. -/

namespace PolarityProjection

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

private instance (c : Cube I) (x : I → Bool) : Decidable (Matches c x) := by
  unfold Matches
  infer_instance

def coveredInputs (c : Cube I) : Finset (I → Bool) := univ.filter (Matches c)

def freeCoordinates (c : Cube I) : Finset I := univ \ c.image Prod.fst

theorem mem_coveredInputs {c : Cube I} {x : I → Bool} :
    x ∈ coveredInputs c ↔ Matches c x := by
  simp [coveredInputs]

omit [Fintype I] in
private theorem agrees_on_pinned {c : Cube I} {x y : I → Bool} (a : Matches c x)
    (b : Matches c y) {i : I} (pinned : i ∈ c.image Prod.fst) : x i = y i := by
  obtain ⟨⟨v, bit⟩, used, same⟩ := mem_image.mp pinned
  change v = i at same
  subst v
  exact (a (i, bit) used).trans (b (i, bit) used).symm

def coveredEquiv (c : Cube I) (seed : I → Bool) (valid : Matches c seed) :
    ↥(coveredInputs c) ≃ (↥(freeCoordinates c) → Bool) where
  toFun x i := x.val i.val
  invFun values := ⟨fun i => if free : i ∈ freeCoordinates c then values ⟨i, free⟩ else seed i, by
    apply mem_coveredInputs.mpr
    intro p hp
    have pinned : p.1 ∈ c.image Prod.fst := mem_image.mpr ⟨p, hp, rfl⟩
    have notFree : p.1 ∉ freeCoordinates c := fun free => (mem_sdiff.mp free).2 pinned
    simpa only [dite_eq_right notFree] using valid p hp⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases free : i ∈ freeCoordinates c
    · simp [free]
    · have pinned : i ∈ c.image Prod.fst := by
        by_contra absent
        exact free (mem_sdiff.mpr ⟨mem_univ i, absent⟩)
      simpa [free] using agrees_on_pinned valid (mem_coveredInputs.mp x.property) pinned
  right_inv values := by
    funext i
    simp [i.property]

theorem covered_count (c : Cube I) (seed : I → Bool) (valid : Matches c seed) :
    (coveredInputs c).card = 2 ^ (Fintype.card I - (c.image Prod.fst).card) := by
  calc
    _ = Fintype.card ↥(coveredInputs c) := (Fintype.card_coe _).symm
    _ = Fintype.card (↥(freeCoordinates c) → Bool) :=
      Fintype.card_congr (coveredEquiv c seed valid)
    _ = _ := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, freeCoordinates,
        card_sdiff_of_subset (subset_univ _), card_univ]

omit [Fintype I] in
theorem pinned_count (c : Cube I) (seed : I → Bool) (valid : Matches c seed) :
    (c.image Prod.fst).card = c.card := by
  apply card_image_of_injOn
  rintro ⟨i, a⟩ ha ⟨j, b⟩ hb equal
  change i = j at equal
  subst j
  have bits : a = b := (valid (i, a) ha).symm.trans (valid (i, b) hb)
  simp [bits]

theorem covered_count_by_literals (c : Cube I) (seed : I → Bool) (valid : Matches c seed) :
    (coveredInputs c).card = 2 ^ (Fintype.card I - c.card) := by
  rw [covered_count c seed valid, pinned_count c seed valid]

end PolarityProjection

#print axioms PolarityProjection.covered_count
#print axioms PolarityProjection.covered_count_by_literals
