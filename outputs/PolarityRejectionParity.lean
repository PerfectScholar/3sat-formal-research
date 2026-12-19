import PolarityRejection
import BooleanWitnessCircuitCNF

/-! A single parity condition can force exponentially many literal rejection cubes. -/

namespace PolarityProjection

open AffinePivotDefect (F₂ bit_cases)
open BooleanWitnessCircuitCNF (asBit)
open Finset
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

def paritySum (x : I → Bool) : F₂ := ∑ i, asBit (x i)

def parityObservation : (I → F₂) →ₗ[F₂] F₂ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]

private theorem asBit_not (b : Bool) : asBit (!b) = asBit b + 1 := by
  cases b <;> decide

theorem parity_flip (x : I → Bool) (pivot : I) :
    paritySum (setBit x pivot (!x pivot)) = paritySum x + 1 := by
  let opposite := setBit x pivot (!x pivot)
  have same : (∑ i ∈ univ.erase pivot, asBit (opposite i)) =
      ∑ i ∈ univ.erase pivot, asBit (x i) := by
    apply sum_congr rfl
    intro j remaining
    simp [opposite, setBit, (mem_erase.mp remaining).1]
  change (∑ i, asBit (opposite i)) = (∑ i, asBit (x i)) + 1
  rw [← sum_erase_add _ (fun i => asBit (opposite i)) (mem_univ pivot),
    ← sum_erase_add _ (fun i => asBit (x i)) (mem_univ pivot), same]
  have pivotValue : opposite pivot = !x pivot := by simp [opposite, setBit]
  rw [pivotValue, asBit_not, add_assoc]

def OddCube (c : Cube I) : Prop := ∀ x, Matches c x → paritySum x = 1

theorem oddCube_pins (c : Cube I) (valid : OddCube c) (x : I → Bool)
    (fits : Matches c x) (v : I) : (v, x v) ∈ c := by
  by_contra absent
  have newFits : Matches c (setBit x v (!x v)) := by
    intro p hp
    by_cases same : p.1 = v
    · have exactly : p = (v, x v) := Prod.ext same (by simpa [same] using (fits p hp).symm)
      exact (absent (exactly ▸ hp)).elim
    · simpa [setBit, same] using fits p hp
  have impossible := valid _ newFits
  rw [parity_flip, valid x fits] at impossible
  exact (by decide : (1 : F₂) + 1 ≠ 1) impossible

theorem oddCube_unique (c : Cube I) (valid : OddCube c) {x y : I → Bool}
    (left : Matches c x) (right : Matches c y) : x = y := by
  funext v
  exact (right (v, x v) (oddCube_pins c valid x left v)).symm

theorem oddCube_size (c : Cube I) (valid : OddCube c)
    (x : I → Bool) (fits : Matches c x) : c.card = Fintype.card I := by
  classical
  have exactCube : c = context univ x := by
    ext p
    rcases p with ⟨v, bit⟩
    constructor
    · intro belongs
      exact mem_image.mpr ⟨v, mem_univ v, Prod.ext rfl (fits (v, bit) belongs)⟩
    · intro belongs
      obtain ⟨j, _, same⟩ := mem_image.mp belongs
      exact same ▸ oddCube_pins c valid x fits j
  rw [exactCube, context, card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_univ]

theorem parity_snoc {n : Nat} (x : Fin n → Bool) (b : Bool) :
    paritySum (@Fin.snoc n (fun _ => Bool) x b) = paritySum x + asBit b := by
  simp only [paritySum, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private theorem choose_last_ok (p : F₂) : p + asBit (decide (p = 0)) = 1 := by
  rcases bit_cases p with h | h <;> rw [h] <;> decide

private theorem choose_last_unique (p : F₂) (b : Bool) :
    p + asBit b = 1 → decide (p = 0) = b := by
  rcases bit_cases p with h | h <;> rw [h] <;> cases b <;> decide

def oddAssignments (n : Nat) := {x : Fin (n + 1) → Bool // paritySum x = 1}

def odd_equiv (n : Nat) : oddAssignments n ≃ (Fin n → Bool) where
  toFun x i := x.val i.castSucc
  invFun x := ⟨Fin.snoc x (decide (paritySum x = 0)), by rw [parity_snoc, choose_last_ok]⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change @Fin.snoc n (fun _ => Bool) (fun i => x.val i.castSucc)
        (decide (paritySum (fun i : Fin n => x.val i.castSucc) = 0)) (Fin.last n) = x.val (Fin.last n)
      rw [Fin.snoc_last]
      apply choose_last_unique
      have odd := x.property
      simpa only [paritySum, Fin.sum_univ_castSucc] using odd
    · simp
  right_inv x := by
    funext i
    change @Fin.snoc n (fun _ => Bool) x (decide (paritySum x = 0)) i.castSucc = x i
    rw [Fin.snoc_castSucc]

theorem odd_catalog_lower (n : Nat) {J : Type} [Fintype J]
    (catalog : J → Cube (Fin (n + 1))) (valid : ∀ j, OddCube (catalog j))
    (covers : ∀ x : Fin (n + 1) → Bool, paritySum x = 1 → ∃ j, Matches (catalog j) x) :
    2 ^ n ≤ Fintype.card J := by
  classical
  let key : (Fin n → Bool) → J := fun y =>
    Classical.choose (covers ((odd_equiv n).symm y).val ((odd_equiv n).symm y).property)
  have correct (y : Fin n → Bool) :
      Matches (catalog (key y)) ((odd_equiv n).symm y).val :=
    Classical.choose_spec (covers ((odd_equiv n).symm y).val ((odd_equiv n).symm y).property)
  have injective : Function.Injective key := by
    intro a b same
    apply (odd_equiv n).symm.injective
    apply Subtype.ext
    apply oddCube_unique (catalog (key a)) (valid (key a)) (correct a)
    rw [same]
    exact correct b
  simpa using Fintype.card_le_of_injective key injective

theorem odd_catalog_attains (n : Nat) :
    ∃ catalog : (Fin n → Bool) → Cube (Fin (n + 1)),
      (∀ j, OddCube (catalog j)) ∧
        ∀ x : Fin (n + 1) → Bool, paritySum x = 1 → ∃ j, Matches (catalog j) x := by
  let catalog : (Fin n → Bool) → Cube (Fin (n + 1)) :=
    fun j => context univ ((odd_equiv n).symm j).val
  refine ⟨catalog, ?_, ?_⟩
  · intro j x fits
    have common := (matches_context univ _ x).mp fits
    have same : x = ((odd_equiv n).symm j).val := funext fun i => common i (mem_univ i)
    rw [same]
    exact ((odd_equiv n).symm j).property
  · intro x odd
    let point : oddAssignments n := ⟨x, odd⟩
    refine ⟨odd_equiv n point, (matches_context univ _ x).mpr ?_⟩
    intro i _
    exact (congrArg (fun y : oddAssignments n => y.val i)
      ((odd_equiv n).symm_apply_apply point)).symm

theorem parity_affine_cover_exact (n : Nat) (x : Fin (n + 1) → Bool) :
    paritySum x ≠ 0 ↔ paritySum x = 1 := by
  rcases bit_cases (paritySum x) with zero | one
  · simp [zero]
  · simp [one]

end PolarityProjection

#print axioms PolarityProjection.oddCube_size
#print axioms PolarityProjection.odd_catalog_lower
#print axioms PolarityProjection.odd_catalog_attains
#print axioms PolarityProjection.parity_affine_cover_exact
