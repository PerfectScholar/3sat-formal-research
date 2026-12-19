import AffinePivotDefect
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! Squarefree Boolean coefficients indexed by their monomial support.
Evaluation is the subset sum and multiplication uses union of supports. -/

namespace BooleanWitnessAlgebra

open AffinePivotDefect Finset
open scoped BigOperators

variable {I : Type} [DecidableEq I]

abbrev Coefficients (I : Type) := Finset I → F₂

def evaluate (p : Coefficients I) (input : Finset I) : F₂ :=
  ∑ s ∈ input.powerset, p s

theorem evaluate_injective : Function.Injective (fun (p : Coefficients I) => evaluate p) := by
  intro p q same
  funext support
  refine support.strongInductionOn ?_
  intro support previous
  have inSum : support ∈ support.powerset := mem_powerset_self _
  have prior : (∑ s ∈ support.powerset.erase support, p s) =
      ∑ s ∈ support.powerset.erase support, q s := by
    apply sum_congr rfl
    intro s present
    obtain ⟨distinct, seen⟩ := mem_erase.mp present
    exact previous s (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp seen, distinct⟩)
  have atSupport := congrFun same support
  change (∑ s ∈ support.powerset, p s) = ∑ s ∈ support.powerset, q s at atSupport
  rw [← sum_erase_add _ p inSum, ← sum_erase_add _ q inSum, prior] at atSupport
  exact add_left_cancel atSupport

def evalLinear (input : Finset I) : Coefficients I →ₗ[F₂] F₂ where
  toFun p := evaluate p input
  map_add' p q := by simp [evaluate, sum_add_distrib]
  map_smul' a p := by
    change (∑ s ∈ input.powerset, a * p s) = a * ∑ s ∈ input.powerset, p s
    exact (Finset.mul_sum ..).symm

omit [DecidableEq I] in
@[simp] theorem evaluate_add (p q : Coefficients I) (x : Finset I) :
    evaluate (p + q) x = evaluate p x + evaluate q x := (evalLinear x).map_add p q

omit [DecidableEq I] in
@[simp] theorem evaluate_zero (x : Finset I) : evaluate (0 : Coefficients I) x = 0 :=
  (evalLinear x).map_zero

def monomial (support : Finset I) (coefficient : F₂) : Coefficients I :=
  fun written => if written = support then coefficient else 0

theorem evaluate_monomial (support input : Finset I) (coefficient : F₂) :
    evaluate (monomial support coefficient) input = if support ⊆ input then coefficient else 0 := by
  simp [evaluate, monomial, mem_powerset]

def DegreeLE (p : Coefficients I) (degree : Nat) : Prop :=
  ∀ s, degree < s.card → p s = 0

theorem monomial_degree (support : Finset I) (coefficient : F₂) :
    DegreeLE (monomial support coefficient) support.card := by
  intro other larger
  have different : other ≠ support := fun same => by rw [same] at larger; omega
  simp [monomial, different]

def bitVector (input : Finset I) : I → F₂ := fun i => if i ∈ input then 1 else 0

section Finite

variable [Fintype I]

private theorem evaluate_univ (p : Coefficients I) (input : Finset I) :
    evaluate p input = ∑ s : Finset I, if s ⊆ input then p s else 0 := by
  unfold evaluate
  rw [← sum_filter]
  congr 1
  ext s
  simp only [mem_powerset, mem_filter, mem_univ, true_and]

def multiply (a b : Coefficients I) : Coefficients I :=
  fun s => ∑ u : Finset I, ∑ v : Finset I, if u ∪ v = s then a u * b v else 0

/-- To compute one coefficient, only sub-supports of that monomial are needed. -/
theorem multiply_local (a b : Coefficients I) (s : Finset I) :
    multiply a b s =
      ∑ u ∈ s.powerset, ∑ v ∈ s.powerset, if u ∪ v = s then a u * b v else 0 := by
  unfold multiply
  have first :
      (∑ u ∈ s.powerset, ∑ v : Finset I, if u ∪ v = s then a u * b v else 0) =
        ∑ u : Finset I, ∑ v : Finset I, if u ∪ v = s then a u * b v else 0 := by
    apply sum_subset (subset_univ _)
    intro u _ outside
    apply sum_eq_zero
    intro v _
    have different : u ∪ v ≠ s :=
      fun same => outside (mem_powerset.mpr (same ▸ subset_union_left))
    simp [different]
  rw [← first]
  apply sum_congr rfl
  intro u _
  symm
  apply sum_subset (subset_univ _)
  intro v _ outside
  have different : u ∪ v ≠ s :=
    fun same => outside (mem_powerset.mpr (same ▸ subset_union_right))
  simp [different]

theorem evaluate_multiply (a b : Coefficients I) (x : Finset I) :
    evaluate (multiply a b) x = evaluate a x * evaluate b x := by
  rw [evaluate_univ, evaluate_univ a, evaluate_univ b, sum_mul]
  simp only [mul_sum]
  calc
    _ = ∑ s : Finset I, ∑ u : Finset I, ∑ v : Finset I,
        if u ∪ v = s then (if s ⊆ x then a u * b v else 0) else 0 := by
      apply sum_congr rfl
      intro s _
      by_cases allowed : s ⊆ x <;> simp [allowed, multiply]
    _ = ∑ u : Finset I, ∑ v : Finset I, ∑ s : Finset I,
        if u ∪ v = s then (if s ⊆ x then a u * b v else 0) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
    _ = ∑ u : Finset I, ∑ v : Finset I, if u ∪ v ⊆ x then a u * b v else 0 := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      classical
      rw [sum_eq_single (u ∪ v)]
      · simp
      · intro s _ different
        simp [Ne.symm different]
      · simp
    _ = _ := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      by_cases hu : u ⊆ x <;> by_cases hv : v ⊆ x <;> simp [union_subset_iff, hu, hv]

theorem multiply_degree {a b : Coefficients I} {da db : Nat}
    (ha : DegreeLE a da) (hb : DegreeLE b db) : DegreeLE (multiply a b) (da + db) := by
  intro s large
  unfold multiply
  apply sum_eq_zero
  intro u _
  apply sum_eq_zero
  intro v _
  by_cases same : u ∪ v = s
  · rw [← same] at large
    have bound := card_union_le u v
    by_cases tooLarge : da < u.card
    · simp [same, ha u tooLarge]
    · have largerRight : db < v.card := by omega
      simp [same, hb v largerRight]
  · simp [same]

def linearCoefficients (form : (I → F₂) →ₗ[F₂] F₂) : Coefficients I :=
  ∑ i : I, monomial {i} (form (Pi.single i 1))

theorem linearCoefficients_degree (form : (I → F₂) →ₗ[F₂] F₂) :
    DegreeLE (linearCoefficients form) 1 := by
  intro s large
  unfold linearCoefficients
  rw [Finset.sum_apply]
  apply sum_eq_zero
  intro i _
  exact monomial_degree {i} _ s (by simpa using large)

theorem evaluate_linearCoefficients (form : (I → F₂) →ₗ[F₂] F₂) (x : Finset I) :
    evaluate (linearCoefficients form) x = form (bitVector x) := by
  have axes : (∑ i ∈ x, (Pi.single i (1 : F₂) : I → F₂)) = bitVector x := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply, bitVector]
  unfold linearCoefficients
  change (evalLinear x) (∑ i : I, _) = _
  rw [map_sum, ← axes, map_sum]
  change (∑ i : I, evaluate (monomial {i} (form (Pi.single i 1))) x) = _
  simp_rw [evaluate_monomial, singleton_subset_iff]
  rw [← sum_filter]
  have same : (univ : Finset I).filter (fun i => i ∈ x) = x := by ext; simp
  rw [same]

end Finite
end BooleanWitnessAlgebra

#print axioms BooleanWitnessAlgebra.evaluate_injective
#print axioms BooleanWitnessAlgebra.evaluate_multiply
#print axioms BooleanWitnessAlgebra.multiply_degree
#print axioms BooleanWitnessAlgebra.evaluate_linearCoefficients
