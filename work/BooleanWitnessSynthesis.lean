import BooleanWitnessAlgebra
import AffineWitnessRegion

/-! Exact coefficient compilation for witnesses of bounded squarefree degree. -/

namespace BooleanWitnessSynthesis

open AffinePivotDefect BooleanWitnessAlgebra AffineWitnessRegion Finset
open scoped BigOperators

variable {I H : Type} [DecidableEq I] [Fintype I] [AddCommGroup H] [Module F₂ H]

abbrev Parameter (I H : Type) (k : Nat) := {s : Finset I // s.card ≤ k} → H

def vectorCoefficient {k : Nat} (p : Parameter I H k) (s : Finset I) : H :=
  if h : s.card ≤ k then p ⟨s, h⟩ else 0

def witness {k : Nat} (p : Parameter I H k) (x : Finset I) : H :=
  ∑ s ∈ x.powerset, vectorCoefficient p s

def indicator (eq : Equation (I → F₂) H) : Coefficients I :=
  match eq.guard with
  | none => monomial ∅ 1
  | some (form, value) => linearCoefficients form + monomial ∅ (1 + value)

local instance (eq : Equation (I → F₂) H) (x : I → F₂) : Decidable (eq.Active x) := by
  unfold Equation.Active
  split <;> infer_instance

private theorem indicator_eval (eq : Equation (I → F₂) H) (x : Finset I) :
    evaluate (indicator eq) x = if eq.Active (bitVector x) then 1 else 0 := by
  classical
  cases hg : eq.guard with
  | none => simp [indicator, hg, Equation.Active, evaluate_monomial]
  | some guard =>
    obtain ⟨form, value⟩ := guard
    simp only [indicator, hg, Equation.Active, evaluate_add, evaluate_monomial,
      empty_subset, ite_true, evaluate_linearCoefficients]
    rcases bit_cases (form (bitVector x)) with hf | hf <;>
      rcases bit_cases value with hv | hv <;> rw [hf, hv] <;> decide

private theorem indicator_degree (eq : Equation (I → F₂) H) : DegreeLE (indicator eq) 1 := by
  intro s large
  have nonempty : (∅ : Finset I).card < s.card := by
    rw [card_empty]
    exact lt_trans Nat.zero_lt_one large
  cases hg : eq.guard with
  | none =>
    simpa only [indicator, hg] using monomial_degree ∅ 1 s nonempty
  | some guard =>
    obtain ⟨form, value⟩ := guard
    simp only [indicator, hg, Pi.add_apply]
    rw [linearCoefficients_degree form s large, monomial_degree ∅ (1 + value) s nonempty,
      add_zero]

def fixedResidual (eq : Equation (I → F₂) H) : Coefficients I :=
  linearCoefficients eq.visible + monomial ∅ (-eq.target)

def hiddenCoefficient {k : Nat} (eq : Equation (I → F₂) H) (s : Finset I) :
    Parameter I H k →ₗ[F₂] F₂ :=
  if h : s.card ≤ k then eq.hidden.comp (LinearMap.proj ⟨s, h⟩) else 0

def residual {k : Nat} (eq : Equation (I → F₂) H) (p : Parameter I H k) : Coefficients I :=
  fun s => fixedResidual eq s + hiddenCoefficient eq s p

private theorem residual_eval {k : Nat} (eq : Equation (I → F₂) H) (p : Parameter I H k)
    (x : Finset I) :
    evaluate (residual eq p) x = eq.visible (bitVector x) + eq.hidden (witness p x) - eq.target := by
  have hidden : (∑ s ∈ x.powerset, hiddenCoefficient eq s p) = eq.hidden (witness p x) := by
    rw [witness, map_sum]
    apply sum_congr rfl
    intro s _
    by_cases h : s.card ≤ k <;> simp [hiddenCoefficient, vectorCoefficient, h]
  have fixed : evaluate (fixedResidual eq) x = eq.visible (bitVector x) + -eq.target := by
    simp [fixedResidual, evaluate_monomial, evaluate_linearCoefficients]
  simp only [evaluate, residual, sum_add_distrib]
  change evaluate (fixedResidual eq) x + _ = _
  rw [fixed, hidden]
  abel

private theorem residual_degree {k : Nat} (eq : Equation (I → F₂) H) (p : Parameter I H k) :
    DegreeLE (residual eq p) (max 1 k) := by
  intro s large
  have beyondOne : 1 < s.card := lt_of_le_of_lt (le_max_left _ _) large
  have beyondK : k < s.card := lt_of_le_of_lt (le_max_right _ _) large
  have nonempty : (∅ : Finset I).card < s.card := by
    rw [card_empty]
    exact lt_trans Nat.zero_lt_one beyondOne
  simp only [residual, fixedResidual, Pi.add_apply, hiddenCoefficient, dite_eq_right (not_le.mpr beyondK)]
  rw [linearCoefficients_degree _ s beyondOne, monomial_degree ∅ _ s nonempty]
  simp

def outputDegree (k : Nat) : Nat := 1 + max 1 k

def check {k : Nat} (eq : Equation (I → F₂) H) (s : Finset I) :
    ParameterEquation (Parameter I H k) :=
  (∑ u ∈ s.powerset, ∑ v ∈ s.powerset,
    if u ∪ v = s then indicator eq u • hiddenCoefficient eq v else 0,
    - (∑ u ∈ s.powerset, ∑ v ∈ s.powerset,
      if u ∪ v = s then indicator eq u * fixedResidual eq v else 0))

theorem check_exact {k : Nat} (eq : Equation (I → F₂) H) (p : Parameter I H k) (s : Finset I) :
    (check eq s).1 p = (check (k := k) eq s).2 ↔
      multiply (indicator eq) (residual eq p) s = 0 := by
  have expanded : multiply (indicator eq) (residual eq p) s =
      (∑ u ∈ s.powerset, ∑ v ∈ s.powerset,
        if u ∪ v = s then indicator eq u * fixedResidual eq v else 0) + (check eq s).1 p := by
    rw [multiply_local]
    simp only [check, LinearMap.sum_apply]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases same : u ∪ v = s <;>
      simp [same, residual, mul_add, smul_eq_mul]
  rw [expanded, add_comm, add_eq_zero_iff_eq_neg]
  rfl

noncomputable def supports (I : Type) [DecidableEq I] [Fintype I] (k : Nat) :
    Finset (Finset I) :=
  (Finset.range (k + 1)).biUnion fun j => (Finset.univ : Finset I).powersetCard j

@[simp] theorem mem_supports {k : Nat} {s : Finset I} :
    s ∈ supports I k ↔ s.card ≤ k := by
  simp only [supports, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro allowed
    exact ⟨s.card, by omega, rfl⟩

theorem card_supports_le (k : Nat) :
    (supports I k).card ≤ ∑ j ∈ Finset.range (k + 1), (Fintype.card I).choose j := by
  unfold supports
  exact (Finset.card_biUnion_le).trans (by simp [card_powersetCard])

theorem parameter_finrank [FiniteDimensional F₂ H] (k : Nat) :
    Module.finrank F₂ (Parameter I H k) = (supports I k).card * Module.finrank F₂ H := by
  let slots : {s : Finset I // s.card ≤ k} ≃ ↥(supports I k) := {
    toFun := fun s => ⟨s.val, mem_supports.mpr s.property⟩
    invFun := fun s => ⟨s.val, mem_supports.mp s.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have count : Fintype.card {s : Finset I // s.card ≤ k} = (supports I k).card :=
    (Fintype.card_congr slots).trans (Fintype.card_coe _)
  rw [Module.finrank_pi_fintype]
  simp [count]

noncomputable def compile (k : Nat) (system : List (Equation (I → F₂) H)) :
    List (ParameterEquation (Parameter I H k)) :=
  system.flatMap fun eq => (supports I (outputDegree k)).toList.map (check eq)

theorem compile_length (k : Nat) (system : List (Equation (I → F₂) H)) :
    (compile k system).length = system.length * (supports I (outputDegree k)).card := by
  induction system with
  | nil => simp [compile]
  | cons eq tail ih =>
    simp only [compile, List.flatMap_cons, List.length_append, List.length_map, length_toList,
      List.length_cons] at *
    rw [ih, Nat.add_mul, one_mul, Nat.add_comm]

theorem compile_length_le (k : Nat) (system : List (Equation (I → F₂) H)) :
    (compile k system).length ≤ system.length *
      ∑ j ∈ Finset.range (outputDegree k + 1), (Fintype.card I).choose j := by
  rw [compile_length]
  exact Nat.mul_le_mul_left _ (card_supports_le _)

theorem compile_exact {k : Nat} (system : List (Equation (I → F₂) H)) (p : Parameter I H k) :
    Satisfies (compile k system) p ↔
      ∀ x : Finset I, ∀ eq ∈ system, eq.Holds (bitVector x) (witness p x) := by
  have localCheck : ∀ eq : Equation (I → F₂) H, ∀ x : Finset I,
      evaluate (multiply (indicator eq) (residual eq p)) x = 0 ↔
        eq.Holds (bitVector x) (witness p x) := by
    intro eq x
    classical
    rw [evaluate_multiply, indicator_eval, residual_eval]
    by_cases active : eq.Active (bitVector x) <;> simp [active, Equation.Holds, sub_eq_zero]
  constructor
  · intro valid x eq inSystem
    apply (localCheck eq x).mp
    have allZero : multiply (indicator eq) (residual eq p) = 0 := by
      funext s
      change multiply (indicator eq) (residual eq p) s = 0
      by_cases allowed : s.card ≤ outputDegree k
      · apply (check_exact eq p s).mp
        apply valid
        apply List.mem_flatMap.mpr
        refine ⟨eq, inSystem, List.mem_map.mpr ⟨s, ?_, rfl⟩⟩
        exact Finset.mem_toList.mpr (mem_supports.mpr allowed)
      · exact multiply_degree (indicator_degree eq) (residual_degree eq p) s (lt_of_not_ge allowed)
    rw [allZero, evaluate_zero]
  · intro valid row inCompiled
    obtain ⟨eq, inSystem, entry⟩ := List.mem_flatMap.mp inCompiled
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp entry
    apply (check_exact eq p s).mpr
    have allZero : multiply (indicator eq) (residual eq p) = 0 := by
      apply evaluate_injective
      funext x
      change evaluate (multiply (indicator eq) (residual eq p)) x = evaluate 0 x
      rw [evaluate_zero]
      exact (localCheck eq x).mpr (valid x eq inSystem)
    simp [allZero]

end BooleanWitnessSynthesis

#print axioms BooleanWitnessSynthesis.check_exact
#print axioms BooleanWitnessSynthesis.compile_exact
#print axioms BooleanWitnessSynthesis.compile_length_le
#print axioms BooleanWitnessSynthesis.parameter_finrank
