import TernaryMonitorCertificates
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! Canonical squarefree coefficients for polynomial functions on the Boolean cube. -/

namespace BooleanSquarefree

open AffinePivotDefect (F₂)
open TernaryMonitorCertificates (Poly)
open scoped BigOperators

noncomputable section

variable {A : Type}

abbrev NormalForm (A : Type) := Finset A →₀ F₂

def term (x : A → F₂) (s : Finset A) : F₂ := ∏ i ∈ s, x i

def value (x : A → F₂) : NormalForm A →+ F₂ where
  toFun w := w.sum fun s c => c * term x s
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

@[simp] theorem value_single (x : A → F₂) (s : Finset A) (c : F₂) :
    value x (Finsupp.single s c) = c * term x s := by
  change (Finsupp.single s c).sum (fun t b => b * term x t) = _
  exact Finsupp.sum_single_index (zero_mul _)

theorem bit_pow {k : Nat} (b : F₂) (positive : k ≠ 0) : b ^ k = b := by
  rcases AffinePivotDefect.bit_cases b with h | h <;> simp [h, zero_pow positive]

def normalize (p : Poly A) : NormalForm A :=
  ∑ e ∈ p.support, Finsupp.single e.support (p.coeff e)

theorem value_normalize (x : A → F₂) (p : Poly A) :
    value x (normalize p) = MvPolynomial.eval x p := by
  classical
  rw [normalize, map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [value_single, MvPolynomial.eval_monomial]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact (bit_pow (x i) (Finsupp.mem_support_iff.mp hi)).symm

variable [DecidableEq A]

def characteristic (s : Finset A) (i : A) : F₂ := if i ∈ s then 1 else 0

private theorem term_characteristic (s t : Finset A) :
    term (characteristic t) s = if s ⊆ t then 1 else 0 := by
  by_cases h : s ⊆ t
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun i hi => by simp [characteristic, h hi]
  · rw [ite_eq_right h]
    obtain ⟨i, hi, absent⟩ : ∃ i ∈ s, i ∉ t := by
      by_contra! all
      exact h (fun _ before => all _ before)
    exact Finset.prod_eq_zero hi (by simp [characteristic, absent])

theorem value_characteristic (w : NormalForm A) (t : Finset A) :
    value (characteristic t) w = ∑ s ∈ t.powerset, w s := by
  have factor (s : Finset A) : w s * (if s ⊆ t then (1 : F₂) else 0) =
      if s ⊆ t then w s else 0 := by split <;> simp
  change (∑ s ∈ w.support, w s * term (characteristic t) s) = _
  simp_rw [term_characteristic, factor]
  rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro s hi
    exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hi).2
  · intro s hs missing
    apply Finsupp.notMem_support_iff.mp
    exact fun inSupport => missing (Finset.mem_filter.mpr ⟨inSupport, Finset.mem_powerset.mp hs⟩)

theorem eq_zero_of_values_zero (w : NormalForm A) (zero : ∀ x, value x w = 0) :
    w = 0 := by
  ext s
  change w s = 0
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have h := zero (characteristic s)
    rw [value_characteristic, Finset.sum_eq_single s] at h
    · exact h
    · intro t inPowerset other
      apply ih t
      exact ssubset_of_subset_of_ne (Finset.mem_powerset.mp inPowerset) other
    · simp

theorem ext_of_values {p q : NormalForm A} (h : ∀ x, value x p = value x q) : p = q := by
  have diff : p - q = 0 := eq_zero_of_values_zero _ (fun x => by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp diff

theorem normalize_eq_iff (p q : Poly A) :
    normalize p = normalize q ↔ ∀ x : A → F₂, MvPolynomial.eval x p = MvPolynomial.eval x q := by
  constructor
  · intro eq x
    rw [← value_normalize, eq, value_normalize]
  · intro same
    apply ext_of_values
    intro x
    rw [value_normalize, value_normalize, same]

end
end BooleanSquarefree

#print axioms BooleanSquarefree.value_normalize
#print axioms BooleanSquarefree.normalize_eq_iff
