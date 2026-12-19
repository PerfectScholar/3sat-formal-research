import TernaryMonitorCertificates
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Finsupp.Indicator

/-! Expanded monomial count can grow under the same affine substitution. -/

namespace TernaryMonitorSupport

open AffinePivotDefect (F₂)
open AffineHullBlindCNF (Source)
open TernaryMonitorCertificates MvPolynomial
open TernarySelectorProbeHardness (Variable)
open scoped BigOperators

noncomputable section

variable {A : Type} [DecidableEq A]

private def exponent (s : Finset A) : A →₀ Nat := Finsupp.indicator s fun _ _ => 1

private theorem exponent_injective : Function.Injective (exponent (A := A)) := by
  intro s t equal
  ext j
  have coordinate := congrArg (fun d : A →₀ Nat => d j) equal
  change exponent s j = exponent t j at coordinate
  constructor
  · intro hs
    by_contra ht
    have left : exponent s j = 1 := by simp [exponent, Finsupp.indicator_apply, hs]
    have right : exponent t j = 0 := by simp [exponent, Finsupp.indicator_apply, ht]
    rw [left, right] at coordinate
    exact Nat.one_ne_zero coordinate
  · intro ht
    by_contra hs
    have left : exponent s j = 0 := by simp [exponent, Finsupp.indicator_apply, hs]
    have right : exponent t j = 1 := by simp [exponent, Finsupp.indicator_apply, ht]
    rw [left, right] at coordinate
    exact Nat.zero_ne_one coordinate

private theorem exponent_support (s : Finset A) : (exponent s).support = s := by
  ext j
  simp [Finsupp.mem_support_iff, exponent, Finsupp.indicator_apply]

private theorem product_variables (s : Finset A) :
    (∏ j ∈ s, (X j : Poly A)) = monomial (exponent s) 1 := by
  rw [← prod_X_pow_eq_monomial, exponent_support]
  apply Finset.prod_congr rfl
  intro j hj
  simp [exponent, Finsupp.indicator_apply, hj]

omit [DecidableEq A] in
private theorem neg_self (p : Poly A) : -p = p := by
  ext d
  rw [coeff_neg, ZMod.neg_eq_self_mod_two]

theorem complement_product_support (s : Finset A) :
    (∏ j ∈ s, (1 - X j : Poly A)).support.card = 2 ^ s.card := by
  have expand :
      (∏ j ∈ s, (1 - X j : Poly A)) = ∑ t ∈ s.powerset, monomial (exponent t) 1 := by
    simp_rw [sub_eq_add_neg, neg_self]
    have revise (j : A) : (1 : Poly A) + X j = X j + 1 := add_comm _ _
    simp_rw [revise]
    rw [Finset.prod_add_one]
    simp only [product_variables]
  have support :
      (∑ t ∈ s.powerset, monomial (exponent t) (1 : F₂)).support =
        s.powerset.image exponent := by
    ext d
    rw [mem_support_iff, coeff_sum, Finset.mem_image]
    by_cases hit : ∃ t ∈ s.powerset, exponent t = d
    · obtain ⟨t, ht, rfl⟩ := hit
      rw [Finset.sum_eq_single t]
      · exact ⟨fun _ => ⟨t, ht, rfl⟩, fun _ => by simp [coeff_monomial]⟩
      · intro u _ different
        have ne : exponent u ≠ exponent t := fun equal => different (exponent_injective equal)
        simp [coeff_monomial, ne]
      · exact fun absent => (absent ht).elim
    · have zero : (∑ t ∈ s.powerset, (monomial (exponent t) (1 : F₂) : Poly A).coeff d) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        have different : exponent t ≠ d := fun equal => hit ⟨t, ht, equal⟩
        simp [coeff_monomial, different]
      rw [zero]
      exact iff_of_false (by simp) hit
  rw [expand, support, Finset.card_image_of_injective _ exponent_injective, Finset.card_powerset]

omit [DecidableEq A] in
private theorem mul_support_le (p q : Poly A) :
    (p * q).support.card ≤ p.support.card * q.support.card :=
  AddMonoidAlgebra.card_support_coeff_mul_le p q

omit [DecidableEq A] in
private theorem pow_support_le (p : Poly A) (n : Nat) :
    (p ^ n).support.card ≤ p.support.card ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mul_support_le _ _).trans (Nat.mul_le_mul_right _ ih)

omit [DecidableEq A] in
private theorem prod_support_le {B : Type} (s : Finset B) (f : B → Poly A) :
    (∏ b ∈ s, f b).support.card ≤ ∏ b ∈ s, (f b).support.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b rest absent ih =>
    rw [Finset.prod_insert absent, Finset.prod_insert absent]
    exact (mul_support_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem substitution_support_bound {B : Type} (sub : B → Poly A)
    (twoTerms : ∀ b, (sub b).support.card ≤ 2) (p : Poly B) :
    (bind₁ sub p).support.card ≤ p.support.card * 2 ^ p.totalDegree := by
  classical
  have each (e : B →₀ Nat) (belongs : e ∈ p.support) :
      (bind₁ sub (monomial e (p.coeff e))).support.card ≤ 2 ^ p.totalDegree := by
    rw [bind₁_monomial]
    have c : (C (p.coeff e) : Poly A).support.card ≤ 1 := by
      rw [support_C]
      split <;> simp
    have factors : (∏ i ∈ e.support, sub i ^ e i).support.card ≤ 2 ^ p.totalDegree := by
      calc
        _ ≤ ∏ i ∈ e.support, (sub i ^ e i).support.card := prod_support_le _ _
        _ ≤ ∏ i ∈ e.support, (2 : Nat) ^ e i := by
          exact Finset.prod_le_prod fun i _ =>
            (pow_support_le _ _).trans (Nat.pow_le_pow_left (twoTerms i) _)
        _ = 2 ^ (e.sum fun _ exp => exp) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
        _ ≤ 2 ^ p.totalDegree := Nat.pow_le_pow_right (by decide) (le_totalDegree belongs)
    exact (mul_support_le _ _).trans (by simpa using Nat.mul_le_mul c factors)
  have asSum : bind₁ sub p = ∑ e ∈ p.support, bind₁ sub (monomial e (p.coeff e)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [asSum]
  refine (Finset.card_le_card support_sum).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_sum (fun e member => each e member)

private theorem activation_two_terms {V : Type} [DecidableEq V] {m : Nat} (f : Source V m)
    (v : Variable V m) : (activation f v).support.card ≤ 2 := by
  rcases v with v | (i | ⟨c, i⟩)
  · simp [activation, support_X]
  · change (if i = 2 then (0 : Poly V) else 1).support.card ≤ 2
    split <;> simp
  · change (if i = 0 then (1 : Poly V) else falseFactor (f c 0)).support.card ≤ 2
    split
    · simp
    · by_cases sign : (f c 0).2 = true
      · simpa [falseFactor, sign] using
          (complement_product_support ({(f c 0).1} : Finset V)).le
      · simp [falseFactor, sign, support_X]

theorem specialization_support_bound {V : Type} [DecidableEq V] {m : Nat} (f : Source V m)
    (p : Poly (Variable V m)) :
    (bind₁ (activation f) p).support.card ≤ p.support.card * 2 ^ p.totalDegree :=
  substitution_support_bound _ (activation_two_terms f) p

def positiveRows (n : Nat) : Source (Fin n) n := fun c _ => (c, true)

def auxiliaryMonomial (n : Nat) : Poly (Variable (Fin n) n) :=
  ∏ c : Fin n, X (uVar c)

theorem auxiliary_monomial_one_term (n : Nat) :
    (auxiliaryMonomial n).support.card = 1 := by
  have inj : Function.Injective (uVar (V := Fin n) (m := n)) := by
    intro i j same
    simpa using same
  have form : auxiliaryMonomial n =
      ∏ v ∈ Finset.univ.image (uVar (V := Fin n) (m := n)), (X v : Poly (Variable (Fin n) n)) := by
    rw [Finset.prod_image]
    · rfl
    · exact fun i _ j _ same => inj same
  rw [form, product_variables]
  simp [support_monomial]

theorem specialization_has_exponential_support (n : Nat) :
    (bind₁ (activation (positiveRows n)) (auxiliaryMonomial n)).support.card = 2 ^ n := by
  have form : bind₁ (activation (positiveRows n)) (auxiliaryMonomial n) =
      ∏ v : Fin n, (1 - X v : Poly (Fin n)) := by
    simp [auxiliaryMonomial, activation, positiveRows, falseFactor, bind₁_X_right]
  rw [form, complement_product_support, Finset.card_univ, Fintype.card_fin]

end
end TernaryMonitorSupport

#print axioms TernaryMonitorSupport.auxiliary_monomial_one_term
#print axioms TernaryMonitorSupport.specialization_has_exponential_support
#print axioms TernaryMonitorSupport.specialization_support_bound
