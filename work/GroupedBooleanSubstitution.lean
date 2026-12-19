import BooleanSignedPatterns
import BooleanPolynomialCalculus

/-! Substitute, cancel identical products, then expand the remaining groups. -/

namespace GroupedBooleanSubstitution

open AffinePivotDefect (F₂)
open AffineHullBlindCNF (Source)
open TernaryMonitorCertificates (Poly activation eval_substitution falseFactor)
open TernarySelectorProbeHardness (Variable)
open BooleanSquarefree BooleanSignedPatterns
open scoped BigOperators

noncomputable section

variable {A B : Type} [DecidableEq A]

abbrev Groups (A : Type) := Pattern A →₀ F₂

def expandGroups : Groups A →+ NormalForm A where
  toFun groups := groups.sum fun p c => c • expand p
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

@[simp] theorem expand_single (p : Pattern A) (c : F₂) :
    expandGroups (Finsupp.single p c) = c • expand p := by
  change (Finsupp.single p c).sum (fun u a => a • expand u) = _
  exact Finsupp.sum_single_index (zero_smul _ _)

omit [DecidableEq A] in
theorem scaled_value (x : A → F₂) (c : F₂) (p : NormalForm A) :
    value x (c • p) = c * value x p := by
  rcases AffinePivotDefect.bit_cases c with h | h <;> simp [h]

theorem coefficient (groups : Groups A) (s : Finset A) :
    expandGroups groups s = ∑ p ∈ groups.support,
      if Disjoint p.positive p.negative ∧ p.positive ⊆ s ∧
        s ⊆ p.positive ∪ p.negative then groups p else 0 := by
  change (∑ p ∈ groups.support, groups p • expand p) s = _
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finsupp.smul_apply, smul_eq_mul, coeff_expand]
  split <;> simp

theorem support_bound (groups : Groups A) :
    (expandGroups groups).support.card ≤ ∑ p ∈ groups.support,
      if Disjoint p.positive p.negative then 2 ^ p.negative.card else 0 := by
  change (groups.sum fun p c => c • expand p).support.card ≤ _
  have subset : (groups.sum fun p c => c • expand p).support ⊆
      groups.support.biUnion (fun p => (groups p • expand p).support) := Finsupp.support_sum
  apply (Finset.card_le_card subset).trans
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro p hp
  have one : groups p = 1 := by
    rcases AffinePivotDefect.bit_cases (groups p) with h | h
    · exact ((Finsupp.mem_support_iff.mp hp) h).elim
    · exact h
  rw [one, one_smul, support_expand]

def factorPoly : Factor A → Poly A
  | .zero => 0
  | .one => 1
  | .positive v => MvPolynomial.X v
  | .negative v => 1 - MvPolynomial.X v

omit [DecidableEq A] in
@[simp] theorem eval_factor_poly (x : A → F₂) (f : Factor A) :
    MvPolynomial.eval x (factorPoly f) = factorValue x f := by
  cases f <;> simp [factorPoly, factorValue]

def collectMonomial (sub : B → Factor A) (e : B →₀ Nat) : Option (Pattern A) :=
  collect (e.support.toList.map sub)

private theorem toList_product (s : Finset B) (g : B → F₂) :
    (s.toList.map g).prod = ∏ v ∈ s, g v := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe]
  change ((↑s.val.toList : Multiset B).map g).prod = (s.val.map g).prod
  rw [Multiset.coe_toList]

private theorem value_collected (sub : B → Factor A) (e : B →₀ Nat) (x : A → F₂) :
    optionValue x (collectMonomial sub e) = ∏ v ∈ e.support, factorValue x (sub v) ^ e v := by
  rw [collectMonomial, collect_value, List.map_map, toList_product]
  apply Finset.prod_congr rfl
  intro v present
  exact (bit_pow _ (Finsupp.mem_support_iff.mp present)).symm

private def weightedGroup (sub : B → Factor A) (e : B →₀ Nat) (c : F₂) : Groups A :=
  match collectMonomial sub e with
  | none => 0
  | some p => Finsupp.single p c

def group (sub : B → Factor A) (p : Poly B) : Groups A :=
  ∑ e ∈ p.support, weightedGroup sub e (p.coeff e)

private theorem value_weightedGroup (sub : B → Factor A) (e : B →₀ Nat) (c : F₂) (x : A → F₂) :
    value x (expandGroups (weightedGroup sub e c)) = c * optionValue x (collectMonomial sub e) := by
  cases pick : collectMonomial sub e <;>
    simp [weightedGroup, pick, optionValue, scaled_value, value_expand]

theorem normalize_grouped (sub : B → Factor A) (p : Poly B) :
    normalize (MvPolynomial.bind₁ (fun v => factorPoly (sub v)) p) = expandGroups (group sub p) := by
  apply ext_of_values
  intro x
  rw [value_normalize, eval_substitution]
  simp only [eval_factor_poly, group, map_sum, value_weightedGroup, value_collected]
  conv_lhs => rw [p.as_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [MvPolynomial.eval_monomial]
  rfl

omit [DecidableEq A] in
def activationFactor {m : Nat} (f : Source A m) : Variable A m → Factor A
  | .inl v => .positive v
  | .inr (.inl i) => if i = 2 then .zero else .one
  | .inr (.inr (c, i)) => if i = 0 then .one
      else if (f c 0).2 then .negative (f c 0).1 else .positive (f c 0).1

omit [DecidableEq A] in
theorem activation_factorPoly {m : Nat} (f : Source A m) (v : Variable A m) :
    factorPoly (activationFactor f v) = activation f v := by
  rcases v with v | (i | ⟨c, i⟩)
  · rfl
  · simp only [activationFactor, activation]
    split <;> rfl
  · simp only [activationFactor, activation]
    split
    · rfl
    · unfold falseFactor
      split <;> rfl

theorem specialize_grouped {m : Nat} (f : Source A m) (p : Poly (Variable A m)) :
    normalize (MvPolynomial.bind₁ (activation f) p) = expandGroups (group (activationFactor f) p) := by
  simpa only [activation_factorPoly] using normalize_grouped (activationFactor f) p

theorem normalization_rule (axioms : Set (Poly A)) (d : Nat) (known : List (Poly A))
    {p q : Poly A} (prior : p ∈ known) (same : normalize p = normalize q)
    (degree : q.totalDegree ≤ d) :
    BooleanPolynomialCalculus.Rule axioms d known q :=
  .normalize prior ((normalize_eq_iff p q).mp same) degree

end
end GroupedBooleanSubstitution

#print axioms GroupedBooleanSubstitution.coefficient
#print axioms GroupedBooleanSubstitution.support_bound
#print axioms GroupedBooleanSubstitution.specialize_grouped
#print axioms GroupedBooleanSubstitution.normalization_rule
