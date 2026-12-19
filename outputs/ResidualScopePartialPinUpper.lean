import ResidualScopePartialPinRank
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! An affine read of bounded-degree moments decides every signed pin of bounded size. -/
namespace CanonicalResidual.PinSummary.Partial

open scoped BigOperators

def ones {n : Nat} (s : Finset (Fin n)) (b : Row n) : Finset (Fin n) :=
  s.filter (fun i => b i = true)

def zeros {n : Nat} (s : Finset (Fin n)) (b : Row n) : Finset (Fin n) :=
  s.filter (fun i => b i = false)

private theorem split_disjoint {n : Nat} (s : Finset (Fin n)) (b : Row n) :
    Disjoint (ones s b) (zeros s b) := by
  apply Finset.disjoint_left.mpr
  intro i yes no
  have h := (Finset.mem_filter.mp yes).2
  have g := (Finset.mem_filter.mp no).2
  rw [h] at g
  contradiction

private theorem split_union {n : Nat} (s : Finset (Fin n)) (b : Row n) :
    ones s b ∪ zeros s b = s := by
  ext i
  cases eq : b i <;> simp [ones,zeros,eq]

private def term (n k : Nat) (s : Finset (Fin n)) : (Monomial n k → Field) →ᵃ[Field] Field :=
  if within : s ≠ ∅ ∧ s.card ≤ k then
    AffineMap.proj (k := Field) (⟨s,within⟩ : Monomial n k)
  else AffineMap.const Field _ 1

private theorem term_exact {n k : Nat} (s : Finset (Fin n)) (small : s.card ≤ k) (a : Row n) :
    term n k s (monomialFeatures n k a) = ∏ i ∈ s, encodeBit (a i) := by
  by_cases empty : s = ∅
  · simp [term,empty]
  · simp [term,empty,small,monomialFeatures]

noncomputable def pinFunctional {n k : Nat} (s : SmallSupport n k) (b : Row n) :
    (Monomial n k → Field) →ᵃ[Field] Field :=
  ∑ t ∈ (zeros s.val b).powerset, term n k (ones s.val b ∪ t)

private theorem affine_sum_eval {I V : Type} [AddCommGroup V] [Module Field V]
    (s : Finset I) (g : I → V →ᵃ[Field] Field) (m : V) :
    (∑ t ∈ s, g t) m = ∑ t ∈ s, g t m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s absent ih =>
    simp only [Finset.sum_insert absent]
    change g a m + (∑ t ∈ s, g t) m = _
    rw [ih]

theorem pinFunctional_product {n k : Nat} (s : SmallSupport n k) (b a : Row n) :
    pinFunctional s b (monomialFeatures n k a) = ∏ i ∈ s.val, encodeBit (a i == b i) := by
  classical
  unfold pinFunctional
  rw [affine_sum_eval]
  calc
    _ = ∑ t ∈ (zeros s.val b).powerset, ∏ i ∈ ones s.val b ∪ t, encodeBit (a i) := by
      apply Finset.sum_congr rfl
      intro t seen
      have covered : ones s.val b ∪ t ⊆ s.val := by
        calc
          _ ⊆ ones s.val b ∪ zeros s.val b :=
            Finset.union_subset_union (fun _ h => h) (Finset.mem_powerset.mp seen)
          _ = s.val := split_union s.val b
      exact term_exact _ ((Finset.card_le_card covered).trans s.property) a
    _ = (∏ i ∈ ones s.val b, encodeBit (a i)) *
        (∑ t ∈ (zeros s.val b).powerset, ∏ i ∈ t, encodeBit (a i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t seen
      exact Finset.prod_union ((split_disjoint s.val b).mono_right (Finset.mem_powerset.mp seen))
    _ = ∏ i ∈ s.val, encodeBit (a i == b i) := by
      rw [← Finset.prod_add_one]
      have left : (∏ i ∈ ones s.val b, encodeBit (a i)) =
          ∏ i ∈ ones s.val b, encodeBit (a i == b i) := by
        apply Finset.prod_congr rfl
        intro i seen
        have yes := (Finset.mem_filter.mp seen).2
        simp [yes]
      have right : (∏ i ∈ zeros s.val b, (encodeBit (a i) + 1)) =
          ∏ i ∈ zeros s.val b, encodeBit (a i == b i) := by
        apply Finset.prod_congr rfl
        intro i seen
        have no := (Finset.mem_filter.mp seen).2
        rw [no]
        cases hx : a i <;> decide
      rw [left,right,← Finset.prod_union (split_disjoint s.val b),split_union]

theorem pinFunctional_values {n k : Nat} (s : SmallSupport n k) (b a : Row n) :
    (a ∈ signed s.val b → pinFunctional s b (monomialFeatures n k a) = 1) ∧
      (a ∉ signed s.val b → pinFunctional s b (monomialFeatures n k a) = 0) := by
  classical
  rw [pinFunctional_product]
  constructor
  · intro yes
    apply Finset.prod_eq_one
    intro i used
    rw [yes i used]
    cases b i <;> decide
  · intro no
    change ¬ ∀ i ∈ s.val, a i = b i at no
    push Not at no
    obtain ⟨i,used,wrong⟩ := no
    apply Finset.prod_eq_zero used
    cases ha : a i <;> cases hb : b i <;> simp_all [encodeBit]

theorem monomial_decoding {n k : Nat} (rows : Set (Row n)) (s : SmallSupport n k) (b : Row n) :
    (∃ m ∈ summary (monomialFeatures n k) rows, pinFunctional s b m = 1) ↔ HasHit rows (signed s.val b) := by
  classical
  constructor
  · rintro ⟨m,hm,one⟩
    by_contra no
    have allZero : summary (monomialFeatures n k) rows ≤
        ({(0 : Field)} : AffineSubspace Field Field).comap (pinFunctional s b) := by
      apply affineSpan_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      apply AffineSubspace.mem_comap.mpr
      exact (AffineSubspace.mem_singleton_iff (k := Field) _ _).mpr
        ((pinFunctional_values s b a).2 (fun yes => no ⟨a,ha,yes⟩))
    have h := AffineSubspace.eq_of_mem_singleton (AffineSubspace.mem_comap.mp (allZero hm))
    rw [one] at h
    exact one_ne_zero h
  · rintro ⟨a,ha,yes⟩
    exact ⟨monomialFeatures n k a,subset_affineSpan Field _ ⟨a,ha,rfl⟩,
      (pinFunctional_values s b a).1 yes⟩

theorem pin_term_count {n k : Nat} (s : SmallSupport n k) (b : Row n) :
    (zeros s.val b).powerset.card = 2^(zeros s.val b).card := Finset.card_powerset _

end CanonicalResidual.PinSummary.Partial
