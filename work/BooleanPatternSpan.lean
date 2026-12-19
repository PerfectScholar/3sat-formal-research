import BooleanSignedPatterns
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! A spanning set of witnessed states suffices for signed-pattern identity testing. -/

namespace BooleanPatternSpan

open AffinePivotDefect (F₂)
open BooleanSignedPatterns
open Module
open scoped BigOperators

noncomputable section

variable {A J : Type} [DecidableEq A] [Fintype J]

abbrev State (J : Type) := J → F₂

def mask (p : Pattern A) (v : A) (b : F₂) : F₂ :=
  (if v ∈ p.positive then b else 1) * (if v ∈ p.negative then 1 - b else 1)

def update (patterns : J → Pattern A) (v : A) (b : F₂) : State J →ₗ[F₂] State J where
  toFun state j := mask (patterns j) v b * state j
  map_add' x y := by funext j; exact mul_add _ _ _
  map_smul' a x := by
    funext j
    change mask (patterns j) v b * (a * x j) = a * (mask (patterns j) v b * x j)
    rw [mul_left_comm]

def vectors (patterns : J → Pattern A) (weights : State J) (s : Finset A) :
    Set (State J) :=
  Set.range fun x : A → F₂ => fun j => weights j * ∏ v ∈ s, mask (patterns j) v (x v)

omit [Fintype J] in
private theorem insert_vector_value (patterns : J → Pattern A) (weights : State J) {s : Finset A}
    {v : A} (fresh : v ∉ s) (x : A → F₂) :
    (fun j => weights j * ∏ i ∈ insert v s, mask (patterns j) i (x i)) =
      update patterns v (x v) (fun j => weights j * ∏ i ∈ s, mask (patterns j) i (x i)) := by
  funext j
  change weights j * (∏ i ∈ insert v s, mask (patterns j) i (x i)) =
    mask (patterns j) v (x v) * (weights j * ∏ i ∈ s, mask (patterns j) i (x i))
  rw [Finset.prod_insert fresh, mul_left_comm]

omit [Fintype J] in
theorem vectors_insert (patterns : J → Pattern A) (weights : State J) {s : Finset A} {v : A}
    (fresh : v ∉ s) :
    vectors patterns weights (insert v s) =
      update patterns v 0 '' vectors patterns weights s ∪
      update patterns v 1 '' vectors patterns weights s := by
  have extend (x : A → F₂) (b : F₂) :
      update patterns v b (fun j => weights j * ∏ i ∈ s, mask (patterns j) i (x i)) ∈
        vectors patterns weights (insert v s) := by
    refine ⟨Function.update x v b, ?_⟩
    change (fun j => weights j * ∏ i ∈ insert v s, mask (patterns j) i (Function.update x v b i)) = _
    rw [insert_vector_value _ _ fresh (Function.update x v b), Function.update_self]
    congr 1
    funext j
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have ne : i ≠ v := fun h => fresh (h ▸ hi)
    rw [Function.update_of_ne ne]
  apply Set.Subset.antisymm
  · rintro y ⟨x, rfl⟩
    change (fun j => weights j * ∏ i ∈ insert v s, mask (patterns j) i (x i)) ∈ _
    rw [insert_vector_value _ _ fresh x]
    rcases AffinePivotDefect.bit_cases (x v) with h | h
    · rw [h]
      exact Or.inl ⟨_, ⟨x, rfl⟩, rfl⟩
    · rw [h]
      exact Or.inr ⟨_, ⟨x, rfl⟩, rfl⟩
  · rintro y (⟨u, ⟨x, rfl⟩, rfl⟩ | ⟨u, ⟨x, rfl⟩, rfl⟩)
    · exact extend x 0
    · exact extend x 1

def candidates (patterns : J → Pattern A) (v : A) (states : Finset (State J)) : Finset (State J) := by
  classical
  exact (states.image (update patterns v 0)) ∪ (states.image (update patterns v 1))

theorem candidates_card (patterns : J → Pattern A) (v : A) (states : Finset (State J)) :
    (candidates patterns v states).card ≤ 2 * states.card := by
  classical
  unfold candidates
  calc
    _ ≤ (states.image (update patterns v 0)).card + (states.image (update patterns v 1)).card :=
      Finset.card_union_le _ _
    _ ≤ states.card + states.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := (two_mul _).symm

private theorem candidates_set (patterns : J → Pattern A) (v : A) (states : Finset (State J)) :
    (↑(candidates patterns v states) : Set (State J)) =
      update patterns v 0 '' (states : Set (State J)) ∪ update patterns v 1 '' (states : Set (State J)) := by
  classical
  simp [candidates]

def Frontier (patterns : J → Pattern A) (weights : State J) (s : Finset A)
    (states : Finset (State J)) : Prop :=
  (↑states : Set (State J)) ⊆ vectors patterns weights s ∧
    Submodule.span F₂ (↑states : Set (State J)) = Submodule.span F₂ (vectors patterns weights s) ∧
    states.card ≤ Fintype.card J

private theorem small_span (s : Finset (State J)) :
    ∃ kept : Finset (State J), (kept : Set (State J)) ⊆ s ∧
      Submodule.span F₂ (kept : Set (State J)) = Submodule.span F₂ (s : Set (State J)) ∧
      kept.card ≤ Fintype.card J := by
  classical
  obtain ⟨kept, subset, count, same, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn F₂ (s : Set (State J))
  refine ⟨kept, subset, same, ?_⟩
  rw [count, ← Module.finrank_pi F₂]
  exact Submodule.finrank_le _

theorem advance_frontier (patterns : J → Pattern A) (weights : State J) {s : Finset A} {v : A}
    (fresh : v ∉ s) {states : Finset (State J)} (current : Frontier patterns weights s states) :
    (candidates patterns v states).card ≤ 2 * Fintype.card J ∧
      ∃ kept : Finset (State J), (kept : Set (State J)) ⊆ candidates patterns v states ∧
        Frontier patterns weights (insert v s) kept := by
  refine ⟨(candidates_card _ _ _).trans (Nat.mul_le_mul_left 2 current.2.2), ?_⟩
  have sound : (↑(candidates patterns v states) : Set (State J)) ⊆ vectors patterns weights (insert v s) := by
    rw [candidates_set, vectors_insert _ _ fresh]
    exact Set.union_subset_union (Set.image_mono current.1) (Set.image_mono current.1)
  have spans : Submodule.span F₂ (↑(candidates patterns v states) : Set (State J)) =
      Submodule.span F₂ (vectors patterns weights (insert v s)) := by
    rw [candidates_set, vectors_insert _ _ fresh, Submodule.span_union, Submodule.span_union]
    simp only [← Submodule.map_span, current.2.1]
  obtain ⟨kept, sub, base, count⟩ := small_span (candidates patterns v states)
  exact ⟨kept, sub, sub.trans sound, base.trans spans, count⟩

theorem frontier_exists (patterns : J → Pattern A) (weights : State J) (s : Finset A) :
    ∃ states : Finset (State J), Frontier patterns weights s states := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have init : vectors patterns weights ∅ = ({weights} : Set (State J)) := by
      ext v
      simp [vectors, mul_one]
    obtain ⟨kept, sub, spanEq, count⟩ := small_span ({weights} : Finset (State J))
    refine ⟨kept, ?_⟩
    unfold Frontier
    rw [init]
    exact ⟨by simpa using sub, by simpa using spanEq, count⟩
  | @insert v s fresh ih =>
    obtain ⟨states, prior⟩ := ih
    obtain ⟨kept, _, final⟩ := (advance_frontier patterns weights fresh prior).2
    exact ⟨kept, final⟩

def readout : State J →ₗ[F₂] F₂ where
  toFun x := ∑ j, x j
  map_add' x y := Finset.sum_add_distrib
  map_smul' a x := by
    change (∑ j, a • x j) = a • ∑ j, x j
    rw [Finset.smul_sum]

theorem witness_iff (patterns : J → Pattern A) (weights : State J) (s : Finset A)
    {states : Finset (State J)} (coverage : Frontier patterns weights s states) :
    (∃ vector ∈ states, readout vector ≠ 0) ↔
      ∃ x : A → F₂, (∑ j, weights j * ∏ v ∈ s, mask (patterns j) v (x v)) ≠ 0 := by
  classical
  constructor
  · rintro ⟨vector, stored, odd⟩
    obtain ⟨x, rfl⟩ := coverage.1 stored
    exact ⟨x, odd⟩
  · rintro ⟨x, odd⟩
    by_contra! allZero
    have vanished : Submodule.span F₂ (states : Set (State J)) ≤ (readout (J := J)).ker :=
      Submodule.span_le.mpr fun _ hs => LinearMap.mem_ker.mpr (allZero _ hs)
    apply odd
    let u : State J := fun j => weights j * ∏ v ∈ s, mask (patterns j) v (x v)
    have member : u ∈ Submodule.span F₂ (vectors patterns weights s) := Submodule.subset_span ⟨x, rfl⟩
    rw [← coverage.2.1] at member
    exact LinearMap.mem_ker.mp (vanished member)

theorem mask_product (p : Pattern A) (s : Finset A)
    (pos : p.positive ⊆ s) (neg : p.negative ⊆ s) (x : A → F₂) :
    (∏ v ∈ s, mask p v (x v)) = patternValue x p := by
  simp only [mask, Finset.prod_mul_distrib, patternValue, BooleanSquarefree.term]
  congr 1
  · calc
      _ = ∏ v ∈ p.positive, if v ∈ p.positive then x v else 1 :=
        (Finset.prod_subset pos fun _ _ absent => ite_eq_right absent).symm
      _ = _ := Finset.prod_congr rfl fun _ h => ite_eq_left h
  · calc
      _ = ∏ v ∈ p.negative, if v ∈ p.negative then 1 - x v else 1 :=
        (Finset.prod_subset neg fun _ _ absent => ite_eq_right absent).symm
      _ = _ := Finset.prod_congr rfl fun _ h => ite_eq_left h

theorem grouped_witness_iff (patterns : J → Pattern A) (weights : State J) (s : Finset A)
    (covers : ∀ j, (patterns j).positive ⊆ s ∧ (patterns j).negative ⊆ s)
    {states : Finset (State J)} (frontier : Frontier patterns weights s states) :
    (∃ vector ∈ states, readout vector ≠ 0) ↔
      ∃ x : A → F₂, (∑ j, weights j * patternValue x (patterns j)) ≠ 0 := by
  rw [witness_iff patterns weights s frontier]
  simp_rw [fun (x : A → F₂) (j : J) =>
    mask_product (patterns j) s (covers j).1 (covers j).2 x]

end
end BooleanPatternSpan

#print axioms BooleanPatternSpan.advance_frontier
#print axioms BooleanPatternSpan.frontier_exists
#print axioms BooleanPatternSpan.grouped_witness_iff
