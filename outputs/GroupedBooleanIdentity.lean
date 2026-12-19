import GroupedBooleanSubstitution
import BooleanPatternSpan

/-! Detect a nonzero grouped Boolean polynomial without expanding it. -/

namespace GroupedBooleanIdentity

open AffinePivotDefect (F₂)
open BooleanSquarefree BooleanSignedPatterns GroupedBooleanSubstitution BooleanPatternSpan
open scoped BigOperators

noncomputable section

variable {A : Type} [DecidableEq A]

abbrev GroupIndex (groups : Groups A) := {p : Pattern A // p ∈ groups.support}

def indexedPatterns (groups : Groups A) : GroupIndex groups → Pattern A := Subtype.val

def indexedWeights (groups : Groups A) : State (GroupIndex groups) := fun j => groups j.val

theorem evaluation (groups : Groups A) (x : A → F₂) :
    value x (expandGroups groups) =
      ∑ j : GroupIndex groups, indexedWeights groups j * patternValue x (indexedPatterns groups j) := by
  change value x (∑ p ∈ groups.support, groups p • expand p) = _
  rw [map_sum]
  simp_rw [scaled_value, value_expand]
  rw [← Finset.sum_attach]
  rfl

theorem identity_iff (groups : Groups A) (labels : Finset A)
    (covers : ∀ p ∈ groups.support, p.positive ⊆ labels ∧ p.negative ⊆ labels)
    {states : Finset (State (GroupIndex groups))}
    (exactStates : Frontier (indexedPatterns groups) (indexedWeights groups) labels states) :
    expandGroups groups = 0 ↔ ∀ q ∈ states, readout q = 0 := by
  classical
  have hasWitness := grouped_witness_iff (indexedPatterns groups) (indexedWeights groups) labels
    (fun j => covers j.val j.property) exactStates
  constructor
  · intro zero q stored
    by_contra nonzero
    obtain ⟨x, hx⟩ := hasWitness.mp ⟨q, stored, nonzero⟩
    rw [← evaluation, zero, map_zero] at hx
    exact hx rfl
  · intro all
    apply eq_zero_of_values_zero
    intro x
    by_contra nonzero
    rw [evaluation] at nonzero
    obtain ⟨q, stored, hasValue⟩ := hasWitness.mpr ⟨x, nonzero⟩
    exact hasValue (all q stored)

theorem test_frontier_exists (groups : Groups A) (labels : Finset A)
    (covers : ∀ p ∈ groups.support, p.positive ⊆ labels ∧ p.negative ⊆ labels) :
    ∃ states : Finset (State (GroupIndex groups)),
      states.card ≤ groups.support.card ∧
        (expandGroups groups = 0 ↔ ∀ q ∈ states, readout q = 0) := by
  obtain ⟨states, valid⟩ :=
    frontier_exists (indexedPatterns groups) (indexedWeights groups) labels
  refine ⟨states, ?_, identity_iff groups labels covers valid⟩
  simpa [GroupIndex] using valid.2.2

end
end GroupedBooleanIdentity

#print axioms GroupedBooleanIdentity.test_frontier_exists
