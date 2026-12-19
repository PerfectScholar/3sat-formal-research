import TernarySelectorWitnesses
import ImplicationAffineHull

/-! A full original affine basis can miss all witnesses for a particular coactivation. -/

namespace TernaryWitnessLower

open AffinePivotDefect (F₂)
open TernarySelectorHull TernarySelectorWitnesses

abbrev Originals := Bits (Fin 2)

/-- The two rows are x ∨ y ∨ ¬y and ¬x ∨ y ∨ ¬y. -/
def exampleLits : Literals (Fin 2) Bool := fun row slot =>
  literalMap (if slot = 0 then (0, row) else (1, decide (slot = 1)))

private def rowOf (x : Originals) : Bool := decide (x 0 = 1)

private def slotOf (x : Originals) : Fin 3 := if x 1 = 1 then 1 else 2

theorem always_valid (x : Originals) : x ∈ original exampleLits := by
  exact (show ∀ (y : Originals) (c : Bool), ∃ i, exampleLits c i y = 1 by decide) x

private theorem selected (x : Originals) :
    (0 : Fin 3) ≠ slotOf x ∧ exampleLits (rowOf x) (slotOf x) x = 1 ∧
      exampleLits (rowOf x) 0 x = 1 := by
  exact (show ∀ y : Originals, (0 : Fin 3) ≠ slotOf y ∧ exampleLits (rowOf y) (slotOf y) y = 1 ∧
    exampleLits (rowOf y) 0 y = 1 by decide) x

private theorem unique_pair (x y : Originals) (j : Fin 3) :
    j ≠ slotOf x → exampleLits (rowOf x) (slotOf x) y = 1 →
      exampleLits (rowOf x) j y = 1 → y = x := by
  exact (show ∀ (a b : Originals) (k : Fin 3),
    k ≠ slotOf a → exampleLits (rowOf a) (slotOf a) b = 1 →
      exampleLits (rowOf a) k b = 1 → b = a by decide) x y j

theorem missing_is_useful (sample : Set Originals) (x : Originals) (missing : x ∉ sample) :
    Query exampleLits sample x := by
  have select := selected x
  refine ⟨always_valid x, Or.inr ⟨rowOf x, slotOf x, 0, ?_, select.1, select.2.1, select.2.2⟩⟩
  intro y inSample j different yesI yesJ
  exact missing (unique_pair x y j different yesI yesJ ▸ inSample)

theorem every_assignment_required (sample : Set Originals)
    (complete : hull exampleLits sample = affineSpan F₂ (lifted exampleLits)) :
    ∀ x : Originals, x ∈ sample := by
  classical
  have valid : sample ⊆ original exampleLits := fun x _ => always_valid x
  rw [← hull_original] at complete
  have noQuery := (complete_iff exampleLits valid).mp complete
  exact fun x => by by_contra missing; exact noQuery x (missing_is_useful sample x missing)

theorem four_witnesses_required (points : List Originals)
    (complete : hull exampleLits (sampleSet points) = affineSpan F₂ (lifted exampleLits)) :
    4 ≤ points.length := by
  classical
  have all := every_assignment_required (sampleSet points) complete
  have cover : (Finset.univ : Finset Originals) ⊆ points.toFinset :=
    fun x _ => List.mem_toFinset.mpr (all x)
  have count : (Finset.univ : Finset Originals).card = 4 := by
    simp [Originals, Bits, F₂, ZMod.card]
  have under := (Finset.card_le_card cover).trans points.toFinset_card_le
  rwa [count] at under

def basisSample : List Originals := [0, Pi.single 0 1, Pi.single 1 1]

theorem full_rank_with_missing_coactivation :
    affineSpan F₂ (sampleSet basisSample) = ⊤ ∧
      hull exampleLits (sampleSet basisSample) ≠ affineSpan F₂ (lifted exampleLits) := by
  constructor
  · apply ImplicationAffineHull.span_top_of_toggles _ ⟨0, by simp [sampleSet, basisSample]⟩
    intro i
    refine ⟨0, by simp [sampleSet, basisSample], Pi.single i 1, ?_, sub_zero _⟩
    fin_cases i <;> simp [sampleSet, basisSample]
  · intro complete
    have count := four_witnesses_required basisSample complete
    simp [basisSample] at count

end TernaryWitnessLower

#print axioms TernaryWitnessLower.four_witnesses_required
#print axioms TernaryWitnessLower.full_rank_with_missing_coactivation
