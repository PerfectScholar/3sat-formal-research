
import ConflictFanoutInput

namespace CanonicalResidual.Coverage.ConflictFanout

open Cslib.Logic.PL Cslib.Complexity SemanticSupport
open ConflictTransversal.ClassRelaxation
open ChoiceCapacity.HallCore ChoiceCapacity.Transversal ChoiceCapacity.Transversal.Deficit

theorem query_returns_iff (f : CNF Nat) (cap : Nat) :
    (∃ b, query cap f = some b) ↔
      let g := ChoiceLearning.prepareThree 1 f
      DirectRecognition.blockedBase g = true ∨ within (input g) cap = true := by
  let g := ChoiceLearning.prepareThree 1 f
  have shape := fixed_shape (ChoiceLearning.prepareThree_fixed 1 f)
  change (∃ b, query cap f = some b) ↔ DirectRecognition.blockedBase g = true ∨ _
  by_cases h : DirectRecognition.blockedBase g = true
  · simp [query,g,h]
  · simp only [query,← show g = ChoiceLearning.prepareThree 1 f from rfl,h,Bool.false_eq_true,ite_false,false_or]
    exact BicliqueRelay.core_returns_iff _ shape cap

theorem within_row_count (q : Input) : within q q.1.1.length = true := by
  apply (HallProbe.within_hall q _).mpr
  intro s
  have h : s.card ≤ q.1.1.length := by
    simpa [At] using Finset.card_le_univ s
  unfold gap
  omega

/-- The cap supplied here grows with the graph. This theorem gives total
coverage as a finite decision, with no fixed-cap complexity claim. -/
theorem total_at_row_count (f : CNF Nat) :
    ∃ b, query (input (ChoiceLearning.prepareThree 1 f)).1.1.length f = some b ∧
      (b = true ↔ f ∈ ThreeSAT) := by
  obtain ⟨b,hit⟩ := (query_returns_iff f _).mpr (.inr (within_row_count _))
  exact ⟨b,hit,query_sound hit⟩

end CanonicalResidual.Coverage.ConflictFanout

#print axioms CanonicalResidual.Coverage.ConflictFanout.total_at_row_count

