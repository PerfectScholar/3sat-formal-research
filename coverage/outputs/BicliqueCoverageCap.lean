
import BicliqueRelayForest
import ResidualChoiceHallInducedNative

namespace CanonicalResidual.Coverage.BicliqueRelay

open Cslib.Logic.PL Cslib.Complexity
open ConflictTransversal.ClassRelaxation
open ChoiceCapacity.HallCore ChoiceCapacity.Transversal ChoiceCapacity.Transversal.Deficit SemanticSupport

theorem measure_returns_iff (q : Input) (cap : Nat) :
    (∃ d, Deficit.measure q cap = some d) ↔ within q cap = true := by
  constructor
  · rintro ⟨d,hit⟩
    unfold Deficit.measure at hit
    have h : d < cap+1 := List.mem_range.mp (List.mem_of_find?_eq_some hit)
    have atD : within q d = true := List.find?_some (p := within q) hit
    rw [HallProbe.within_hall] at atD ⊢
    intro s
    have upper := atD s
    omega
  · intro hit
    unfold Deficit.measure
    cases e : (List.range (cap+1)).find? (within q) with
    | some d => exact ⟨d,rfl⟩
    | none =>
      exact ((List.find?_eq_none.mp e) cap (List.mem_range.mpr (Nat.lt_succ_self _)) hit).elim

theorem core_returns_iff (q : Input) (shape : Shape q) (cap : Nat) :
    (∃ b, HallProbe.Induced.solveTrim cap q = some b) ↔ within q cap = true := by
  rw [← measure_returns_iff]
  simp only [HallProbe.Induced.solveTrim_same shape,← HallProbe.solve_same shape,HallProbe.solve]
  cases Deficit.measure q cap <;> simp

/-- Exact coverage at a supplied cap for the certified relay class of #366 outputs. -/
theorem normalized_returns_iff {f : CNF Nat} (p : Block (ChoiceLearning.prepareThree 1 f))
    (leftIn : p.left ≠ []) (rightIn : p.right ≠ [])
    (positive : ∀ v ∈ p.left ++ p.right, (v,true) ∈ p.keep.flatten)
    (cap : Nat) :
    (∃ b, HallProbe.Induced.solveTrim cap p.input = some b) ↔
      ∀ s, gap (keptContracted p) s ≤ (cap : Int) :=
  (core_returns_iff p.input p.shape cap).trans (within_from_kept p leftIn rightIn positive cap)

theorem normalized_returns_correctly {f : CNF Nat} (p : Block (ChoiceLearning.prepareThree 1 f))
    (leftIn : p.left ≠ []) (rightIn : p.right ≠ [])
    (positive : ∀ v ∈ p.left ++ p.right, (v,true) ∈ p.keep.flatten) (cap : Nat)
    (bound : ∀ s, gap (keptContracted p) s ≤ (cap : Int)) :
    ∃ b, HallProbe.Induced.solveTrim cap p.input = some b ∧ (b = true ↔ f ∈ ThreeSAT) := by
  obtain ⟨b,h⟩ := (normalized_returns_iff p leftIn rightIn positive cap).mpr bound
  exact ⟨b,h,p.normalized_core_sound h⟩

end CanonicalResidual.Coverage.BicliqueRelay

#print axioms CanonicalResidual.Coverage.BicliqueRelay.normalized_returns_iff
#print axioms CanonicalResidual.Coverage.BicliqueRelay.normalized_returns_correctly

