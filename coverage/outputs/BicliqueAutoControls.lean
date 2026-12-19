
import BicliqueAuto
import DirectCoverageRunner

namespace CanonicalResidual.Coverage.BicliqueAuto

open Cslib.Logic.PL Cslib.Complexity
open SemanticSupport ProjectionWidth ChoiceCapacity.Transversal.Deficit
open ConflictTransversal.ClassRelaxation

def combined (cap : Nat) (f : CNF Nat) : Option Bool :=
  let g := ChoiceLearning.prepareThree 1 f
  (DirectRecognition.solve cap g).orElse (fun _ => solve cap g)

theorem combined_sound {cap : Nat} {f : CNF Nat} {b : Bool} (hit : combined cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  let g := ChoiceLearning.prepareThree 1 f
  cases h : DirectRecognition.solve cap g with
  | none =>
    have result : solve cap g = some b := by
      simpa [combined,g,h] using hit
    exact (sound result).trans (ChoiceLearning.prepareThree_exact 1 f)
  | some a =>
    have result : a = b := by simpa [combined,g,h] using hit
    subst b
    exact (DirectRecognition.sound h).trans (ChoiceLearning.prepareThree_exact 1 f)

theorem k33_three_lanes : (propose (keys K33.formula)).length = 3 := by decide +native

theorem k33_emitted_rows : (make K33.formula).map List.length = some 39 := by decide +native

private theorem within_high :
    (make K33.formula).map (fun g => within (labeled g) 3) = some true := by decide +native

private theorem within_low :
    (make K33.formula).map (fun g => within (labeled g) 2) = some false := by decide +native

private theorem k33_sat : K33.formula.Satisfiable := by
  refine ⟨fun v => if v < 9 then v % 3 == 0 else v % 3 == 1,?_⟩
  decide +kernel

theorem k33_at_cap : normalizedSolve 3 K33.formula = some true := by
  rw [normalizedSolve,K33.normalized_id]
  have h := within_high
  cases e : make K33.formula with
  | none => simp [e] at h
  | some g =>
    have wa : within (labeled g) 3 = true := by simpa [e] using h
    obtain ⟨b,bHit⟩ := (returns_iff 3 K33.formula).mpr ⟨g,e,wa⟩
    have yes := (sound bHit).mpr k33_sat
    simpa [yes] using bHit

theorem k33_below_cap : normalizedSolve 2 K33.formula = none := by
  rw [normalizedSolve,K33.normalized_id]
  cases e : solve 2 K33.formula with
  | none => rfl
  | some b =>
    obtain ⟨g,hit,high⟩ := (returns_iff 2 K33.formula).mp ⟨b,e⟩
    have low := within_low
    simp [hit, high] at low

def brokenPath : CNF Nat := [[(0,false),(1,false)],[(1,false),(2,false)],[(2,false),(3,false)]]

theorem rejects_missing_corner : (make brokenPath).isNone = true := by decide +kernel


private theorem k33_base_clear : DirectRecognition.blockedBase K33.formula = false := by
  obtain ⟨a,yes⟩ := k33_sat
  have live : (BinaryAffine.binaryCore K33.formula).Satisfiable :=
    ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mp hr).1⟩
  cases h : DirectRecognition.blockedBase K33.formula
  · rfl
  · exact (((DirectRecognition.base_blocked_iff K33.formula).mp h) live).elim

theorem k33_uses_fallback (cap : Nat) : combined cap K33.formula = normalizedSolve cap K33.formula := by
  have declined : DirectRecognition.solve cap K33.formula = none := by
    simp [DirectRecognition.solve,k33_base_clear,DirectRecognition.k33_direct_declined]
  simp [combined,normalizedSolve,K33.normalized_id,declined]

theorem k33_combined_answer : combined 3 K33.formula = some true := by
  rw [k33_uses_fallback,k33_at_cap]

end CanonicalResidual.Coverage.BicliqueAuto

#print axioms CanonicalResidual.Coverage.BicliqueAuto.combined_sound
#print axioms CanonicalResidual.Coverage.BicliqueAuto.k33_at_cap

