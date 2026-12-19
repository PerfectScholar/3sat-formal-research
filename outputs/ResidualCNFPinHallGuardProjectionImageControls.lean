import ResidualCNFPinHallGuardProjectionImageNative
import ResidualScopeGuardWitnessPropagationPrivateSplitExamples

namespace CanonicalResidual.CNFPinHall.CofactorKeys.GuardProjectionImage.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation
open PrivateSplit.Examples (allEight oneSignFlip all_eight_unsat one_sign_flip_sat)

set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

private def projected (f : CNF Nat) : Option (CNF Nat) := GuardFactor.compile (encodeImage f)

private def shape (f : CNF Nat) : Nat × Bool :=
  (f.length,f.all fun r => r.length == 3)

private def readout :=
  ((projected allEight).map shape,(projected oneSignFlip).map shape,
    runFactored (encodeImage allEight),runFactored (encodeImage oneSignFlip))

#guard readout == (some (8,true),some (8,true),none,none)
#eval readout

theorem matched_opposite_truth :
    ¬ (encodeImage allEight).1.Satisfiable ∧ (encodeImage oneSignFlip).1.Satisfiable :=
  ⟨fun h => all_eight_unsat ((PrivateSplit.encode_sat _).mp h),
    (PrivateSplit.encode_sat _).mpr one_sign_flip_sat⟩

theorem matched_compiled_opposite_truth :
    ∃ left right,
      projected allEight = some left ∧ projected oneSignFlip = some right ∧
      ¬ left.Satisfiable ∧ right.Satisfiable := by
  obtain ⟨a,left⟩ := compiler_accepts allEight
  obtain ⟨b,right⟩ := compiler_accepts oneSignFlip
  rw [trim_image] at left right
  exact ⟨a,b,left,right,fun h => matched_opposite_truth.1 ((GuardFactor.compile_sat left).mp h),
    (GuardFactor.compile_sat right).mpr matched_opposite_truth.2⟩

theorem one_row_is_decided :
    runFactored (encodeImage [[(0,true),(1,true),(2,true)]]) = some true := by
  unfold runFactored
  rw [trim_image]
  decide +kernel

#print axioms matched_opposite_truth
#print axioms matched_compiled_opposite_truth
#print axioms one_row_is_decided

end CanonicalResidual.CNFPinHall.CofactorKeys.GuardProjectionImage.Controls
