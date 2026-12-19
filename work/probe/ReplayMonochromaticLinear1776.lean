import ResidualMonochromaticLinearRecovery

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.Replay

open Cslib.Logic.PL Cslib.Complexity SemanticSupport SemanticPivotFactor

private def yes : CNF Nat := [[(0,true)]]
private def no : CNF Nat := [[(0,true)],[(0,false)]]

theorem controls :
    NeutralFlood.prepare 7 (HardImage.image yes) = HardImage.image yes ∧
    NeutralFlood.prepare 7 (HardImage.image no) = HardImage.image no ∧
    (recovered yes).Satisfiable ∧ ¬ (recovered no).Satisfiable := by
  refine ⟨fixed_below_eight _ (by decide),fixed_below_eight _ (by decide),
    (recovered_sat _).mpr ?_,fun model => ?_⟩
  · exact ⟨by simp [yes],fun _ => true,rfl⟩
  · obtain ⟨_,a,both⟩ := (recovered_sat _).mp model
    cases bit : a 0 <;> simp [no,CNF.eval_cons,Clause.eval_cons,Literal.eval,bit] at both

end CanonicalResidual.MonochromaticLinearPadding.Recovery.Replay
