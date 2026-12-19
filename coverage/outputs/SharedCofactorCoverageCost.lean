import SharedCofactorCoverageGain
import DirectRecognitionNative

namespace CanonicalResidual.Coverage.SharedCofactorFold.CoverageGain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SemanticSupport
open ThreeGroupsOneException (Formula)

private abbrev O := encOption encBool

theorem old_poly : ComputableInPolyTime old encCNF O :=
  DirectRecognition.normalizedSolve_poly cap

/-- One machine and one polynomial in source bit length, including unsuccessful
fold searches, compaction, both normalizations, and the unchanged cap-zero core. -/
theorem improved_poly : ComputableInPolyTime improved encCNF O := by
  have cmp := Compaction.run_poly.comp (ChoiceLearning.prepareThree_poly 1)
  apply (optionElimWithInput
    (body := fun (_ : Formula) (g : Formula) => DirectRecognition.normalizedSolve cap g)
    cmp (const none) ((DirectRecognition.normalizedSolve_poly cap).comp (snd encCNF encCNF))).of_enc_eq
  intro f
  simp only [improved, Function.comp_apply]
  cases Compaction.run (ChoiceLearning.prepareThree 1 f) <;> rfl

theorem comparison_poly :
    ComputableInPolyTime (fun f => (old f, improved f)) encCNF (encPair O O) :=
  old_poly.prod improved_poly

theorem certified_coverage_gain :
    ComputableInPolyTime improved encCNF O ∧
    (∃ (f : Formula) (b : Bool), ChoiceLearning.Fixed 1 f ∧
      ChoiceRelaxation.solve 1 f = none ∧ old f = none ∧
      improved f = some b ∧ (b = true ↔ f ∈ ThreeSAT)) :=
  ⟨improved_poly, exists_coverage_gain⟩

end CanonicalResidual.Coverage.SharedCofactorFold.CoverageGain

#print axioms CanonicalResidual.Coverage.SharedCofactorFold.CoverageGain.improved_poly

