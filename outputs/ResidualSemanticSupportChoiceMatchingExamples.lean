import ResidualSemanticSupportChoiceMatchingNative
import ResidualSemanticSupportChoiceLearningExamples
import ResidualPhaseChoiceHellyFixture

namespace CanonicalResidual.SemanticSupport.ChoiceMatching

open Cslib.Logic.PL ProjectionWidth

private def four := ChoiceHelly.tetraRows
private def allDifferent := ChoiceHelly.allDifferentCore
private def oneRelaxation := allDifferent.drop 1

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem four_rows_three_classes_refute :
    PinnedChoices.run allDifferent [] four = none ∧ ChoiceMatching.attempt allDifferent four = some false ∧
    PinnedMatching.run allDifferent [] four = some true ∧
    (ChoiceMatching.checked allDifferent four).any (fun rows => decide ((palette rows).length = 3 ∧ rows.length = 4)) = true := by
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem three_rows_can_match : ChoiceMatching.attempt allDifferent (four.take 3) = some true := by
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem one_compatible_pair_blocks_the_certificate :
    ChoiceMatching.attempt oneRelaxation four = none ∧ CNF.Satisfiable (oneRelaxation ++ four) := by
  refine ⟨by decide +kernel,?_⟩
  exact ⟨fun v => v == 0 || v == 3 || v == 7 || v == 11,by decide +kernel⟩

end CanonicalResidual.SemanticSupport.ChoiceMatching
