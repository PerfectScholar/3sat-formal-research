import ResidualSemanticSupportChoiceLearningNative
import ResidualSemanticSupportPairLearningExamples
import ResidualPhaseChoiceHellyFixture

namespace CanonicalResidual.SemanticSupport.ChoiceLearning

open Cslib.Logic.PL ProjectionWidth

private def threeRows : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],[(0,true),(2,false),(3,false)]]

private def learned : Clause Nat := [(0,true),(1,true)]

set_option maxHeartbeats 2000000 in
theorem refutes_three_row_pins :
    PinnedChoices.trim (context threeRows).1 [(0,false),(1,false)] (context threeRows).2 =
      [[(2,true)],[(3,true)],[(2,false),(3,false)]] ∧
    PinnedChoices.run (context threeRows).1 [(0,false),(1,false)] (context threeRows).2 = some true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem consistent_pin_control :
    PinnedChoices.run (context threeRows).1 [(0,true)] (context threeRows).2 = some false := by
  decide +kernel

theorem learns_beyond_pairs : PairLearning.advance 1 threeRows = threeRows ∧
    learned ∉ PairLearning.fresh threeRows ∧ learned ∈ fresh threeRows ∧ learned ∈ advance 1 threeRows := by
  have previous : PairLearning.advance 1 threeRows = threeRows ∧ PairLearning.fresh threeRows = [] :=
    PairLearning.three_row_obstruction
  have near : learned ⊆ BinaryAffine.boundary threeRows := by decide +kernel
  have novel : BinaryAffine.blocked (context threeRows).1 (learned.map Unate.flip) = false := by decide +kernel
  have found : learned ∈ fresh threeRows := fresh_spec.mpr ⟨by decide,near,novel,refutes_three_row_pins.2⟩
  exact ⟨previous.1,by simp [previous.2],found,by simpa [advance,previous.1] using
    (List.mem_append_right threeRows found)⟩

set_option maxHeartbeats 2000000 in
theorem four_domain_control :
    PinnedChoices.run ChoiceHelly.allDifferentCore [] ChoiceHelly.tetraRows = none := by decide +kernel

end CanonicalResidual.SemanticSupport.ChoiceLearning
