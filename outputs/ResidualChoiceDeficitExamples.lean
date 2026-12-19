import ResidualChoiceDeficitNative
import ResidualTransversalClassRelaxationExamples

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit

open ConflictTransversal.ClassRelaxation Cslib.Logic.PL

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem controls_same_deficit_opposite_answers :
    measure (labeled yesCNF) 2 = some 2 ∧ measure (labeled noCNF) 2 = some 2 ∧
      solve 2 (labeled yesCNF) = some true ∧ solve 2 (labeled noCNF) = some false := by
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem controls_decline_below_deficit :
    solve 1 (labeled yesCNF) = none ∧ solve 1 (labeled noCNF) = none := by
  decide +kernel

private def oneRequired : CNF Nat :=
  [[(0,true)],[(0,true)],[(1,true),(0,false)],[(1,true),(2,true)],[(1,false),(3,true)]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem uses_one_of_two_candidates :
    (pool (labeled oneRequired)).length = 2 ∧ measure (labeled oneRequired) 1 = some 1 ∧
      solve 1 (labeled oneRequired) = some true := by
  decide +kernel

private def noCandidate : CNF Nat := [[(0,true)],[(0,false)]]

theorem rejects_before_enumeration_when_pool_is_short :
    pool (labeled noCandidate) = [] ∧ measure (labeled noCandidate) 1 = some 1 ∧
      solve 1 (labeled noCandidate) = some false := by
  decide +kernel

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit
