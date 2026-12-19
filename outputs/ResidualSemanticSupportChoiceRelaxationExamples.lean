import ResidualSemanticSupportChoiceRelaxationNative
import ResidualSemanticSupportChoiceMatchingExamples

namespace CanonicalResidual.SemanticSupport.ChoiceRelaxation

open Cslib.Logic.PL ProjectionWidth

private def four := ChoiceHelly.tetraRows
private def table := ChoiceHelly.allDifferentCore.drop 1

private def answers (table rows : CNF Nat) : Option (Bool × Bool) :=
  (checked table rows).map fun p => (ChoiceMatching.decideMatch p.1,ChoiceMatching.decideMatch p.2)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem four_rows_use_the_relaxation :
    ChoiceMatching.attempt table four = none ∧ answers table four = some (false,true) ∧
      attempt table four = some true ∧ run table [] four = some false := by
  decide +kernel

private def fifth := ChoiceHelly.row 4
private def five := four ++ [fifth]
private def extended := table ++ (List.range 4).flatMap (fun i => ChoiceHelly.forbidColors i 4 false)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem five_rows_exhaust_both_branches :
    answers extended five = some (false,false) ∧ attempt extended five = some false := by
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem two_exceptions_decline :
    attempt (ChoiceHelly.allDifferentCore.drop 2) four = none := by decide +kernel

end CanonicalResidual.SemanticSupport.ChoiceRelaxation
