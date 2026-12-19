import ResidualScopeGuardUnitEntry
import ResidualScopeGuardComponentExamples

/-! Shared exterior variables may be eliminated before enumerating group patterns. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardUnits.Examples

open Cslib.Logic.PL
open GuardComponents (Query)

def unitGuard (x a : Nat) : CNF Nat :=
  [[(x,true),(a,true),(6,true)],[(x,true),(a,true),(6,false)]]

def sharedFormula : CNF Nat :=
  [[(3,false),(4,false)]] ++ unitGuard 0 3 ++ unitGuard 1 4 ++ unitGuard 2 5

def yesQuery : Query := (sharedFormula,[0,1,2])

def noQuery : Query := (sharedFormula ++ [[(0,false)],[(1,false)]],[0,1,2])

set_option maxHeartbeats 1200000 in
theorem three_linked_groups_sat :
    GuardComponents.run yesQuery = none ∧
      ((rewrite yesQuery).bind GuardGroups.finishBinary) = some true := by
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem three_linked_groups_unsat :
    GuardComponents.run noQuery = none ∧
      ((rewrite noQuery).bind GuardGroups.finishBinary) = some false := by
  decide +kernel

theorem retains_previous_pair :
    rewrite GuardComponents.Examples.pairQuery = none ∧
      run GuardComponents.Examples.pairQuery = some true := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardUnits.Examples
