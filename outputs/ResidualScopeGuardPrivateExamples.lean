import ResidualScopeGuardPrivate
import ResidualScopeGuardComponentExamples

/-! Each local guard has a genuine binary part on private names. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardPrivate.Examples

open Cslib.Logic.PL
open GuardComponents (Query)

def privateGuard (x a t w : Nat) : CNF Nat :=
  [[(x,true),(a,true),(t,true)],[(x,true),(a,true),(t,false)],[(x,true),(t,true),(w,true)]]

def linked : CNF Nat :=
  [[(3,false),(4,false)],[(4,true),(5,true)]] ++
    privateGuard 0 3 6 7 ++ privateGuard 1 4 8 9 ++ privateGuard 2 5 10 11

def positive : Query := (linked,[0,1,2])

def negative : Query := (linked ++ [[(0,false)],[(1,false)]],[0,1,2])

set_option maxHeartbeats 1800000 in
theorem eliminates_private_names :
    (compress positive).distinctVars.all (fun v => decide (v < 6)) = true := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem links_beyond_raw_units :
    GuardUnits.run positive = none ∧ after positive = some true := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem conflicts_beyond_raw_units :
    GuardUnits.run negative = none ∧ after negative = some false := by
  decide +kernel

theorem still_declines_ternary_projection :
    run GuardComponents.Examples.tripleQuery = none := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardPrivate.Examples
