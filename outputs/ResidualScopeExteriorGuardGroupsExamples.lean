import ResidualScopeExteriorGuardGroupsSAT

/-! Two binary guards and one unit can force a row without opposite unit guards. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardGroups.Examples

open Cslib.Logic.PL

def positive : Clause Nat := [(0,true)]
def negative : Clause Nat := [(0,false)]

def mixed (sign : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],[(0,true),(1,sign)]]

def exampleQuery (sign : Bool) : Query := (mixed sign ++ [negative],[0])

theorem guards_example : guards (exampleQuery false) positive =
    [[(1,true),(2,true)],[(1,true),(2,false)],[(1,false)]] := by decide +kernel

theorem promotion_exact_example : reduce (exampleQuery false) = [positive,negative] := by decide +kernel

theorem avoids_promotion_on_the_sat_guard : forced (exampleQuery true) positive = false := by decide +kernel

theorem wide_guard_control : forced ([[(0,true),(1,true),(2,true),(3,true)]],[0]) positive = false := by decide +kernel

theorem bipolar_example : (Polarity.bipolar (exampleQuery false).1 (exampleQuery false).2).length = 2 ∧
    (Polarity.bipolar (reduce (exampleQuery false)) (exampleQuery false).2).length = 0 := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem budget_one : ConflictComponents.check 1 (exampleQuery false) = none ∧
    run 1 (exampleQuery false) = some false := by decide +kernel

theorem singleton_scan_refutes : trySAT (exampleQuery false).1 = some false := by decide +kernel

theorem singleton_scan_accepts : trySAT (mixed false) = some true := by decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardGroups.Examples
