import ResidualScopeGuardKnockoutEntry
import ResidualScopeGuardOrderNative

/-! A signed circuit survives reordering and two overlapping conflicts share their mandatory keys. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardKnockout.Examples

open Cslib.Logic.PL
open GuardComponents (Query)

def reordered : Query := ((GuardOrder.encode true 0).reverse,(GuardOrder.scope 0).reverse)

theorem reordered_cycle :
    GuardOrder.recognize reordered = none ∧
      (compile reordered).map (fun f => f.map List.length) = some [4] ∧ attempt reordered = some true := by
  decide +kernel

def linked : CNF Nat :=
  [[(0,true),(4,true)],[(1,true),(4,false),(5,true)],[(2,true),(5,false)],[(3,true),(5,false)]]

def overlapping : Query := (linked,[0,1,2,3])

set_option maxHeartbeats 1200000 in
theorem overlapping_conflicts :
    GuardComparable.run overlapping = none ∧
      (compile overlapping).map (fun f => f.map List.length) = some [3,3] ∧ attempt overlapping = some true := by
  decide +kernel

theorem three_conflicts_decline :
    compile (linked ++ [[(6,true),(5,false)]],[0,1,2,3,6]) = none := by
  decide +kernel

theorem opposing_inner_units :
    attempt ([[(0,true)],[(0,false)]],[0]) = some false := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardKnockout.Examples
