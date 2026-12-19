import ResidualScopeGuardWitnessCover
import ResidualScopeGuardThreeBlock
import ResidualPhaseChoiceLeaf

/-! Compare a connected cycle with substitutable witnesses and a matched control. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardWitnessCover.Examples

open Cslib.Logic.PL
open GuardComponents (Query)

def cyclic : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,true)],[(0,true),(1,false),(2,true)]]

def cyclicQuery : Query := GuardThreeBlock.query cyclic

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem cyclic_resolves :
    (GuardFactor.compile cyclicQuery).map (fun f => (GuardFactor.rest f).map List.length) = some [3,3,3] ∧
    GuardFactor.attempt cyclicQuery = none ∧ attempt cyclicQuery = some true := by
  decide +kernel

set_option maxHeartbeats 4300000 in
set_option maxRecDepth 10000 in
theorem cyclic_model_changes :
    cyclic.eval (fun v => v == 0) = true ∧
    (reduce cyclic).eval (fun v => v == 0) = false ∧
    ((reduce cyclic).map List.length).all (fun n => decide (n ≤ 2)) = true := by
  decide +kernel

set_option maxHeartbeats 4300000 in
set_option maxRecDepth 10000 in
theorem cyclic_leaf_declines : ProjectionWidth.ChoiceLeaf.attempt cyclic = none := by
  decide +kernel

def matched : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

def matchedQuery : Query := GuardThreeBlock.query matched

set_option maxHeartbeats 4300000 in
set_option maxRecDepth 10000 in
theorem matched_distinct_supports :
    (GuardFactor.compile matchedQuery).map (fun f => (GuardFactor.rest f).map List.length) = some [3,3] ∧
    GuardFactor.attempt matchedQuery = none ∧ attempt matchedQuery = none ∧
    (GuardFactor.rest (reduce matched)).map List.length = [3,3] := by
  decide +kernel

def bothSigns : CNF Nat :=
  [[(1,true),(3,true)],[(0,false),(2,true)],[(1,true),(2,false),(3,false)],
   [(0,true),(2,true),(3,false)],[(1,false),(2,true),(3,true)]]

private def bothSignsReduced : CNF Nat :=
  [[(1,true),(3,true)],[(0,false),(2,true)],[(1,true),(2,false)],
   [(0,true),(3,false)],[(2,true),(3,true)]]

set_option maxHeartbeats 4300000 in
set_option maxRecDepth 10000 in
private theorem bothSigns_reduction : reduce bothSigns = bothSignsReduced := by
  decide +kernel

theorem bothSigns_resolves :
    ((List.range 4).all (fun v => bothSigns.flatten.contains (v,true) &&
      bothSigns.flatten.contains (v,false))) = true ∧
    GuardFactor.finishSeparable bothSigns = none ∧
    GuardFactor.finishSeparable (reduce bothSigns) = some true ∧
    bothSigns.eval (fun v => v != 0) = true ∧
    (reduce bothSigns).eval (fun v => v != 0) = false := by
  rw [bothSigns_reduction]
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardWitnessCover.Examples
