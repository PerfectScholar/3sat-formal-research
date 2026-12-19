import ResidualScopeGuardFactorDecision
import ResidualScopeGuardHiddenNative

/-! The hidden conflict can be read from actual signed rows after permutation and renaming. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.Examples

open Cslib.Logic.PL
open GuardComponents (Query)

def word : GuardHidden.Word 3 := fun i => decide (i.val % 2 = 0)

def forbidPicks : CNF Nat :=
  (List.finRange 3).map fun (i : Fin 3) => [(GuardHidden.keyName i (word i),false)]

def changeName (v : Nat) : Nat := 17*v+39

def given (hidden : Bool) (pinned : Bool) : Query :=
  let f := GuardHidden.encoded (if hidden then some word else none)
  let body := f ++ if pinned then forbidPicks else []
  (CNF.relabel changeName body.reverse,(GuardHidden.scope 3).reverse.map changeName)

set_option maxHeartbeats 1700000 in
theorem hidden_compiles :
    (compile (given true false)).map (fun f => ((frame f).length,(rest f).map List.length)) = some (3,[3]) ∧
      attempt (given true false) = some true := by
  decide +kernel

set_option maxHeartbeats 1700000 in
theorem signs_change_pinned_answer :
    attempt (given false true) = some true ∧ attempt (given true true) = some false := by
  decide +kernel

set_option maxHeartbeats 1700000 in
theorem unsplit_declines : GuardKnockout.compile (given true false) = none := by
  decide +kernel

def separateWide : CNF Nat := [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)]]

theorem separate_wide_accepts : finish separateWide = none ∧ finishSeparable separateWide = some true := by
  decide +kernel

def globalConflict : CNF Nat :=
  [[(0,true)],[(0,false)],[(1,true),(2,true),(3,true)],[(1,false),(2,false),(3,false)]]

theorem local_refutation : finish globalConflict = none ∧ finishSeparable globalConflict = some false := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.Examples
