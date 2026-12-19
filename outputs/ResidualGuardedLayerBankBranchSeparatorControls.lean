import ResidualGuardedLayerBankBranchSeparatorNative
import ResidualGuardedLayerBankBranchSeparatorCost
import ResidualGuardedLayerBankBranchComponentFamily

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Separator.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 4500000

def fixture (allows : Bool) : Query :=
  let start := Family.family 2
  (start.1 ++ [[(99,true),(2,allows)],[(99,false),(2,true)],[(99,true),(5,true)],[(99,false),(5,true)]],start.2)

def pinned (allows : Bool) : Query :=
  let q := fixture allows
  ([(99,false)]::q.1,q.2)

theorem same_supports : (source (fixture false)).map (List.map Prod.fst) =
    (source (fixture true)).map (List.map Prod.fst) := rfl

theorem previous_declines (allows : Bool) : Components.solve 1 (fixture allows) = none := by
  cases allows <;> decide +kernel

theorem after_separator (allows : Bool) :
    (Components.groups (normalize (fixture allows))).length = 1 ∧
    (prepare (normalize (fixture allows),99)).2.length = 2 := by
  cases allows <;> decide +kernel

theorem phase_pair (allows : Bool) :
    inspect 1 (normalize (fixture allows),99) = (some allows,some true) := by
  cases allows <;> decide +kernel

theorem calls (allows : Bool) :
    (schedule (normalize (fixture allows),99)).length = if allows then 2 else 3 := by
  cases allows <;> decide +kernel

theorem blocked_phase (allows : Bool) :
    inspect 1 (normalize (pinned allows),99) = (some allows,some false) ∧
    (schedule (normalize (pinned allows),99)).length = 2 := by
  cases allows <;> decide +kernel

theorem automatic (allows : Bool) : checked 1 (source (pinned allows),pinned allows) = some allows := by
  let q := normalize (pinned allows)
  have named : 99 ∈ candidates q := by cases allows <;> decide +kernel
  have ready : probe 1 (q,99) = some allows := by
    have seen := (blocked_phase allows).1
    unfold probe
    rw [show inspect 1 (q,99) = (some allows,some false) from seen]
    cases allows <;> decide +kernel
  have answer := used_probe named ready
  simpa only [checked,beq_self_eq_true,ite_true,solve,q] using answer

theorem raw_answers (allows : Bool) : (source (pinned allows)).Satisfiable ↔ allows = true :=
  (checked_exact (automatic allows)).symm

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Separator.Controls
