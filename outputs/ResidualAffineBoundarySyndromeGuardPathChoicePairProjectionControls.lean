import ResidualAffineBoundarySyndromeGuardPathChoicePairProjectionNative
import ResidualAffineBoundarySyndromeGuardPathChoiceFusionControls

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoicePairProjection.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility (Board Model prepare)

set_option maxHeartbeats 12500000
set_option maxRecDepth 16800

private def takePair (s : Board) (i j : Nat) : Task :=
  (s,(s.1[i]?.getD (0,[]),s.1[j]?.getD (0,[])))

def rewired : CNF Nat := ChoiceFusion.Controls.resistantBinary ++ ChoiceFusion.Controls.wide

private def rewiredBoard : Board :=
  prepare (build ChoiceFusion.Controls.resistantBinary) (ChoiceFusion.singletonMenus ChoiceFusion.Controls.wide)

theorem rewired_earlier_attempts_decline :
    ChoiceFusion.attempt rewired = none ∧ PairCompatibility.Helly.fromBoard rewiredBoard = none := by
  decide +kernel

theorem rewired_projects_without_fusion :
    ((gate (takePair rewiredBoard 0 1)).map (fun out => out.1.length)) = some 2 := by
  decide +kernel

theorem rewired_raw_succeeds : attempt rewired = some true := by
  decide +kernel

theorem matched_sign_answers :
    attempt (ChoiceFusion.Controls.raw false) = some false ∧ attempt (ChoiceFusion.Controls.raw true) = some true := by
  decide +kernel

private def label (i c : Nat) : Nat := 16 + 3*i + c

private def rowsFive : CNF Nat :=
  (List.range 5).map fun i => [(label i 0,true),(label i 1,true),(label i 2,true)]

private def permute (i j x y z : Nat) : CNF Nat :=
  [[(label i 0,false),(label j x,false)],[(label i 1,false),(label j y,false)],
   [(label i 2,false),(label j z,false)]]

private def frameFive : CNF Nat :=
  permute 0 1 1 0 2 ++ permute 0 2 2 1 0 ++ permute 0 3 1 0 2 ++ permute 0 4 2 1 0 ++
    permute 1 2 0 1 2 ++ permute 1 3 2 1 0 ++ permute 1 4 1 0 2 ++
    permute 2 3 0 2 1 ++ permute 2 4 0 1 2 ++ permute 3 4 0 2 1

private def boardFive : Board := prepare (build frameFive) (ChoiceFusion.singletonMenus rowsFive)

theorem joint_helly_three_neighbors :
    let t := takePair boardFive 0 3
    (read t).2.2.length = 3 ∧ (read t).2.1.length = 6 ∧ witnessed t (read t) = true ∧
      (gate t).isSome = true := by
  decide +kernel

theorem three_neighbors_prior_limits :
    PairCompatibility.Helly.step boardFive = none ∧
      ChoiceFusion.step (build frameFive) (ChoiceFusion.singletonMenus rowsFive) = none := by
  decide +kernel

theorem three_neighbors_raw_succeeds : attempt (frameFive ++ rowsFive) = some true := by
  decide +kernel

private def noJointFrame : CNF Nat :=
  [[(0,false),(4,false)],[(0,false),(5,false)],[(1,false),(3,false)],
   [(1,false),(5,false)],[(2,false),(3,false)],[(2,false),(4,false)],
   [(0,false),(6,false)],[(1,false),(7,false)],[(2,false),(8,false)]]

private def noJointMenus :=
  ChoiceFusion.singletonMenus [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)],[(6,true)],[(7,true)],[(8,true)]]

private def badBoard := prepare (build noJointFrame) noJointMenus

private def badTask := takePair badBoard 0 1

theorem three_neighbors_guard_needed :
    (read badTask).2.2.length = 3 ∧ (read badTask).2.1.length = 3 ∧
      witnessed badTask (read badTask) = false ∧ gate badTask = none := by
  decide +kernel

theorem bypassing_guard_accepts_bad_projection :
    Model (project badTask (read badTask)) ∧ ¬ Model badBoard := by
  have start := PairCompatibility.prepare_unique (build noJointFrame) noJointMenus
  have unique : PairCompatibility.Unique (project badTask (read badTask)) := by
    intro u hu v hv eq
    exact start u (outside_spec.mp hu).1 v (outside_spec.mp hv).1 eq
  have yes : PairCompatibility.inspect (PairCompatibility.close (project badTask (read badTask))) = some true := by
    decide +kernel
  have no : PairCompatibility.inspect (PairCompatibility.close badBoard) = some false := by
    decide +kernel
  exact ⟨(PairCompatibility.close_exact unique).mp ((PairCompatibility.inspect_exact yes).mp rfl),
    fun old => Bool.false_ne_true ((PairCompatibility.inspect_exact no).mpr
      ((PairCompatibility.close_exact start).mpr old))⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoicePairProjection.Controls
