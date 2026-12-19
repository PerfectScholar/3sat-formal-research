import ResidualLocalClauseRepairNative

namespace CanonicalResidual.LocalClauseRepair.Tests

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn

set_option maxRecDepth 8500
set_option maxHeartbeats 2200000

def target : Clause Nat := [(0,true),(1,true),(2,true)]

private def shared : CNF Nat :=
  [[(0,false),(1,true)],[(1,false),(0,true)],[(0,false),(3,true)]]

def switching : CNF Nat := shared ++ [[(2,false),(3,false)]]

def escape : CNF Nat := shared ++ [[(2,false),(3,true)]]

private def guardedEscape : CNF Nat := [(3,true)] :: escape

theorem opposite_local_verdicts :
    accepts (switching,target) = true ∧ accepts (escape,target) = false :=
  ⟨by decide +kernel,by decide +kernel⟩

private def boundary (b : Bool) (v : Nat) : Bool := (v == 3) && b

theorem no_fixed_repair_for_both_exteriors :
    ¬ ∃ p ∈ phases target,
      (switching.restrictList p).eval (boundary false) = true ∧
      (switching.restrictList p).eval (boundary true) = true := by
  have exhaustive : (phases target).all (fun p =>
      !((switching.restrictList p).eval (boundary false) && (switching.restrictList p).eval (boundary true))) =
      true := by decide +kernel
  rintro ⟨p,found,left,right⟩
  have no := List.all_eq_true.mp exhaustive p found
  simp [left,right] at no

theorem switched_deletion :
    step (target :: switching) = switching ∧
      saturate (target :: switching) = switching := by
  have first : step (target :: switching) = switching := by decide +kernel
  have fixed : step switching = switching := by decide +kernel
  constructor
  · exact first
  · change step^[4+1] (target :: switching) = switching
    rw [Function.iterate_succ_apply,first,Function.iterate_fixed fixed]

theorem escape_unchanged : step (target :: escape) = target :: escape := by
  decide +kernel

theorem exterior_guard_unlocks_deletion :
    repairProfiles (guardedEscape,target) = repairProfiles (escape,target) ∧
      accepts (guardedEscape,target) = true ∧ step (target :: guardedEscape) = guardedEscape :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

private def matchingSource : CNF Nat :=
  [target,[(0,true),(1,true),(3,true)],[(0,true),(2,true),(3,false)]]

private def matchingBoard : CNF Nat := Matching.board matchingSource

private def matchingTarget : Clause Nat := target.map Matching.choice

theorem matching_frontier_deletion :
    PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn.run matchingBoard = none ∧
    step matchingBoard = without matchingBoard matchingTarget ∧ (step matchingBoard).length = 6 := by
  have shape : matchingSource.IsExactThreeDistinct :=
    (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)
  have stuck := Matching.fixed_point_undecided (Matching.shape_board shape (by decide +kernel))
  have removed : step matchingBoard = without matchingBoard matchingTarget := by decide +kernel
  exact ⟨stuck,removed,by rw [removed]; decide +kernel⟩

#eval
  (accepts (switching,target),accepts (escape,target),
   (repairProfiles (switching,target)).length,(repairProfiles (escape,target)).length,
   (saturate (target :: switching)).length,(saturate (target :: escape)).length,
   accepts (guardedEscape,target),(step (target :: guardedEscape)).length,
   matchingBoard.length,(step matchingBoard).length)

end CanonicalResidual.LocalClauseRepair.Tests
