import ResidualImplicationPairRepairEntry
import ReplayPrivateLinkCoreRepair1594

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.BatchRepair.Controls

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope.SharedBinaryProbeClosure
open Witness.Repair (plan initial covered repaired)
open Witness.Repair.Batch
open Recovered.Repair.Controls (stalled)

set_option maxRecDepth 8500
set_option maxHeartbeats 2200000

private abbrev pairAdvance := Witness.Repair.Batch.advance
private abbrev before := initial stalled []
private def first : Clause Nat := [(0,false),(1,false),(2,false)]

theorem picked_pair : pick (plan stalled []) before first = some ((0,false),(3,false)) := by
  decide +kernel

theorem pair_repairs_control :
    Witness.Repair.step (plan stalled []) before = before ∧
    (covered stalled before).length = 9 ∧
    stalled.eval (pairAdvance (plan stalled []) before).contains = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem one_extra_suffices {f : CNF Nat} (nonempty : f ≠ [])
    (frozen : Witness.Repair.step (plan f []) (initial f []) = initial f [])
    (solved : f.eval (pairAdvance (plan f []) (initial f [])).contains = true) : checkPair f [] = true := by
  have base : repaired f [] = initial f [] := Function.iterate_fixed frozen f.length
  have final : f.eval (finishRepairs f []).contains = true := by
    unfold finishRepairs extraRounds
    rw [base]
    cases count : f.length with
    | zero => exact (nonempty (List.length_eq_zero_iff.mp count)).elim
    | succ n =>
      rw [Function.iterate_succ_apply,solved_stays (p := []) solved]
      exact solved
  have live : TwoSAT.solve ([] : CNF Nat) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨fun r h => False.elim (List.not_mem_nil h),⟨fun _ => true,rfl⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨live,final⟩

private theorem stalled_linear : HornPair.LinearThree stalled := by unfold HornPair.LinearThree; decide +kernel

attribute [local irreducible] Witness.Repair.Batch.checkPair Witness.Repair.Batch.probePair in
theorem entry_repairs_control : runPair stalled = some true := by
  have passed : checkPair stalled [] = true :=
    one_extra_suffices (by decide +kernel) pair_repairs_control.1 pair_repairs_control.2.2
  have probe : probePair stalled [] [] = true := by
    rw [probePair,Witness.prepared_empty_of_linear stalled_linear]
    exact passed
  simp only [runPair,probe,ite_true]

private def hardFirst : Clause Nat := [(0,false),(10,false),(20,false)]

private def arm (i : Nat) : CNF Nat :=
  let x := 10*i
  [[(x,true),(x+1,false),(x+2,false)],
    [(x+1,true),(x+3,false),(x+4,false)],
    [(x+2,true),(x+5,false),(x+6,false)]] ++
    [x+3,x+4,x+5,x+6].map fun v => [(v,true),(40,true),(50+v,true)]

def needsThird : CNF Nat := hardFirst :: (List.range 3).flatMap arm

private abbrev blocked := initial needsThird []

theorem two_pins_still_stop :
    Witness.Repair.step (plan needsThird []) blocked = blocked ∧
    pick (plan needsThird []) blocked hardFirst = none ∧
    pairAdvance (plan needsThird []) blocked = blocked ∧
    needsThird.eval blocked.contains = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem three_pins_restore :
    needsThird.eval (reviseAll (PinSummary.ExteriorScope.GuardImplicationTable.build [])
      [(0,false),(1,false),(3,false)] blocked.contains) = true := by
  decide +kernel

theorem two_pin_check_declines : checkPair needsThird [] = false := by
  obtain ⟨single,_,fixed,missed⟩ := two_pins_still_stop
  have base : repaired needsThird [] = blocked := Function.iterate_fixed single needsThird.length
  have last : finishRepairs needsThird [] = blocked := by
    rw [finishRepairs,extraRounds,base,Function.iterate_fixed fixed]
  have off : needsThird.eval (finishRepairs needsThird []).contains = false := last.symm ▸ missed
  simp only [checkPair,off,Bool.and_false]

#eval
  (pick (plan stalled []) before first, (covered stalled before).length,
   (covered stalled (pairAdvance (plan stalled []) before)).length,
   pick (plan needsThird []) blocked hardFirst, (covered needsThird blocked).length,
   (covered needsThird (pairAdvance (plan needsThird []) blocked)).length)

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.BatchRepair.Controls
