import ResidualUnitBankAdaptiveSharedGateMajorityPocketWidthGuardSchedule
import ResidualUnitBankAdaptiveSharedGateMajorityPocketRepairConflictControls

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Controls

open Cslib.Logic.PL Cslib.Complexity
open MajorityPocket (pocket)
open Conflict.Controls (choice)
open TwoTerminal (Names)

set_option maxHeartbeats 550000
set_option maxRecDepth 2800

abbrev firstChoice := (choice,Conflict.released choice)

theorem choice_guard : guards firstChoice = [[(2,false),(3,false)]] := by decide +kernel

theorem choice_accepted : ∃ s,pick firstChoice = some s ∧ feasible s = true := by
  have executed : (pick firstChoice).isSome = true := by decide +kernel
  cases hit : pick firstChoice with
  | none => simp [hit] at executed
  | some s => exact ⟨s,rfl,(pick_result hit).2⟩

def source : CNF Nat :=
  [[(0,true),(1,true),(5,true)],[(0,false),(2,true),(5,true)],[(1,false),(3,true),(5,false)],
   [(1,false),(2,true),(3,true)],[(2,false),(4,true),(0,false)],[(2,false),(4,true),(5,true)],
   [(3,false),(4,true),(0,false)],[(3,false),(4,true),(5,true)]]

abbrev area := pocket ((source,5),0)
abbrev original := prepare source area

theorem raw_conflict : conflict original = [(2,true),(3,true)] := by decide +kernel

theorem previous_stops : Conflict.check source area = false := by decide +kernel

theorem raw_choice_accepted : Schedule.check source area = true := by decide +kernel

theorem contracts_source : Schedule.contract source = [] := by
  have listed : area ∈ Schedule.areas source := Schedule.pocket_listed (root := 5) (seed := 0)
    (by decide +kernel) (by decide +kernel) raw_choice_accepted
  have all : ∀ c ∈ source,TwoTerminal.touches area c = true := by decide +kernel
  change source.filter (fun c => !TwoTerminal.touches (Schedule.areas source).flatten c) = []
  apply List.filter_eq_nil_iff.mpr
  intro c hc
  obtain ⟨l,hl,inside⟩ := (TwoTerminal.touches_iff area c).mp (all c hc)
  have gone : l.1 ∈ (Schedule.areas source).flatten := List.mem_flatten.mpr ⟨area,listed,inside⟩
  have yes := (TwoTerminal.touches_iff (Schedule.areas source).flatten c).mpr ⟨l,hl,gone⟩
  simp [yes]

def bothRequired : Query :=
  (([[(0,true)],[(1,true)],[(0,false),(2,true)],[(1,false),(3,true)],[(1,false),(2,true),(3,true)]],
     [],[0,1]),[2,3])

theorem forced_both_frame_sat : (frame bothRequired).Satisfiable :=
  ⟨fun _ => true,by decide +kernel⟩

private theorem forced_both_joint_unsat : ¬ (joint bothRequired).Satisfiable := by
  have width : ∀ c ∈ joint bothRequired,c.length ≤ 2 := by decide +kernel
  have rejected : TwoSAT.solve (joint bothRequired) = false := by decide +kernel
  exact fun model => Bool.false_ne_true (rejected.symm.trans ((TwoSAT.solve_eq_true_iff _).mpr ⟨width,model⟩))

theorem forced_both_no_binary_thaw (a : Nat → Bool) (works : (frame bothRequired).eval a = true) :
    ¬ (∀ c ∈ trim (realize bothRequired.1 bothRequired.2 a),c.length ≤ 2) := by
  intro width
  have small : ∀ c ∈ frame bothRequired,c.length ≤ 3 := by decide +kernel
  have keep : (CrossDenials.smallRows (frame bothRequired)).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp works c (List.mem_filter.mp hc).1
  exact forced_both_joint_unsat ⟨a,(joint_exact small a).mpr ⟨keep,width⟩⟩

def openTernary : Query := (([[(0,true),(2,true),(3,true)]],[],[0]),[2,3])

theorem joint_still_needs_validation :
    (joint openTernary).eval (fun _ => false) = true ∧ (frame openTernary).eval (fun _ => false) = false := by
  decide +kernel

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Controls
