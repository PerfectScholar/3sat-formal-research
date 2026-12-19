import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisSolver
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open Borrowed.Controls (ban localFrame localPlans localLeft localRight)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Controls (gate pair proxy restored crossed enforce gateRow leftDemand rightDemand
  positiveState reopened_model)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

def localContext : Cached.Position :=
  Cached.prepare (GuardImplicationTable.build restored,gate) [proxy,target pair.1,target pair.2]

def localSeeds : List Plan := [pair.1,pair.2]

def flips (i : Nat) : Bool := [0,1,3].contains i

theorem fixed_options_have_solution : (rules localContext localSeeds).Satisfiable :=
  ⟨flips,by decide +kernel⟩

def impossibleContext : Cached.Position :=
  Cached.prepare (GuardImplicationTable.build localFrame,gate)
    [[(6,true),(7,true)],localLeft,localRight]

def impossibleSeeds : List Plan := [localPlans.1,localPlans.2]

theorem fixed_options_can_conflict :
    chooseModel (rules impossibleContext impossibleSeeds) = none := by decide +kernel

abbrev controlDemands := Reachable.Controls.demands

def candidateFrame : CNF Nat :=
  (crossed.filter fun r => r != ban 6 0) ++ [ban 6 2,ban 6 5]

def candidateState : State :=
  (([gate] :: controlDemands).map Signed.equation,candidateFrame ++ (enforce controlDemands ++ [gateRow]))

theorem candidate_unsatisfiable : ¬ Satisfiable candidateState := by
  rintro ⟨a,affine,body⟩
  have leftUsed : Signed.equation leftDemand ∈ candidateState.1 :=
    List.mem_map_of_mem (f := Signed.equation) (by simp [controlDemands,Reachable.Controls.demands])
  have rightUsed : Signed.equation rightDemand ∈ candidateState.1 :=
    List.mem_map_of_mem (f := Signed.equation) (by simp [controlDemands,Reachable.Controls.demands])
  have selects {r : Clause Nat} (law : Signed.equation r ∈ candidateState.1) :
      ∃ l ∈ r, a l.1 = l.2 := by
    have ok := (Signed.equation_exact r a).mp (affine _ law)
    by_contra no
    have none : ∀ l ∈ r, l.eval a = false := by
      intro l owned
      apply Bool.eq_false_iff.mpr
      exact fun h => no ⟨l,owned,(Literal.eval_eq_true_iff ..).mp h⟩
    have vanish (d : Clause Nat) (none : ∀ l ∈ d,l.eval a = false) : (d.map (Literal.eval a)).sum = false := by
      induction d with
      | nil => rfl
      | cons l tail ih =>
        change l.eval a + (tail.map (Literal.eval a)).sum = false
        rw [none l List.mem_cons_self,ih (fun m hm => none m (List.mem_cons_of_mem _ hm))]
        rfl
    exact Bool.false_ne_true ((vanish r none).symm.trans ok)
  obtain ⟨l,hl,onL⟩ := selects leftUsed
  obtain ⟨r,hr,onR⟩ := selects rightUsed
  have hl' : l.1 ∈ [8,9,10] ∧ l.2 = true := by
    simp only [leftDemand,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> decide
  have hr' : r.1 ∈ [11,12,13] ∧ r.2 = true := by
    simp only [rightDemand,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  have raw : ban l.1 r.1 ∈ crossed := by
    unfold crossed
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨l.1,hl'.1,List.mem_map_of_mem (f := ban l.1) hr'.1⟩)
  have different : (ban l.1 r.1 != ban 6 0) = true := by
    apply bne_iff_ne.mpr
    intro eq
    have a : l.1 = 6 := by
      simpa [ban] using congrArg (fun row : Clause Nat => (row.getD 0 (0,false)).1) eq
    simp [a] at hl'
  have used : ban l.1 r.1 ∈ candidateState.2 := by
    change ban l.1 r.1 ∈
      ((crossed.filter fun row => row != ban 6 0) ++ [ban 6 2,ban 6 5]) ++ (enforce controlDemands ++ [gateRow])
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨raw,different⟩))
  have yes := (CNF.eval_eq_true_iff ..).mp body _ used
  rw [hl'.2] at onL
  rw [hr'.2] at onR
  simp [ban,Clause.eval_cons,Literal.eval,onL,onR] at yes

#print axioms fixed_options_have_solution
#print axioms fixed_options_can_conflict
#print axioms candidate_unsatisfiable

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Controls
