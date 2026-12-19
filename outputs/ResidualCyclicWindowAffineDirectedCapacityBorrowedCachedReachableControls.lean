import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSolver
import ResidualCyclicWindowAffineDirectedCapacityBorrowedControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open Borrowed.Controls (ban)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def gate : Lit := (14,true)

def hiddenConflict : CNF Nat :=
  [ban 1 4,ban 6 1,ban 6 4,ban 6 0]

def restored : CNF Nat := hiddenConflict.filter fun r => r != ban 6 0

def pair : Plan × Plan :=
  ((([(0,true),(1,true),(2,true)],(0,true)),(((6,true),(1,true)),((7,true),(2,true)))),
    (([(3,true),(4,true),(5,true)],(3,true)),(((6,true),(4,true)),((7,true),(5,true)))))

theorem guard_accepts_unreachable_pair :
    Cached.together (GuardImplicationTable.build hiddenConflict,gate) pair.1 pair.2 = false ∧
      together (GuardImplicationTable.build hiddenConflict,gate) pair.1 pair.2 = true := by
  decide +kernel

theorem guard_refuses_reachable_pair :
    Shared.check (GuardImplicationTable.build restored) (antecedents gate pair.1 pair.2 pair.1.2.1 pair.2.2.1) = true ∧
      together (GuardImplicationTable.build restored,gate) pair.1 pair.2 = false := by
  decide +kernel

def proxy : Clause Nat := [(6,true),(7,true)]

def leftDemand : Clause Nat := [(8,true),(9,true),(10,true)]

def rightDemand : Clause Nat := [(11,true),(12,true),(13,true)]

def crossed : CNF Nat :=
  hiddenConflict ++ ([8,9,10].flatMap fun x => [11,12,13].map (ban x))

def demands : CNF Nat := [proxy,target pair.1,target pair.2,leftDemand,rightDemand]

def within (xs : List Nat) : CNF Nat :=
  xs.flatMap fun x => (xs.filter (fun y => x < y)).map (ban x)

def enforce (rs : CNF Nat) : CNF Nat :=
  rs.flatMap fun r => within (r.map Prod.fst)

def gateRow : Clause Nat := [gate,gate.negate]

def closedState : State :=
  (([gate] :: demands).map Signed.equation,crossed ++ enforce demands ++ [ban 6 5,gateRow])

def localDemands : CNF Nat := [proxy,target pair.1,target pair.2]

def positiveState : State :=
  (([gate] :: localDemands).map Signed.equation,restored ++ enforce localDemands ++ [gateRow])

def positiveModel (x : Nat) : Bool := [0,3,6,14].contains x

theorem reopened_model : Satisfiable positiveState :=
  ⟨positiveModel,(AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel⟩

theorem closed_crossed : ¬ Satisfiable closedState := by
  rintro ⟨a,affine,body⟩
  have leftUsed : Signed.equation leftDemand ∈ closedState.1 :=
    List.mem_map_of_mem (f := Signed.equation) (by simp [demands])
  have rightUsed : Signed.equation rightDemand ∈ closedState.1 :=
    List.mem_map_of_mem (f := Signed.equation) (by simp [demands])
  have selects {r : Clause Nat} (law : Signed.equation r ∈ closedState.1) :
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
  have crossedMem : ban l.1 r.1 ∈ crossed := by
    unfold crossed
    exact List.mem_append_right hiddenConflict
      (List.mem_flatMap.mpr ⟨l.1,hl'.1,List.mem_map_of_mem (f := ban l.1) hr'.1⟩)
  have used : ban l.1 r.1 ∈ closedState.2 := by
    change ban l.1 r.1 ∈ crossed ++ (enforce demands ++ [ban 6 5,gateRow])
    exact List.mem_append_left _ crossedMem
  have yes := (CNF.eval_eq_true_iff ..).mp body _ used
  rw [hl'.2] at onL
  rw [hr'.2] at onR
  simp [ban,Clause.eval_cons,Literal.eval,onL,onR] at yes

#print axioms guard_accepts_unreachable_pair
#print axioms guard_refuses_reachable_pair
#print axioms closed_crossed
#print axioms reopened_model

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Controls
