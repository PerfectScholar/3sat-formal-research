import ResidualCyclicWindowAffineDirectedCapacityBorrowedSolver
import ResidualAffineDemandGroundingBarrier

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared (compatible)

set_option maxRecDepth 18000
set_option maxHeartbeats 5700000

abbrev closedCore : State := AffineHallDemands.DemandGrounding.Barrier.source

def ban (x y : Nat) : Clause Nat := [(x,false),(y,false)]

def cutSpoke : CNF Nat := [ban 15 30,ban 16 31,ban 17 32]

def openedCore : State := (closedCore.1,closedCore.2.filter fun r => !(cutSpoke.contains r))

def openedModel (x : Nat) : Bool := [2,3,7,9,13,17,18,22,24,28,32].contains x

theorem closed_core_impossible : ¬ Satisfiable closedCore :=
  AffineHallDemands.DemandGrounding.Barrier.mixed_unsatisfiable

theorem opened_core_witness : Satisfiable openedCore :=
  ⟨openedModel,(AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel⟩

def localFrame : CNF Nat :=
  [ban 1 4,ban 1 5,ban 2 4,ban 2 5,ban 6 1,ban 6 2,ban 6 4,ban 6 5,
    ban 7 1,ban 7 2,ban 7 4,ban 7 5]

def localLeft : Clause Nat := [(0,true),(1,true),(2,true)]

def localRight : Clause Nat := [(3,true),(4,true),(5,true)]

def localPlans : Plan × Plan :=
  (((localLeft,(0,true)),(((6,true),(1,true)),((7,true),(1,true)))),
    ((localRight,(3,true)),(((6,true),(4,true)),((7,true),(4,true)))))

theorem local_copies_individually_pass :
    [localPlans.1,localPlans.2].all (fun q =>
      [q.2.1,q.2.2].all (stable (GuardImplicationTable.build localFrame)
        [localLeft,localRight] (target q) (dropped q))) = true := by
  decide +kernel

theorem local_copies_collide :
    together (GuardImplicationTable.build localFrame) localPlans.1 localPlans.2 = false := by
  decide +kernel

theorem local_projection_loses_model :
    (localFrame ++ [localLeft,localRight,[(6,true),(7,true)]]).Satisfiable ∧
    ¬ (localFrame ++ clauses [localPlans.1,localPlans.2]).Satisfiable := by
  refine ⟨⟨fun v => [0,3,6].contains v,by decide +kernel⟩,?_⟩
  let f := localFrame ++ clauses [localPlans.1,localPlans.2]
  have short : f.all AffineBinaryAbsorption.binary = true := by decide +kernel
  have narrow : ∀ r ∈ f,r.length ≤ 2 := fun r used => of_decide_eq_true (List.all_eq_true.mp short r used)
  exact (GuardImplicationTable.conflict_exact narrow).mp (by decide +kernel)

#print axioms closed_core_impossible
#print axioms opened_core_witness
#print axioms local_copies_individually_pass
#print axioms local_copies_collide
#print axioms local_projection_loses_model

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Controls
