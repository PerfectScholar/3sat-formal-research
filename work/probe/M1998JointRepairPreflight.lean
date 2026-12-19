import ResidualCyclicWindowAffineDirectedCapacityBorrowedControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.JointReachabilityPreflight

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open GuardImplicationTable (Oracle)
open Shared (compatible)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def jointlyReachable (o : Oracle) (p q : Plan) : Bool :=
  p == q || [p.2.1,p.2.2].all fun m =>
    [q.2.1,q.2.2].all fun n =>
      !Shared.check o [dropped p,dropped q,m.1,n.1] || compatible o m.2 n.2

theorem on_model {f : CNF Nat} (thin : Binary f) {p q : Plan}
    (different : p ≠ q) (safe : jointlyReachable (GuardImplicationTable.build f) p q = true)
    {m n : Move} (left : m ∈ [p.2.1,p.2.2]) (right : n ∈ [q.2.1,q.2.2])
    {a : Nat → Bool} (body : f.eval a = true)
    (oldP : a (dropped p).1 = (dropped p).2) (oldQ : a (dropped q).1 = (dropped q).2)
    (proxyP : a m.1.1 = m.1.2) (proxyQ : a n.1.1 = n.1.2) :
    compatible (GuardImplicationTable.build f) m.2 n.2 = true := by
  have feasible : Shared.check (GuardImplicationTable.build f) [dropped p,dropped q,m.1,n.1] = true := by
    rw [Shared.pairwise_extend thin,viable_exact thin]
    refine ⟨a,body,?_⟩
    intro l used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> assumption
  have matrix := (Bool.or_eq_true_iff.mp safe).resolve_left fun h => different (beq_iff_eq.mp h)
  have test := List.all_eq_true.mp (List.all_eq_true.mp matrix m left) n right
  simpa only [feasible,Bool.not_true,Bool.false_or] using test

theorem covers_previous (o : Oracle) (p q : Plan) (checked : together o p q = true) :
    jointlyReachable o p q = true := by
  rcases (together_exact ..).mp checked with same | impossible | all
  · subst q
    simp [jointlyReachable]
  · apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply List.all_eq_true.mpr
    intro m hm
    apply List.all_eq_true.mpr
    intro n hn
    have infeasible : Shared.check o [dropped p,dropped q,m.1,n.1] = false := by
      apply Bool.eq_false_iff.mpr
      intro feasible
      have matrix := (Bool.and_eq_true_iff.mp feasible).2
      have old := List.all_eq_true.mp (List.all_eq_true.mp matrix (dropped p) (by simp))
        (dropped q) (by simp)
      simp [impossible] at old
    simp [infeasible]
  · exact Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun m hm =>
      List.all_eq_true.mpr fun n hn => Bool.or_eq_true_iff.mpr (Or.inr (all m hm n hn))))

def f : CNF Nat :=
  [Controls.ban 1 4,Controls.ban 6 1,Controls.ban 6 4,Controls.ban 6 0]

def pair : Plan × Plan :=
  ((([(0,true),(1,true),(2,true)],(0,true)),(((6,true),(1,true)),((7,true),(2,true)))),
    (([(3,true),(4,true),(5,true)],(3,true)),(((6,true),(4,true)),((7,true),(5,true)))))

theorem local_passes : [pair.1,pair.2].all (fun p =>
    [p.2.1,p.2.2].all (stable (GuardImplicationTable.build f) [target pair.1,target pair.2]
      (target p) (dropped p))) = true := by decide +kernel

theorem reachable_test_strict :
    together (GuardImplicationTable.build f) pair.1 pair.2 = false ∧
    jointlyReachable (GuardImplicationTable.build f) pair.1 pair.2 = true := by decide +kernel

#print axioms on_model
#print axioms covers_previous
#print axioms local_passes
#print axioms reachable_test_strict

def reopened : CNF Nat := f.filter fun r => r != Controls.ban 6 0

theorem actual_collision_still_blocked :
    Shared.check (GuardImplicationTable.build reopened) [(0,true),(3,true),(6,true),(6,true)] = true ∧
    jointlyReachable (GuardImplicationTable.build reopened) pair.1 pair.2 = false := by decide +kernel

#print axioms actual_collision_still_blocked

def witnessReduction (frame demands : CNF Nat) : Option (CNF Nat) :=
  let p := prepare frame demands
  let ps := plans p
  if ps.all (fun q => ps.all (jointlyReachable p.1 q)) then
    some (frame ++ clauses ps)
  else none

def leftSet : Clause Nat := [(8,true),(9,true),(10,true)]

def rightSet : Clause Nat := [(11,true),(12,true),(13,true)]

def crossed : CNF Nat :=
  f ++ ([8,9,10].flatMap fun x => [11,12,13].map (Controls.ban x))

def requested : CNF Nat := [[(6,true),(7,true)],target pair.1,target pair.2,leftSet,rightSet]

set_option compiler.extract_closed false in
@[noinline] def replayStrict : IO Unit := do
  let p := prepare crossed requested
  let ps := plans p
  let old := ps.all fun q => ps.all (together p.1 q)
  let revised := witnessReduction crossed requested
  let contradiction := revised.elim false fun out => (GuardImplicationTable.build out).1
  let accessible := revised.isSome
  IO.println s!"plans={ps.length} old_check={old} new_projection={accessible} new_conflict={contradiction}"
  unless ps.length == 4 && !old && accessible && contradiction do
    throw (IO.userError "unreachable-pair control did not distinguish the projections")

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.JointReachabilityPreflight

def main : IO Unit := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.JointReachabilityPreflight.replayStrict
