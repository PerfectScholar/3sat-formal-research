import ResidualBorrowedCoverResourcesSolver
import ResidualBorrowedCoverHornControls
import ResidualBorrowedCoverHornBoundary

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

private def crossDenials (xs ys : List Nat) : Rows :=
  xs.flatMap fun x => ys.map fun y => [(x,false),(y,false)]

def twoGroups : Rows :=
  Oriented.exclusiveGroup [1,2,3] ++ Oriented.exclusiveGroup [4,5,6]

def twoHopControl : Rows := twoGroups ++ crossDenials [1,2] [4,5]

theorem two_hop_matching_recovers :
    TwoSAT.solve (Orientation.checks twoHopControl) = false ∧ ready twoHopControl = true ∧
      (recoverResources twoHopControl [1,2,3,4,5,6]).isSome = true :=
  by decide +kernel

def blockedCapacity : Rows := twoGroups ++ crossDenials [1,2,3] [4,5,6]

theorem capacity_shortage : ¬ blockedCapacity.Satisfiable := by
  have good : ready blockedCapacity = true := by decide +kernel
  have fails : matchable blockedCapacity = false := by decide +kernel
  intro sat
  exact Bool.false_ne_true (fails.symm.trans ((matchable_exact good).mpr sat))

def nonClassConflict : Rows :=
  twoGroups ++ Oriented.exclusiveGroup [7,8,9] ++ [[(1,false),(4,false)],[(4,false),(7,false)]]

theorem non_class_conflict_rejected :
    ready nonClassConflict = false ∧ nonClassConflict.eval (fun v => v == 2 || v == 5 || v == 8) = true :=
  by decide +kernel

def globalResourceControl : Rows := Oriented.globalHornControl ++
  [[(11,true),(6,true),(8,true)],[(5,true),(6,true),(8,true)],[(7,true),(10,true),(13,true)],
    [(7,true),(3,true),(13,true)],[(10,true),(3,true),(13,true)]]

theorem resource_control_singles_fixed : BoundedElimination.next globalResourceControl = none := by decide +kernel

theorem resource_control_splits_fixed : Separated.nextSplit globalResourceControl = none := by decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_1 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 1 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_2 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 2 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_3 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 3 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_4 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 4 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_5 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 5 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_6 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 6 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_7 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 7 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_8 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 8 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_9 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 9 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_10 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 10 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_11 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 11 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_12 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 12 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_13 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalResourceControl 13 y = none := by
  decide +kernel

theorem resource_control_pairs_fixed : Pairs.nextPair globalResourceControl = none := by
  apply (Pairs.next_pair_none_exact _).mpr
  have known : ∀ v ∈ globalResourceControl.vars, v ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat) := by decide +kernel
  intro x hx y hy
  have bounds : 1 ≤ x ∧ x ≤ 13 := by
    have inside := known x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    omega
  obtain ⟨low,high⟩ := bounds
  interval_cases x <;> first
    | exact reject_1 y (known y hy)
    | exact reject_2 y (known y hy)
    | exact reject_3 y (known y hy)
    | exact reject_4 y (known y hy)
    | exact reject_5 y (known y hy)
    | exact reject_6 y (known y hy)
    | exact reject_7 y (known y hy)
    | exact reject_8 y (known y hy)
    | exact reject_9 y (known y hy)
    | exact reject_10 y (known y hy)
    | exact reject_11 y (known y hy)
    | exact reject_12 y (known y hy)
    | exact reject_13 y (known y hy)

theorem resource_control_cuts_fixed : Blocks.nextBatch globalResourceControl = none := by decide +kernel

theorem resource_control_graph_fixed : nextLinked globalResourceControl = none := by decide +kernel

theorem resource_control_choice_fixed : Choice.nextChoice globalResourceControl = none := by decide +kernel

theorem resource_control_horn_fixed : Oriented.nextHorn globalResourceControl = none := by decide +kernel

theorem resource_control_prior_fixed : Oriented.nextHornOrPrior globalResourceControl = none := by
  simp [Oriented.nextHornOrPrior,Choice.nextChoiceOrPrior,CoverGraph.nextLinkedOrPrior,
    Blocks.nextBatchOrPrior,Separated.nextExpanded,resource_control_singles_fixed,
    resource_control_splits_fixed,resource_control_pairs_fixed,resource_control_cuts_fixed,
    resource_control_graph_fixed,resource_control_choice_fixed,resource_control_horn_fixed]

theorem resource_control_progress :
    globalResourceControl.length = 33 ∧ (nextResource globalResourceControl).map List.length = some 20 :=
  by decide +kernel

theorem resource_control_decides : tryRaw 0 0 globalResourceControl = some true := by decide +kernel

#print axioms two_hop_matching_recovers
#print axioms capacity_shortage
#print axioms non_class_conflict_rejected
#print axioms resource_control_singles_fixed
#print axioms resource_control_splits_fixed
#print axioms resource_control_pairs_fixed
#print axioms resource_control_cuts_fixed
#print axioms resource_control_graph_fixed
#print axioms resource_control_choice_fixed
#print axioms resource_control_horn_fixed
#print axioms resource_control_prior_fixed
#print axioms resource_control_progress
#print axioms resource_control_decides

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources
