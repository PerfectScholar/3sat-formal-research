import ResidualBorrowedCoverHornSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented

open Cslib.Logic.PL Cslib.Complexity CanonicalResidual.PhaseJoin.Cofactor.HornBlock

set_option maxRecDepth 18000
set_option maxHeartbeats 2300000

def mixedSelector : Rows := [[(0,true)],[(1,true),(2,true),(3,true)],[(1,false),(2,false)]]

theorem mixed_selector_witness :
    binaryReady mixedSelector.unitPropagate = false ∧
    (recover mixedSelector [0,1,2,3]).isNone = true ∧
    (recoverOriented mixedSelector [0,1,2,3]).isSome = true := by
  decide +kernel

def exclusiveThree : Rows :=
  [[(1,true),(2,true),(3,true)],[(1,false),(2,false)],[(1,false),(3,false)],[(2,false),(3,false)]]

theorem exclusive_three_obstruction :
    exclusiveThree.eval (fun v => v == 1) = true ∧
      TwoSAT.solve (Orientation.checks exclusiveThree.unitPropagate) = false ∧
      recoverOriented exclusiveThree [1,2,3] = none := by decide +kernel

def globalHornControl : Rows :=
  [[(1,true),(9,true)],
    [(1,false),(2,true),(12,true)],
    [(1,true),(8,true),(4,true)],
    [(1,true),(13,true),(4,true)],
    [(11,true),(8,true)],
    [(11,false),(2,true),(12,true)],
    [(11,true),(9,true),(4,true)],
    [(5,true),(8,true)],
    [(5,false),(2,true),(12,true)],
    [(5,true),(9,true),(4,true)],
    [(6,true),(8,true)],
    [(6,false),(2,true),(12,true)],
    [(6,true),(9,true),(4,true)],
    [(7,true),(13,true)],
    [(7,false),(2,true),(12,true)],
    [(7,true),(9,true),(4,true)],
    [(10,true),(13,true)],
    [(10,false),(2,true),(12,true)],
    [(10,true),(9,true),(4,true)],
    [(3,true),(13,true)],
    [(3,false),(2,true),(12,true)],
    [(3,true),(9,true),(4,true)],
    [(11,true),(5,true),(8,true)],
    [(2,true),(8,false),(4,false)],
    [(2,false),(4,true),(9,true)],
    [(13,true),(12,false),(4,false)],
    [(9,false),(12,true),(8,true)],
    [(2,true),(12,false),(13,false)]]

theorem global_single_fixed : BoundedElimination.next globalHornControl = none := by decide +kernel

theorem global_split_fixed : Separated.nextSplit globalHornControl = none := by decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_1 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 1 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_2 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 2 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_3 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 3 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_4 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 4 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_5 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 5 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_6 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 6 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_7 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 7 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_8 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 8 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_9 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 9 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_10 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 10 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_11 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 11 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_12 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 12 y = none := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem reject_13 : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat), attemptPair globalHornControl 13 y = none := by
  decide +kernel

theorem global_pair_fixed : Pairs.nextPair globalHornControl = none := by
  apply (Pairs.next_pair_none_exact _).mpr
  have known : ∀ v ∈ globalHornControl.vars, v ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat) := by decide +kernel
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

theorem global_cuts_fixed : Blocks.nextBatch globalHornControl = none := by decide +kernel

theorem global_graph_fixed : nextLinked globalHornControl = none := by decide +kernel

theorem global_choice_fixed : Choice.nextChoice globalHornControl = none := by decide +kernel

theorem global_prior_fixed : Choice.nextChoiceOrPrior globalHornControl = none := by
  simp [Choice.nextChoiceOrPrior,CoverGraph.nextLinkedOrPrior,Blocks.nextBatchOrPrior,
    Separated.nextExpanded,global_single_fixed,global_split_fixed,global_pair_fixed,
    global_cuts_fixed,global_graph_fixed,global_choice_fixed]

theorem global_horn_progress :
    globalHornControl.length = 28 ∧ (nextHorn globalHornControl).isSome = true := by decide +kernel

theorem global_horn_decides : tryRaw 0 0 globalHornControl = some true := by decide +kernel

#print axioms mixed_selector_witness
#print axioms exclusive_three_obstruction
#print axioms global_single_fixed
#print axioms global_split_fixed
#print axioms global_pair_fixed
#print axioms global_cuts_fixed
#print axioms global_graph_fixed
#print axioms global_choice_fixed
#print axioms global_prior_fixed
#print axioms global_horn_progress
#print axioms global_horn_decides

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented
