import ResidualBorrowedCoverMandatoryRegionsSolver
import ResidualBorrowedCoverPairProjectionsControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection.Mandatory

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 0

def cascade : Rows :=
  Oriented.exclusiveGroup [1] ++ Oriented.exclusiveGroup [2,3] ++
  Oriented.exclusiveGroup [4,5] ++ Oriented.exclusiveGroup [6,8] ++ Oriented.exclusiveGroup [7,9] ++
  [[(1,false),(2,false)],[(1,false),(4,false)],[(5,false),(6,false)],[(5,false),(7,false)]]

def named (ms : Marks) (v : Nat) : Bool := ms.any fun m => m.1.1 == v

def cascadeAfter (n : Nat) : Marks :=
  (push (collisions cascade) (prepared cascade).2)^[n] (prepared cascade).1

theorem two_round_cascade :
    named (cascadeAfter 0) 4 = true ∧ named (cascadeAfter 0) 7 = true ∧
    named (cascadeAfter 1) 4 = false ∧ named (cascadeAfter 1) 7 = true ∧
    named (cascadeAfter 2) 7 = false ∧ ((solveMandatory cascade).getD none).isSome = true := by decide +kernel

theorem hall_mandatory_solved :
    ((solveMandatory hall).getD none).isSome = true ∧ ∃ b ∈ (prepared hall).2,¬ MajorityClosed b := by
  exact ⟨by decide +kernel,hall_breaks_majority⟩

def fork : Rows :=
  Oriented.exclusiveGroup [1,2] ++ Oriented.exclusiveGroup [3,4] ++
  Oriented.exclusiveGroup [5,6] ++ Oriented.exclusiveGroup [7,8] ++
  [[(1,false),(3,false)],[(2,false),(5,false)],[(1,false),(7,false)],[(2,false),(7,false)]]

theorem incomparable_choices_escape :
    required (prepared fork).2 (prepared fork).1 = [] ∧ solveMandatory fork = none ∧
      fork.eval (fun v => [1,4,6,8].contains v) = true := by decide +kernel

#print axioms two_round_cascade
#print axioms hall_mandatory_solved
#print axioms incomparable_choices_escape

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection.Mandatory
