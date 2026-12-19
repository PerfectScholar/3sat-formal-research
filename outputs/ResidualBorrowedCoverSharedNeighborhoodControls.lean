import ResidualBorrowedCoverSharedNeighborhoodSolver
import ResidualBorrowedCoverMandatoryRegionsControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

theorem prior_fork_shared :
    PairProjection.Mandatory.solveMandatory PairProjection.Mandatory.fork = none ∧
      ((solveShared PairProjection.Mandatory.fork).getD none).isSome = true :=
  ⟨PairProjection.Mandatory.incomparable_choices_escape.2.1, by decide +kernel⟩

private def mkJob (v row : Nat) : Job := (v,rowKey row,rowKey v)

private def board : List Job :=
  [mkJob 1 0,mkJob 2 0,mkJob 3 1,mkJob 4 1,mkJob 5 2,mkJob 6 2,mkJob 7 3]

private def conflicts : Rows :=
  [[(1,false),(3,false)],[(2,false),(3,false)],[(1,false),(5,false)],[(7,false),(5,false)]]

private def firstPass := push conflicts 4 board

private def secondPass := push conflicts 4 firstPass

theorem profiles_merge_after_first_pass :
    (neighbors conflicts board (mkJob 1 0) == [mkJob 3 1,mkJob 5 2]) = true ∧
    (neighbors conflicts board (mkJob 2 0) == [mkJob 3 1]) = true ∧
    firstPass.contains (mkJob 5 2) = false ∧ firstPass.contains (mkJob 3 1) = true ∧
    (neighbors conflicts firstPass (mkJob 1 0) == neighbors conflicts firstPass (mkJob 2 0)) = true ∧
    secondPass.contains (mkJob 3 1) = false ∧
    reaches 4 (quiet conflicts (settle conflicts 4 board)) = true := by decide +kernel

def escape : Rows :=
  Oriented.exclusiveGroup [1,2] ++ Oriented.exclusiveGroup [5,7] ++
  Oriented.exclusiveGroup [6,8] ++ Oriented.exclusiveGroup [3,4] ++
  [[(1,false),(5,false)],[(2,false),(6,false)],[(1,false),(3,false)],[(2,false),(4,false)]]

theorem distinct_conflicts_escape :
    escape.all legalRow = true ∧ solveShared escape = none ∧
      escape.eval (fun v => [1,7,6,4].contains v) = true := by decide +kernel

#print axioms prior_fork_shared
#print axioms profiles_merge_after_first_pass
#print axioms distinct_conflicts_escape

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood
