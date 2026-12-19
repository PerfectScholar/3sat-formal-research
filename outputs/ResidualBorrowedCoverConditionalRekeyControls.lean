import ResidualBorrowedCoverConditionalRekeySolver
import ResidualBorrowedCoverJointSupportControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

def fourRows : Rows :=
  [[(1,true),(2,true)],[(3,true),(4,true)],[(5,true),(6,true)],[(7,true),(8,true)],
   [(1,false),(3,false)],[(1,false),(6,false)],[(2,false),(3,false)],[(2,false),(4,false)],
   [(4,false),(5,false)],[(4,false),(8,false)]]

private theorem fourRows_fixed :
    cut (collisions fourRows) (domains fourRows).length (catalogue fourRows) = catalogue fourRows :=
  beq_iff_eq.mp (by decide +kernel)

private theorem fourRows_normalized : NeighborhoodCut.normalized fourRows = catalogue fourRows := by
  unfold NeighborhoodCut.normalized close
  rw [Function.iterate_fixed fourRows_fixed]

private def twoOptions (v : Nat) : Job :=
  ((catalogue fourRows).find? (fun j => j.1 == v)).getD (0,[],[])

private abbrev localTable := collisions fourRows
private abbrev live := catalogue fourRows
private abbrev count := (domains fourRows).length

theorem four_rows_branch_refuted :
    (twoOptions 5).1 = 5 ∧ (twoOptions 8).1 = 8 ∧
    jointlySupports localTable count live (twoOptions 5) (twoOptions 8) = true ∧
    runJoint ((localTable,count),conditioned localTable live (twoOptions 5) (twoOptions 8)) = some none :=
  by decide +kernel

theorem four_rows_previous_open : solveJoint fourRows = none := by
  unfold solveJoint
  rw [fourRows_normalized]
  decide +kernel

theorem four_rows_conditional_rejects :
    solveConditional fourRows = some none ∧ ¬ fourRows.Satisfiable := by
  have hit : solveConditional fourRows = some none := by
    unfold solveConditional
    rw [fourRows_normalized]
    decide +kernel
  exact ⟨hit,solve_conditional_unsat hit⟩

private def atPath (v : Nat) : Job :=
  (pathOptions.find? (fun j => j.1 == v)).getD (0,[],[])

theorem genuinely_feasible_branch_stays_open :
    ((runJoint ((pathDenials,3),conditioned pathDenials pathOptions (atPath 1) (atPath 3))).getD none).isSome = true ∧
      runConditional ((pathDenials,3),pathOptions) = none := by decide +kernel

#print axioms four_rows_branch_refuted
#print axioms four_rows_previous_open
#print axioms four_rows_conditional_rejects
#print axioms genuinely_feasible_branch_stays_open

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional
