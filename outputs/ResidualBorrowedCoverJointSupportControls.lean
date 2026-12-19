import ResidualBorrowedCoverJointSupportSolver
import ResidualBorrowedCoverSupportedRekeyControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

def jointTrap : Rows :=
  [[(1,true),(2,true)],[(3,true),(4,true)],[(5,true),(6,true)],
   [(1,false),(3,false)],[(1,false),(4,false)],[(1,false),(5,false)],
   [(2,false),(3,false)],[(2,false),(4,false)]]

private theorem trap_fixed :
    cut (collisions jointTrap) (domains jointTrap).length (catalogue jointTrap) =
      catalogue jointTrap :=
  beq_iff_eq.mp (by decide +kernel)

private theorem trap_normalized : NeighborhoodCut.normalized jointTrap = catalogue jointTrap := by
  unfold NeighborhoodCut.normalized close
  rw [Function.iterate_fixed trap_fixed]

theorem trap_previous_entries_open :
    NeighborhoodCut.solveCut jointTrap = none ∧ solveRekey jointTrap = none ∧ solve jointTrap = none := by
  constructor
  · unfold NeighborhoodCut.solveCut
    rw [trap_normalized]
    decide +kernel
  constructor
  · unfold solveRekey
    rw [trap_normalized]
    decide +kernel
  · unfold solve
    rw [trap_normalized]
    decide +kernel

private def choiceFor (v : Nat) : Job :=
  ((catalogue jointTrap).find? (fun j => j.1 == v)).getD (0,[],[])

theorem compatible_pair_loses_joint_support :
    (choiceFor 2).1 = 2 ∧ (choiceFor 5).1 = 5 ∧
    blocked (collisions jointTrap) (choiceFor 2) (choiceFor 5) = false ∧
    coSupports (domains jointTrap).length (catalogue jointTrap) ((choiceFor 2).2,(choiceFor 5).2) = true ∧
    jointlySupports (collisions jointTrap) (domains jointTrap).length (catalogue jointTrap)
      (choiceFor 2) (choiceFor 5) = false := by decide +kernel

theorem trap_rejected :
    solveJoint jointTrap = some none ∧ ¬ jointTrap.Satisfiable := by
  have hit : solveJoint jointTrap = some none := by
    unfold solveJoint
    rw [trap_normalized]
    decide +kernel
  exact ⟨hit,solve_joint_unsat hit⟩

theorem genuine_joint_support_still_blocks :
    runJoint ((pathDenials,3),pathOptions) = none ∧
      pathDenials.eval (fun v => [4,5,6].contains v) = true :=
  ⟨by decide +kernel,compatible_path_endpoints_stay_open.2⟩

#print axioms trap_previous_entries_open
#print axioms compatible_pair_loses_joint_support
#print axioms trap_rejected
#print axioms genuine_joint_support_still_blocks

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport
