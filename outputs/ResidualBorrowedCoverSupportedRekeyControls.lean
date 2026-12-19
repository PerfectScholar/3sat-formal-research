import ResidualBorrowedCoverSupportedRekeySolver
import ResidualBorrowedCoverRekeyedComponentsControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

def forcedCycle : Rows :=
  [[(1,true),(2,true)],[(3,true),(4,true)],[(5,true),(6,true)],
    [(1,false),(3,false)],[(2,false),(5,false)],[(4,false),(6,false)],
    [(1,false),(4,false)],[(3,false),(6,false)]]

private theorem cycle_fixed :
    cut (collisions forcedCycle) (domains forcedCycle).length (catalogue forcedCycle) =
      catalogue forcedCycle :=
  beq_iff_eq.mp (by decide +kernel)

private theorem cycle_normalized : NeighborhoodCut.normalized forcedCycle = catalogue forcedCycle := by
  unfold NeighborhoodCut.normalized close
  rw [Function.iterate_fixed cycle_fixed]

theorem cycle_old_entries_open :
    NeighborhoodCut.solveCut forcedCycle = none ∧ solveRekey forcedCycle = none := by
  constructor
  · unfold NeighborhoodCut.solveCut
    rw [cycle_normalized]
    decide +kernel
  · unfold solveRekey
    rw [cycle_normalized]
    decide +kernel

theorem cycle_rejected :
    solve forcedCycle = some none ∧ ¬ forcedCycle.Satisfiable := by
  have hit : solve forcedCycle = some none := by
    unfold solve
    rw [cycle_normalized]
    decide +kernel
  exact ⟨hit,solve_unsat hit⟩

private def endpointsFor (v : Nat) : Endpoints :=
  (((catalogue forcedCycle).find? (fun j => j.1 == v)).map Prod.snd).getD ([],[])

theorem compatible_endpoints_have_no_full_support :
    (endpointsFor 1).2 != (endpointsFor 6).2 ∧
    (ChainMatching.clash (collisions forcedCycle) 1 6) = false ∧
    coSupports (domains forcedCycle).length (catalogue forcedCycle) (endpointsFor 1,endpointsFor 6) = false :=
  by decide +kernel

theorem genuinely_supported_endpoints_stay_open :
    run ((pathDenials,3),pathOptions) = none ∧
      pathDenials.eval (fun v => [4,5,6].contains v) = true :=
  ⟨by decide +kernel,compatible_path_endpoints_stay_open.2⟩

#print axioms cycle_old_entries_open
#print axioms cycle_rejected
#print axioms compatible_endpoints_have_no_full_support
#print axioms genuinely_supported_endpoints_stay_open

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport
