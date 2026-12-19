import ResidualBorrowedStarProjection
import ResidualBorrowedFrameRecognitionCoverage

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 17000
set_option maxHeartbeats 1400000

theorem project_ThreeSAT_exact (f : CNF Nat) : project f [] ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  change (∀ r ∈ project f [],r.length ≤ 3) ∧ (project f []).Satisfiable ↔
    (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
  apply and_congr (project_width (by decide))
  exact ⟨fun ⟨_,model⟩ => ⟨_,project_backward model⟩,
    fun ⟨_,model⟩ => ⟨_,project_forward model⟩⟩

def tryRaw (rankCap localCap : Nat) (f : CNF Nat) : Option Bool :=
  Reachable.tryCNF rankCap localCap (project f [])

theorem try_raw_exact {rankCap localCap : Nat} {f : CNF Nat} {b : Bool}
    (result : tryRaw rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (Reachable.tryCNF_exact result).trans (project_ThreeSAT_exact f)

def twoEntrancesOneExit : CNF Nat :=
  [[(0,false),(9,true)],[(1,false),(9,true)],[(9,false),(2,false)]]

def oneEntranceTwoExits : CNF Nat :=
  [[(4,false),(15,true)],[(15,false),(5,false)],[(6,false),(15,false)]]

def twoEntrancesTwoExits : CNF Nat :=
  [[(20,false),(30,true)],[(21,false),(30,true)],[(30,false),(22,false)],[(30,false),(23,false)]]

theorem earlier_rule_declines_dual : Recognized.checked twoEntrancesOneExit [] = false := by decide +kernel

theorem dual_projection_exact :
    project twoEntrancesOneExit [] = [[(0,false),(2,false)],[(1,false),(2,false)]] := by decide +kernel

theorem both_directions_with_unresolved_region :
    project (twoEntrancesOneExit ++ oneEntranceTwoExits ++ twoEntrancesTwoExits) [] =
      [[(0,false),(2,false)],[(1,false),(2,false)],[(4,false),(5,false)],[(4,false),(6,false)]] ++
        twoEntrancesTwoExits := by decide +kernel

#print axioms project_ThreeSAT_exact
#print axioms try_raw_exact
#print axioms earlier_rule_declines_dual
#print axioms dual_projection_exact
#print axioms both_directions_with_unresolved_region

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars
