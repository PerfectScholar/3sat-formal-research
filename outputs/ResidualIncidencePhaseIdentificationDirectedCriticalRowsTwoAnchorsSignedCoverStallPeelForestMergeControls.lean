import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestMergeEntry
import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestControls

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.Controls

open Cslib.Logic.PL
open SharedForest.Controls (odd otherArm unmatched matched held)

set_option maxRecDepth 19000
set_option maxHeartbeats 4300000

theorem conflict_and_repair_follow_the_same_rows :
    fastBad unmatched = SharedForest.bad unmatched ∧
    (fastBad unmatched).length = 1 ∧ prepare unmatched = odd ∧
    fastBad matched = [] ∧ prepare matched = [] := by
  exact ⟨fastBad_exact _,by decide +kernel,beq_iff_eq.mp (by decide +kernel),
    beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

def parallel : Rows := [[(0,true),(1,true)],[(0,true),(1,false)]]

theorem ordered_parallel_labels_keep_first_source :
    fastBad parallel = [[(0,true),(1,false)]] ∧ prepare parallel = parallel :=
  ⟨beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

theorem unmatched_unary_stays_local :
    fastBad held = [[(9,true)]] ∧ prepare held = [[(9,true)]] :=
  ⟨beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

#print axioms conflict_and_repair_follow_the_same_rows
#print axioms ordered_parallel_labels_keep_first_source
#print axioms unmatched_unary_stays_local

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.Controls
