import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.Controls

open Cslib.Logic.PL

set_option maxRecDepth 19500
set_option maxHeartbeats 5500000

def odd : Rows :=
  [[(0,true),(1,true)],[(1,true),(2,true)],[(0,true),(2,true)]]

def even : Rows :=
  [[(0,true),(1,true)],[(1,true),(2,true)],[(0,true),(2,false)]]

def otherArm : Rows :=
  [[(0,true),(3,true)],[(3,true),(4,true)],[(0,true),(4,false)]]

def unmatched : Rows := odd ++ otherArm
def matched : Rows := even ++ otherArm

theorem conflict_stays_in_its_arm :
    Peel.check unmatched = false ∧ (bad unmatched).length = 1 ∧
      (TwoTerminal.localRows (bad unmatched) [3,4]).isEmpty = true ∧
      (TwoTerminal.localRows (bad unmatched) [1,2]).isEmpty = false ∧ prepare unmatched = odd := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    beq_iff_eq.mp (by decide +kernel)⟩

theorem single_sign_change_clears_both_arms :
    bad matched = [] ∧ prepare matched = [] := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

def held : Rows := [[(9,true)]] ++ otherArm

theorem unary_failure_keeps_only_its_row :
    bad held = [[(9,true)]] ∧ prepare held = [[(9,true)]] := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

#print axioms conflict_stays_in_its_arm
#print axioms single_sign_change_clears_both_arms
#print axioms unary_failure_keeps_only_its_row

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.Controls
