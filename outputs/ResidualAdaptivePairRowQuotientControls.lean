import ResidualAdaptivePairRowQuotientEntry
import ResidualTwoPortPinnedBinaryCoverControls

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19000
set_option maxHeartbeats 4900000

def triple : Clause' := [(2,true),(3,true),(4,true)]

def wide : Rows := PinnedBinary.Controls.pivotOrder ++ [flip triple]

theorem opposite_and_permuted_rows_share_one_choice :
    quotient wide = [canonical triple] ∧
      tryPhase (PinnedBinary.prepared (wide,(0,1))) (false,true) = false ∧
      tryPhase (prepared (wide,(0,1))) (false,true) = true := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),by decide +kernel,by decide +kernel⟩

theorem representatives_are_sound_as_pair_certificates :
    (quotient wide).eval (fun _ => false) = true ∧
      wide.eval (fun _ => false) = false ∧
      (clusteredCode wide).eval (fun _ => false) = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

def pins : Rows := [[(0,false)],[(1,false)]]
def connectors : Rows := [[(0,false),(2,true)],[(1,false),(3,true)]]
def guarded : Rows := pins ++ connectors ++ wide

theorem actual_two_cut_deletes_the_recovered_component :
    PinnedBinary.cut (guarded,(0,1)) = guarded ∧ (selected (guarded,(0,1))).length = 1 ∧
      cut (guarded,(0,1)) = pins := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),by decide +kernel,
    beq_iff_eq.mp (by decide +kernel)⟩

#print axioms opposite_and_permuted_rows_share_one_choice
#print axioms representatives_are_sound_as_pair_certificates
#print axioms actual_two_cut_deletes_the_recovered_component

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.Controls
