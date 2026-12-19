import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeel
import ResidualUnitBankAdaptiveSharedGateNeutralPart

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.Controls

open Cslib.Logic.PL

namespace Earlier
export CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.NeutralPart (accepts)
end Earlier

set_option maxRecDepth 19500
set_option maxHeartbeats 2500000

def opposite : Rows := [[(0,true),(1,true)],[(0,false),(1,false)]]

def forced : Rows := [[(0,true),(1,true)],[(0,true),(1,false)]]

def switches : Rows := [[(0,true),(1,true),(2,true)],[(0,true),(1,false),(3,true)]]

theorem complementary_fills_extend_incidence_pair :
    Earlier.accepts (opposite,0) [1] = false ∧ check opposite = true ∧ prepare opposite = [] := by
  exact ⟨by decide +kernel,by decide +kernel,beq_iff_eq.mp (by decide +kernel)⟩

theorem fixed_private_fill_can_be_useful :
    Earlier.accepts (forced,1) [0] = true ∧ check forced = false := by
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem fixed_selection_can_miss_complementary_fills :
    check switches = false ∧ ∃ a : Nat → Bool,switches.eval a = true ∧
      switches.eval (fun v => !a v) = true := by
  exact ⟨by decide +kernel,fun v => v == 2,by decide +kernel,by decide +kernel⟩

#print axioms complementary_fills_extend_incidence_pair
#print axioms fixed_private_fill_can_be_useful
#print axioms fixed_selection_can_miss_complementary_fills

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.Controls
