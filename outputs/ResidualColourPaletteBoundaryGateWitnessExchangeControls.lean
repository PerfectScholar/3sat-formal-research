import ResidualColourPaletteBoundaryGateWitnessExchangeSolver
import ResidualColourPaletteBoundaryGateWitnessExchangeFamily
import ResidualColourPaletteBoundaryGateWitnessMinimalPinsControls

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Controls

open Cslib.Logic.PL
open Support (Scope)

set_option maxRecDepth 6500
set_option maxHeartbeats 1150000

private def earlier := MinimalPins.Controls.query true
private def rows := MinimalPins.Controls.demands
private def selected := MinimalPins.Controls.chosen
private def candidates := rows.flatten.dedup

theorem repair_width_four_control : repair (earlier.1,rows,selected,candidates) = true := by
  have after : covers (rows,(1,true) :: removeLiteral (selected,(5,true))) = true := by decide
  have clean : clashes (earlier.1,(1,true) :: removeLiteral (selected,(5,true))) = false := by decide +kernel
  exact repair_exact.mpr ⟨(5,true),by decide,(1,true),by decide,after,clean⟩

theorem repaired_check_accepts : checkWithRepair (earlier.1,closedCatalog earlier) = some true := by
  have same : closedCatalog earlier = rows := MinimalPins.Controls.frozen true
  rw [same]
  have noEmpty : ([] : Clause Nat) ∉ rows := by decide
  have initial : pick rows = selected := MinimalPins.Controls.chosen_pins
  have repairOk : repairCatalog (earlier.1,rows,selected) = true := repair_width_four_control
  simp [checkWithRepair,noEmpty,initial,repairOk]

def cyclicScope : Scope := Roots.preparedScope (WitnessSplit.prepare (Family.source 0))

theorem raw_cycle_quotient : tryQuotient (attach (Latent.openFrame cyclicScope)) = some true := by
  decide +kernel

theorem raw_cycle_entry : run (Family.source 0) = some true := by
  have live : (WitnessSplit.prepare (Family.source 0)).1 = false := by decide +kernel
  have known : tryQuotient
      (attach (Latent.openFrame (Roots.preparedScope (WitnessSplit.prepare (Family.source 0))))) =
    some true := raw_cycle_quotient
  simp [run,attempt,live,solve,known]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Controls