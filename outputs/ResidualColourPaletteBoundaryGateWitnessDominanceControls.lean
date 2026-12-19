import ResidualColourPaletteBoundaryGateWitnessDominanceSolver
import ResidualColourPaletteBoundaryGateWitnessExchangeFamily

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Controls

open Cslib.Logic.PL
open Support (Scope)

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

def sample : CNF Nat :=
  Exchange.Family.board 0 ++
    ([(1,2),(4,5),(7,8)].map Exchange.Family.forbid) ++ Exchange.Family.demands 0

def rawScope : Scope := Roots.preparedScope (WitnessSplit.prepare sample)

theorem equality_declines_raw : Exchange.tryQuotient (Exchange.attach (Latent.openFrame rawScope)) = none := by
  decide +kernel

theorem dominance_accepts_raw : tryDominance (Exchange.attach (Latent.openFrame rawScope)) = some true := by
  decide +kernel

theorem actual_entry : run sample = some true := by
  have live : (WitnessSplit.prepare sample).1 = false := by decide +kernel
  have known : tryDominance
      (Exchange.attach (Latent.openFrame (Roots.preparedScope (WitnessSplit.prepare sample)))) =
    some true := dominance_accepts_raw
  simp [run,attempt,live,solve,known]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Controls