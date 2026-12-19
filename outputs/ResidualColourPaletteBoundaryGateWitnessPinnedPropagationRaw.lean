import ResidualColourPaletteBoundaryGateWitnessPinnedPropagationControls

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.Raw

open Cslib.Logic.PL

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def source : CNF Nat := Controls.supportBase ++ Controls.supportRows

def prepared : Latent.Frame :=
  Exchange.attach (Latent.openFrame (Roots.preparedScope (WitnessSplit.prepare source)))

theorem prior_declines : Synchronized.tryClosure prepared = none := by
  decide +kernel

theorem new_binary : (tryClosure prepared).isSome = true := by
  decide +kernel

theorem new_entry : run source = some true := by
  obtain ⟨ans,got⟩ := Option.isSome_iff_exists.mp new_binary
  have open_ : (WitnessSplit.prepare source).1 = false := by decide +kernel
  have result : run source = some ans := by
    have hit : tryClosure (Exchange.attach (Latent.openFrame
        (Roots.preparedScope (WitnessSplit.prepare source)))) = some ans := got
    simp [run,attempt,open_,solve,hit]
  obtain ⟨a,yes,_,_⟩ := Controls.supported_seed_valid
  have sat : source.Satisfiable := ⟨a,yes⟩
  have correct := (run_exact result).mpr sat
  rwa [correct] at result

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.Raw
