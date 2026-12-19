import ResidualSeedAutarkyCompactRailAliasSnapshots
import ResidualSeedAutarkyCompactRailAliasReady

namespace CanonicalResidual.SeedAutarky.Compact.RailAlias.Controls

open Cslib.Logic.PL
open AutarkyWidth (rail)
open Paired.RegionalProjection.Release.Controls (tied tied_no_single_release)

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

private def tiedSample (v : Nat) : Bool := ([0,3] : List Nat).contains v
private def oppositeSample (v : Nat) : Bool := ([0,4,5] : List Nat).contains v

theorem tied_recovers_missed_activation :
    0 ∉ Paired.RegionalProjection.Release.found tied ∧ 0 ∈ found tied ∧
    quotientStep tied = [] ∧ step tied = [] := by
  have model : tied.eval tiedSample = true := by decide +kernel
  exact ⟨tied_no_single_release,
    found_complete_of_ready model tied_snapshot.1 tied_snapshot.2.1 (by decide +kernel),
    clears_before_fallback model tied_snapshot.1 tied_snapshot.2.1⟩

theorem opposite_clears : quotientStep oppositeTied = [] ∧ step oppositeTied = [] := by
  have model : oppositeTied.eval oppositeSample = true := by decide +kernel
  exact clears_before_fallback model opposite_snapshot.1 opposite_snapshot.2.1

private def oneRailOnly : CNF Nat :=
  [mutex 0,mutex 1,[(rail (0,true),false),(rail (1,true),true)],
    [(rail (0,true),true),(rail (1,true),false)]]

theorem one_rail_does_not_contract :
    equalRails (readBinary oneRailOnly) (rail (0,true)) (rail (1,true)) = true ∧
    testPair (readBinary oneRailOnly) 0 1 false = false ∧
    testPair (readBinary oneRailOnly) 0 1 true = false := by
  decide +kernel

#print axioms tied_recovers_missed_activation
#print axioms opposite_clears
#print axioms one_rail_does_not_contract

end CanonicalResidual.SeedAutarky.Compact.RailAlias.Controls
