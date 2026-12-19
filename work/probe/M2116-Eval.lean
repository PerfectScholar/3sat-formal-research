import ResidualSeedAutarkyCompactBoundaryTablesClosureControls

open Cslib.Logic.PL
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Closure
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Closure.Controls
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Gauge.Controls (wideSource)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

def counts (f : CNF Nat) : Option (Nat × Nat × Nat × Nat × Bool) :=
  (Polarity.build f).map fun boxes =>
    let base := CoverEliminate.Polarity.compress (network boxes 1000)
    let after := stabilize base
    let raw := CoverEliminate.Clauses.decode after
    let final := close after
    (raw.distinctVars.length,(fastForced raw).length,final.distinctVars.length,
      final.length,(order (CoverEliminate.Scope.erase (pack final))).isSome)

/-- info: some (5, 2, 0, 0, true) -/
#guard_msgs in
#eval counts wideSource
/-- info: (some true, none) -/
#guard_msgs in
#eval (sat wideSource,sat plane)
/-- info: some (9, 0, 9, 48, false) -/
#guard_msgs in
#eval counts plane
