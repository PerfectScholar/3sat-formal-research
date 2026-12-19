import ResidualSeedAutarkyCompactBoundaryTablesGaugeControls

open Cslib.Logic.PL
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Gauge
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Gauge.Controls
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

def counts (f : CNF Nat) : Option (Nat × Nat × Nat × Bool) :=
  (Polarity.build f).map fun boxes =>
    let base := CoverEliminate.Polarity.compress (network boxes 1000)
    let merged := CoverEliminate.Stabilizer.merged base
    let residual := CoverEliminate.Stabilizer.reduce merged
    ((CoverEliminate.names base).length,(CoverEliminate.Stabilizer.anchors merged).length,
      (CoverEliminate.names residual).length,(order (CoverEliminate.Scope.erase residual)).isSome)

/-- info: (some (5, 1, 4, true), some (12, 1, 11, true), some (6, 1, 5, false)) -/
#guard_msgs in
#eval (counts (mixed 5),counts (mixed 12),counts wideSource)

/-- info: (some true, some true, none) -/
#guard_msgs in
#eval (sat (mixed 5),sat (mixed 12),sat wideSource)

/-- info: (some true, some true) -/
#guard_msgs in
#eval (probe (mixed 5) 0,probe (mixed 12) 7)
