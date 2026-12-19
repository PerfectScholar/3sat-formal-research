import ResidualSeedAutarkyCompactBoundaryTablesPolarityControls

open Cslib.Logic.PL
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables (network)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Polarity
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Polarity.Controls
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Controls (cycle)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

def counts (f : CNF Nat) : Option (Nat × Nat) :=
  (build f).map fun boxes =>
    let original := network boxes 1000
    ((CoverEliminate.names original).length,
      (CoverEliminate.names (CoverEliminate.Polarity.compress original)).length)

/-- info: (some (5, 0), some (12, 0), some (5, 5)) -/
#guard_msgs in
#eval (counts (cycle 5),counts (cycle 12),counts mixedCycle)

/-- info: (some true, some true) -/
#guard_msgs in
#eval (sat (cycle 5),sat (cycle 12))

/-- info: (some false, some true, some true) -/
#guard_msgs in
#eval (probe pinnedCycle 0,probe pinnedCycle 2,probe pinnedCycle 9)

/-- info: (some false, none) -/
#guard_msgs in
#eval (sat inconsistentCycle,sat mixedCycle)
