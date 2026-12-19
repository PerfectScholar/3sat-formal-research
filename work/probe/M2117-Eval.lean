import ResidualSeedAutarkyCompactBoundaryTablesAffineControls

open Cslib.Logic.PL
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Affine
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Affine.Controls
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Closure.Controls (plane)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

def report (f : CNF Nat) : Option (Nat × List Nat × Option Bool) :=
  (Polarity.build f).map fun boxes =>
    let reduced := CoverEliminate.Polarity.compress (network boxes (CanonicalResidual.BinaryTorsoPath.Cycle.fresh f))
    let tables := CoverEliminate.Stabilizer.merged reduced
    ((CoverEliminate.names tables).length,correctionArities tables,solve tables)

/-- info: (some (9, [], some true), some (15, [2], some true)) -/
#guard_msgs in
#eval (report plane,report mixedPlane)
/-- info: (some true, some true, some false) -/
#guard_msgs in
#eval (sat plane,sat mixedPlane,sat impossiblePlane)
/-- info: (some true, none) -/
#guard_msgs in
#eval (solve aliasTables,solve ternaryTables)
