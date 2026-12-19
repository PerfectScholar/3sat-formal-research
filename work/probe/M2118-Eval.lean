import ResidualSeedAutarkyCompactBoundaryTablesParityChainControls

open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain.Controls
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

/-- info: (none, some true, some true) -/
#guard_msgs in
#eval (order [List.range 6],solveMixed overlap,solveMixed (path 10))

/-- info: (none, some false) -/
#guard_msgs in
#eval (solveMixed dense,solveMixed inconsistent)
