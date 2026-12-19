import ResidualSeedAutarkyCompactBoundaryTablesParityChainControls

open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain.Controls
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

#eval (order [List.range 6],solveMixed overlap,solveMixed (path 10))
#eval (solveMixed dense,solveMixed inconsistent)
#eval (Affine.sat rawSource,sat rawSource)
