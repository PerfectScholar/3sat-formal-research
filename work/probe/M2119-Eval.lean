import ResidualSeedAutarkyCompactBoundaryTablesQuartetParityControls

open Cslib.Logic.PL
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity.Controls
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain.Controls (dense)

/-- info: (15, 9) -/
#guard_msgs in
#eval ((QuartetParity.scopes dense.2).length,(QuartetParity.learn dense.2).length)

/-- info: (5, some false) -/
#guard_msgs in
#eval (QuartetParity.learn completeFive |>.length,QuartetParity.sat completeFive)

/-- info: (none, some true, 0) -/
#guard_msgs in
#eval (ParityChain.solveMixed dense,QuartetParity.solve dense,(corrections dense).length)

/-- info: none -/
#guard_msgs in
#eval QuartetParity.sat CanonicalResidual.NAE.fano

/-- info: (36, [2]) -/
#guard_msgs in
#eval let rows := corrections ([],dense.2); (rows.length, (rows.map List.length).dedup)
