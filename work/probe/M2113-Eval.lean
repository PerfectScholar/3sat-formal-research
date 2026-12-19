import ResidualSeedAutarkyCompactBoundaryTablesControls

open Cslib.Logic.PL
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Controls

/-- info: [0, 1, 2, 3, 4, 5, 6, 7] -/
#guard_msgs in
#eval Symbolic.repeated (path 6)

/-- info: some (32, 8, false, true, true) -/
#guard_msgs in
#eval (attempt (path 6)).map fun r => (r.1.length,r.2.length,reach r 0,reach r 2,reach r 10)

/-- info: some (56, 14, false, true, true) -/
#guard_msgs in
#eval (attempt (path 12)).map fun r => (r.1.length,r.2.length,reach r 0,reach r 2,reach r 16)

/-- info: true -/
#guard_msgs in
#eval (attempt (cycle 5)).isNone
