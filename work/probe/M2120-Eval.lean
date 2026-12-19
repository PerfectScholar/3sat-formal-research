import ResidualSeedAutarkyCompactBoundaryTablesPreparedDenialControls

open CanonicalResidual
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
open PreparedDenial.Controls
open ParityChain.Controls (dense)
open QuartetParity.Controls (completeFive)
open AffinePreparedDenialTerminal (packed pieces ready)

/-- info: (36, 2, 2, true) -/
#guard_msgs in
#eval (mixed.2.length,demandCuts.length,(packed (pieces demandCuts)).length,ready (pieces demandCuts))
/-- info: (some true, some false) -/
#guard_msgs in
#eval (PreparedDenial.sat dense.2, PreparedDenial.sat completeFive)
/-- info: (false, some false, none) -/
#guard_msgs in
#eval (ready (pieces (wideCuts clash)), AffinePreparedDenialTerminal.solve (AffineSharedElimination.Update.prepare wide) clash,
  AffinePreparedDenialTerminal.solve (AffineSharedElimination.Update.prepare wide) pinnedWide)
