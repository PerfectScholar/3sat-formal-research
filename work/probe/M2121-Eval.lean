import ResidualAffineDenialHullFeedbackControls

open Cslib.Logic.PL
open CanonicalResidual
open CanonicalResidual.AffineDenialHullFeedback
open CanonicalResidual.AffineDenialHullFeedback.Controls
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.PreparedDenial.Controls (wide pinnedWide clash)

/-- info: ([(2, none), (1, none), (0, some true)], [(3, none), (2, none), (0, some false)]) -/
#guard_msgs in
#eval (rounds positive,rounds negative)

/-- info: (some true, some false, none) -/
#guard_msgs in
#eval (AffineDenialHullFeedback.decide positive,AffineDenialHullFeedback.decide negative,
  AffineDenialHullFeedback.decide singleWide)

/-- info: (some true, some false) -/
#guard_msgs in
#eval (AffineDenialHullFeedback.solve (AffineSharedElimination.Update.prepare wide) pinnedWide,
  AffineDenialHullFeedback.solve (AffineSharedElimination.Update.prepare wide) clash)

/-- info: ((8, none), 0, some true) -/
#guard_msgs in
#eval let a := initial rawDemands; let b := advance a
      ((a.2.length,inspect a),b.2.length,inspect b)

/-- info: (none, some true) -/
#guard_msgs in
#eval (AffinePreparedDenialTerminal.solve (AffineSharedElimination.Update.prepare equations) correctionsCNF,
  AffineDenialHullFeedback.solve (AffineSharedElimination.Update.prepare equations) correctionsCNF)
