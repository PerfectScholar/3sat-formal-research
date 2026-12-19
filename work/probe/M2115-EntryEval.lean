import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryGauge
import ResidualSeedAutarkyCompactBoundaryTablesGaugeControls

open Cslib.Logic.PL
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Gauge.Controls (mixed)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Polarity.Controls (inconsistentCycle)
open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryGauge (run)

/-- info: (some true, some true, some false) -/
#guard_msgs in
#eval (run 0 (mixed 5),run 0 (mixed 12),run 0 inconsistentCycle)
