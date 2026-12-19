import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryQuartetParity
import ResidualSeedAutarkyCompactBoundaryTablesQuartetParityControls

open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryQuartetParity (run)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity.Controls (completeFive nae)

private def balancedFour := [[0,1,2],[0,1,3],[0,2,3],[1,2,3]].flatMap nae

/-- info: (some true, some false) -/
#guard_msgs in
#eval (run 0 balancedFour,run 0 completeFive)
