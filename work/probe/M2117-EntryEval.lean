import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryAffine
import ResidualSeedAutarkyCompactBoundaryTablesAffineControls

open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Closure.Controls (plane)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Affine.Controls (mixedPlane impossiblePlane)
open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryAffine (run)

/-- info: (some true, some true, some false) -/
#guard_msgs in
#eval (run 0 plane,run 0 mixedPlane,run 0 impossiblePlane)
