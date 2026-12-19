import ResidualConditionalHornGroupedAffineQuotientRecursionBoundarySlackClosure
import ResidualAffinePrivateDenialControls
import ResidualAffineCoverSlackClosureControls

open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundarySlackClosure (run)
open CanonicalResidual.AffinePrivateDenialPair.Controls (raw)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain.Controls (dense)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity.Controls (completeFive)

/-- info: (some true, some true, some false) -/
#guard_msgs in
#eval (run 0 raw,run 0 dense.2,run 0 completeFive)

open CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure.Controls (positive negative)
open CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit (cover)

/-- info: (some true, some false) -/
#guard_msgs in
#eval (cover ([],(positive 7).2),cover ([],(negative 7).2))
