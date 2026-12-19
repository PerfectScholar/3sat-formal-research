import ResidualConditionalHornGroupedAffineQuotientRecursionBoundarySlackHull
import ResidualAffinePrivateDenialControls
import ResidualAffineCoverSlackHullControls

open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundarySlackHull (run)
open CanonicalResidual.AffinePrivateDenialPair.Controls (raw)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain.Controls (dense)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity.Controls (completeFive)

/-- info: (some true, some true, some false) -/
#guard_msgs in
#eval (run 0 raw,run 0 dense.2,run 0 completeFive)

open CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Controls (lifted)
open CanonicalResidual.AffinePrivateDenialPair.SlackHullExit (finish)

/-- info: (some true, some false) -/
#guard_msgs in
#eval (finish ([],(lifted true 10).2),finish ([],(lifted false 10).2))
