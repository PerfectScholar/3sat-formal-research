import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryMultiplicity
import ResidualAffinePrivateDenialControls
import ResidualAffineCoverMultiplicityControls

open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryMultiplicity (run)
open CanonicalResidual.AffinePrivateDenialPair.Controls (raw)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain.Controls (dense)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity.Controls (completeFive)

/-- info: (some true, some true, some false) -/
#guard_msgs in
#eval (run 0 raw,run 0 dense.2,run 0 completeFive)

open CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.Controls (overlapping dense)
open CanonicalResidual.AffinePrivateDenialPair.MultiplicityExit (cover)

/-- info: (some true, some false) -/
#guard_msgs in
#eval (cover ([],overlapping.2),cover ([],(dense 10).2))
