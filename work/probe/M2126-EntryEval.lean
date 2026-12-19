import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryPhaseBudget
import ResidualAffinePrivateDenialControls
import ResidualAffineCoverPhaseBudgetControls

open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryPhaseBudget (run)
open CanonicalResidual.AffinePrivateDenialPair.Controls (raw)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain.Controls (dense)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity.Controls (completeFive)

/-- info: (some true, some true, some false) -/
#guard_msgs in
#eval (run 0 raw,run 0 dense.2,run 0 completeFive)

open CanonicalResidual.PhaseJoin.AffineCoverPhaseBudget.Controls (positiveCase negativeCase)
open CanonicalResidual.AffinePrivateDenialPair.PhaseBudgetExit (cover)

/-- info: (some true, some false) -/
#guard_msgs in
#eval (cover ([],(positiveCase 6).2),cover ([],negativeCase.2))
