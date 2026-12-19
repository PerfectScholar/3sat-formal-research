import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryParityChain
import ResidualSeedAutarkyCompactBoundaryTablesParityChainControls

open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain.Controls (overlap)
open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryParityChain (run)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

private def mixed :=
  ((CoverEliminate.AffineWires.encode overlap.1).flatMap (fun e =>
    CoverEliminate.Clauses.emit (ParityChain.eqFactor e))) ++ ParityChain.renamed overlap.2

/-- info: (none, some true, some true) -/
#guard_msgs in
#eval (Affine.decideLive overlap, ParityChain.solveMixed overlap, run 0 mixed)
