import ResidualSeedAutarkyCompactBoundaryPairControls
import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryPairControls

open Cslib.Logic.PL
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.PairCut
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.PairCut.Controls
open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryPairPreprocess

/-- info: some ((0, 11), 8, 4, true, true) -/
#guard_msgs in
#eval (attempt parallelArms).map fun r =>
  (r.1,(r.2.1.map fun s => s.2.length).sum,r.2.2.length,reach r 1,reach r 6)

open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryPairPreprocess.Controls (sourceFixture)

/-- info: (false, some ((3, 13), 8, 6), 0, some true) -/
#guard_msgs in
#eval
  let p := prepare sourceFixture
  let before := (CanonicalResidual.SeedAutarky.Compact.SeparatorProjection.route p).isSome
  let after := (route p).map fun r => (r.2.1,(r.2.2.1.map (fun s => s.2.length)).sum,r.2.2.2.length)
  (before,after,(CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryPairPreprocess.requests sourceFixture).length,run 0 sourceFixture)
