import ResidualSeedAutarkyCompactSeparatorViewsContrast
import ResidualSeedAutarkyCompactSeparatorViewsControls
import ResidualConditionalHornGroupedAffineQuotientRecursionSeparatorProjection

open CanonicalResidual.SeedAutarky.Compact.SeparatorProjection
open CanonicalResidual.SeedAutarky.Compact.SeparatorProjection.Controls
open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components

def profiles (s : Side) : List Nat := s.2.map (fun p => p.2.length)

/-- info: some (0, [2, 2], [2, 2], false, true, true) -/
#guard_msgs in
#eval (attempt independentFormula).map fun r =>
  (r.1,profiles r.2.1,profiles r.2.2,
    reachSide r.1 false r.2.1 1,reachSide r.1 true r.2.2 1,reachSide r.1 true r.2.2 6)

/-- info: (some 3, 0, some true) -/
#guard_msgs in
#eval ((route (prepare sourceFixture)).map (fun p => p.2.1),
  (SeparatorProjectionPreprocess.requests sourceFixture).length,
  SeparatorProjectionPreprocess.run 0 sourceFixture)
