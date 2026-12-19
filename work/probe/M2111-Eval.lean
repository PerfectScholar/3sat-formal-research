import ResidualSeedAutarkyCompactSymbolicBoundaryControls
import ResidualConditionalHornGroupedAffineQuotientRecursionSymbolicBoundaryControls

open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Symbolic
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Symbolic.Controls
open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.SymbolicBoundaryPreprocess (requests run)
open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.SymbolicBoundaryPreprocess.Controls (sourceFixture)

/-- info: some ([0, 1, 2, 3], 5, 4, false, true) -/
#guard_msgs in
#eval (attempt (cycle 4)).map fun plan => (plan.1,plan.2.1.length,plan.2.2.length,reach plan 4,reach plan 5)

/-- info: some (8, 9, 8, false, true) -/
#guard_msgs in
#eval (attempt (cycle 8)).map fun plan => (plan.1.length,plan.2.1.length,plan.2.2.length,reach plan 8,reach plan 9)

/-- info: (some ([3], 0, 4), 0, some true) -/
#guard_msgs in
#eval ((route (prepare sourceFixture)).map fun r => (r.2.1,r.2.2.1.length,r.2.2.2.length),
  (requests sourceFixture).length,run 0 sourceFixture)
