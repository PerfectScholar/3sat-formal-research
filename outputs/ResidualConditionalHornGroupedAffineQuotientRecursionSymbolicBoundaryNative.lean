import ResidualConditionalHornGroupedAffineQuotientRecursionSymbolicBoundary
import ResidualSeedAutarkyCompactSymbolicBoundaryScanNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.SymbolicBoundaryPreprocess

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

set_option maxRecDepth 19500
set_option maxHeartbeats 3800000

attribute [local irreducible] ComputableInPolyTime in
theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF :=
  SeedAutarky.Compact.BoundaryProjection.Symbolic.step_poly.comp PureSweep.normalize_poly

theorem run_poly (n : Nat) : ComputableInPolyTime (run n) encCNF (encOption encBool) :=
  preprocessor.run_poly reduce_poly n

#print axioms reduce_poly
#print axioms run_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.SymbolicBoundaryPreprocess
