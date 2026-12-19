import ResidualConditionalHornGroupedAffineQuotientRecursionCoverSearch
import ResidualSeedAutarkyCompactCoverSearchNative
import ResidualSeedAutarkyCompactPairedScanNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.CoverSearchPreprocess

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open SeedAutarky.Compact.Paired

attribute [local irreducible] ComputableInPolyTime in
theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF :=
  (stepWith_poly (CoverSearch.plan_poly 2)).comp PureSweep.normalize_poly

theorem run_poly (n : Nat) : ComputableInPolyTime (run n) encCNF (encOption encBool) :=
  preprocessor.run_poly reduce_poly n

#print axioms reduce_poly
#print axioms run_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.CoverSearchPreprocess
