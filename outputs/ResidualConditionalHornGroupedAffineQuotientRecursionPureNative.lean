import ResidualConditionalHornGroupedAffineQuotientRecursionPure

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.PurePreprocess

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

theorem stage_poly {ask : Rows → Option Bool}
    (native : ComputableInPolyTime ask encCNF (encOption encBool)) :
    ComputableInPolyTime (stage ask) encCNF (encOption encBool) :=
  preprocessor.stage_poly PureSweep.normalize_poly native

theorem run_poly (n : Nat) :
    ComputableInPolyTime (run n) encCNF (encOption encBool) :=
  preprocessor.run_poly PureSweep.normalize_poly n

#print axioms stage_poly
#print axioms run_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.PurePreprocess
