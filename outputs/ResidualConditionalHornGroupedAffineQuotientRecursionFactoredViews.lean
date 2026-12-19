import ResidualConditionalHornGroupedAffineQuotientRecursionBitPivot
import ResidualSeedAutarkyCompactFactoredViewsScan

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.FactoredViewsPreprocess

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 3800000

def reduce (f : Rows) : Rows :=
  SeedAutarky.Compact.FactoredViews.step (PureSweep.normalize f)

theorem reduce_sublist_previous (f : Rows) :
    (reduce f).Sublist (BitPivotPreprocess.reduce f) :=
  SeedAutarky.Compact.FactoredViews.step_sublist_previous _

def preprocessor : Preprocessor :=
  ⟨reduce,fun f => (reduce_sublist_previous f).trans (BitPivotPreprocess.preprocessor.sublist f),
    fun f => (SeedAutarky.Compact.FactoredViews.step_sat _).trans (PureSweep.normalize_sat f)⟩

abbrev stage := preprocessor.stage
abbrev run := preprocessor.run
abbrev requests := preprocessor.requests
abbrev solve := preprocessor.solve

theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := preprocessor.solve_exact f

#print axioms reduce_sublist_previous
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.FactoredViewsPreprocess




