import ResidualConditionalHornGroupedAffineQuotientRecursionGuardedRegions
import ResidualSeedAutarkyCompactSeparatorViewsScan

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.SeparatorProjectionPreprocess

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 3800000

def reduce (f : Rows) : Rows :=
  SeedAutarky.Compact.SeparatorProjection.step (PureSweep.normalize f)

theorem reduce_sublist_previous (f : Rows) :
    (reduce f).Sublist (GuardedRegionsPreprocess.reduce f) :=
  SeedAutarky.Compact.SeparatorProjection.step_sublist_previous _

def preprocessor : Preprocessor :=
  ⟨reduce,fun f => (reduce_sublist_previous f).trans (GuardedRegionsPreprocess.preprocessor.sublist f),
    fun f => (SeedAutarky.Compact.SeparatorProjection.step_sat _).trans (PureSweep.normalize_sat f)⟩

abbrev stage := preprocessor.stage
abbrev run := preprocessor.run
abbrev requests := preprocessor.requests
abbrev solve := preprocessor.solve

theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := preprocessor.solve_exact f

#print axioms reduce_sublist_previous
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.SeparatorProjectionPreprocess
