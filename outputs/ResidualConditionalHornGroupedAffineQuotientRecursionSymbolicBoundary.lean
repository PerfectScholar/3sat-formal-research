import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryPair
import ResidualSeedAutarkyCompactSymbolicBoundaryScan

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.SymbolicBoundaryPreprocess

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 3800000

def reduce (f : Rows) : Rows :=
  SeedAutarky.Compact.BoundaryProjection.Symbolic.step (PureSweep.normalize f)

theorem reduce_sublist_previous (f : Rows) :
    (reduce f).Sublist (BoundaryPairPreprocess.reduce f) :=
  SeedAutarky.Compact.BoundaryProjection.Symbolic.step_sublist_previous _

def preprocessor : Preprocessor :=
  ⟨reduce,fun f => (reduce_sublist_previous f).trans (BoundaryPairPreprocess.preprocessor.sublist f),
    fun f => (SeedAutarky.Compact.BoundaryProjection.Symbolic.step_sat _).trans (PureSweep.normalize_sat f)⟩

abbrev stage := preprocessor.stage
abbrev run := preprocessor.run
abbrev requests := preprocessor.requests
abbrev solve := preprocessor.solve

theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := preprocessor.solve_exact f

#print axioms reduce_sublist_previous
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.SymbolicBoundaryPreprocess
