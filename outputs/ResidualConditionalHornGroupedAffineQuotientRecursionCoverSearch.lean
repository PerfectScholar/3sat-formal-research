import ResidualConditionalHornGroupedAffineQuotientRecursionPairedAutarky
import ResidualSeedAutarkyCompactCoverSearch

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.CoverSearchPreprocess

open Cslib.Logic.PL Cslib.Complexity
open SeedAutarky.Compact.Paired

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

/-- Use the least covering cut among plans with at most two source names per component. -/
def reduce (f : Rows) : Rows := stepWith (CoverSearch.plan 2) (PureSweep.normalize f)

def preprocessor : Preprocessor :=
  ⟨reduce,fun f => (stepWith_sublist _ _).trans (PureSweep.normalize_sublist f),
    fun f => (stepWith_sat (fun used => CoverSearch.plan_exact used) _).trans (PureSweep.normalize_sat f)⟩

theorem reduce_sublist_previous (f : Rows) :
    (reduce f).Sublist (PairedAutarkyPreprocess.reduce f) := by
  have more := foundWith_mono (old := plan) (new := CoverSearch.plan 2)
    (fun used => plan_exact used) (fun used => CoverSearch.plan_exact used)
    (fun used => CoverSearch.plan_extends_paired (by decide) used) (PureSweep.normalize f)
  exact erase_sublist_of_subset more (SeedAutarky.step (PureSweep.normalize f))

abbrev stage := preprocessor.stage
abbrev run := preprocessor.run
abbrev requests := preprocessor.requests
abbrev solve := preprocessor.solve

theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := preprocessor.solve_exact f

#print axioms reduce_sublist_previous
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.CoverSearchPreprocess
