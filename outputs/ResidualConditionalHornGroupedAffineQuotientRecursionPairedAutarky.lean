import ResidualConditionalHornGroupedAffineQuotientRecursionComponentAutarky
import ResidualSeedAutarkyCompactPairedScan

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.PairedAutarkyPreprocess

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

def reduce (f : Rows) : Rows := SeedAutarky.Compact.Paired.step (PureSweep.normalize f)

def preprocessor : Preprocessor :=
  ⟨reduce,fun f => (SeedAutarky.Compact.Paired.step_sublist _).trans (PureSweep.normalize_sublist f),
    fun f => (SeedAutarky.Compact.Paired.step_sat _).trans (PureSweep.normalize_sat f)⟩

theorem reduce_sublist_previous (f : Rows) : (reduce f).Sublist (ComponentAutarkyPreprocess.reduce f) :=
  SeedAutarky.Compact.Paired.step_sublist_binary (PureSweep.normalize f)

abbrev stage := preprocessor.stage
abbrev run := preprocessor.run
abbrev requests := preprocessor.requests
abbrev solve := preprocessor.solve

theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := preprocessor.solve_exact f

#print axioms reduce_sublist_previous
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.PairedAutarkyPreprocess
