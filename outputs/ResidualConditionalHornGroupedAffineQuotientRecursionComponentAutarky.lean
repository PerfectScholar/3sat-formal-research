import ResidualConditionalHornGroupedAffineQuotientRecursionPreprocessor
import ResidualConditionalHornGroupedAffineQuotientRecursionCompactAutarky
import ResidualSeedAutarkyCompactComponentNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.ComponentAutarkyPreprocess

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

def reduce (f : Rows) : Rows := SeedAutarky.Compact.Components.step (PureSweep.normalize f)

def preprocessor : Preprocessor :=
  ⟨reduce,fun f => (SeedAutarky.Compact.Components.step_sublist _).trans (PureSweep.normalize_sublist f),
    fun f => (SeedAutarky.Compact.Components.step_sat _).trans (PureSweep.normalize_sat f)⟩

attribute [local irreducible] ComputableInPolyTime in
theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF :=
  SeedAutarky.Compact.Components.step_poly.comp PureSweep.normalize_poly

theorem reduce_sublist_previous (f : Rows) : (reduce f).Sublist (CompactAutarkyPreprocess.reduce f) := by
  let g := PureSweep.normalize f
  change (SeedAutarky.Compact.Components.step g).Sublist (SeedAutarky.Compact.step g)
  cases hit : SeedAutarky.Compact.scan g with
  | none =>
    rw [SeedAutarky.Compact.step,hit,Option.elim_none]
    exact UniformAutarky.erase_sublist _ _
  | some names =>
    have same (v : Nat) : names.contains v = (SeedAutarky.Compact.Components.found g).contains v :=
      Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using
        (SeedAutarky.Compact.Components.found_matches_scan hit (v := v)).symm)
    rw [SeedAutarky.Compact.step,hit,Option.elim_some,SeedAutarky.Compact.Components.step]
    unfold UniformAutarky.erase UniformAutarky.touches
    simp only [same]
    exact (SeedAutarky.step_sublist g).filter _

abbrev stage := preprocessor.stage
abbrev run := preprocessor.run
abbrev requests := preprocessor.requests
abbrev solve := preprocessor.solve

theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := preprocessor.solve_exact f

theorem run_poly (n : Nat) : ComputableInPolyTime (run n) encCNF (encOption encBool) :=
  preprocessor.run_poly reduce_poly n

#print axioms reduce_poly
#print axioms reduce_sublist_previous
#print axioms solve_exact
#print axioms run_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.ComponentAutarkyPreprocess
