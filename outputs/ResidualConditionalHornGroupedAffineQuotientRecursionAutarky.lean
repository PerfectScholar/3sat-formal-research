import ResidualConditionalHornGroupedAffineQuotientRecursionPreprocessor
import ResidualPureSweepVariableFuel
import ResidualSeedAutarkyBinaryExposure

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.AutarkyPreprocess

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

def reduce (f : Rows) : Rows := SeedAutarky.step (PureSweep.normalize f)

def preprocessor : Preprocessor :=
  ⟨reduce,fun f => (SeedAutarky.step_sublist _).trans (PureSweep.normalize_sublist f),
    fun f => (SeedAutarky.step_sat _).trans (PureSweep.normalize_sat f)⟩

attribute [local irreducible] ComputableInPolyTime in
theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF :=
  SeedAutarky.step_poly.comp PureSweep.normalize_poly

abbrev stage := preprocessor.stage
abbrev run := preprocessor.run
abbrev requests := preprocessor.requests
abbrev solve := preprocessor.solve

theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := preprocessor.solve_exact f

theorem run_poly (n : Nat) : ComputableInPolyTime (run n) encCNF (encOption encBool) :=
  preprocessor.run_poly reduce_poly n

#print axioms reduce_poly
#print axioms solve_exact
#print axioms run_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.AutarkyPreprocess
