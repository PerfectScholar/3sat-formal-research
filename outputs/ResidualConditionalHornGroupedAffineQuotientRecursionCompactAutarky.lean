import ResidualConditionalHornGroupedAffineQuotientRecursionPreprocessor
import ResidualConditionalHornGroupedAffineQuotientRecursionAutarky
import ResidualPureSweepVariableFuel
import ResidualSeedAutarkyCompactNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.CompactAutarkyPreprocess

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

def reduce (f : Rows) : Rows := SeedAutarky.Compact.step (PureSweep.normalize f)

def preprocessor : Preprocessor :=
  ⟨reduce,fun f => (SeedAutarky.Compact.step_sublist _).trans (PureSweep.normalize_sublist f),
    fun f => (SeedAutarky.Compact.step_sat _).trans (PureSweep.normalize_sat f)⟩

attribute [local irreducible] ComputableInPolyTime in
theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF :=
  SeedAutarky.Compact.step_poly.comp PureSweep.normalize_poly

theorem reduce_refines_previous (f : Rows) : reduce f ⊆ AutarkyPreprocess.reduce f :=
  SeedAutarky.Compact.step_refines_seed (PureSweep.normalize f)

abbrev stage := preprocessor.stage
abbrev run := preprocessor.run
abbrev requests := preprocessor.requests
abbrev solve := preprocessor.solve

theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT := preprocessor.solve_exact f

theorem run_poly (n : Nat) : ComputableInPolyTime (run n) encCNF (encOption encBool) :=
  preprocessor.run_poly reduce_poly n

theorem run_zero_of_empty {f : Rows} (width : WidthThree f) (empty : reduce f = []) :
    run 0 f = some true := by
  change (if f.all (fun r => decide (r.length ≤ 3)) then
    Components.splitStage (fun _ => none) (reduce f) else none) = some true
  have valid : f.all (fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (width r hr))
  rw [ite_eq_left valid,empty]
  rfl

theorem run_zero_of_cover {f : Rows} (width : WidthThree f) {names : List Nat}
    (found : SeedAutarky.Compact.scan (PureSweep.normalize f) = some names)
    (cover : ∀ r ∈ PureSweep.normalize f, UniformAutarky.touches names r = true) :
    run 0 f = some true := by
  apply run_zero_of_empty width
  rw [reduce,SeedAutarky.Compact.step,found,Option.elim_some]
  apply List.filter_eq_nil_iff.mpr
  intro r hr kept
  change !(UniformAutarky.touches names r) = true at kept
  simp [cover r hr] at kept

#print axioms reduce_poly
#print axioms reduce_refines_previous
#print axioms solve_exact
#print axioms run_poly
#print axioms run_zero_of_cover

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.CompactAutarkyPreprocess
