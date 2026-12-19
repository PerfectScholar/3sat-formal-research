import ResidualPhaseClauseCollapse
import ResidualLiteralSelectorRun
import ResidualPhaseRelayUnionExamples

namespace CanonicalResidual.ProjectionWidth.ClauseCollapse

open Cslib.Logic.PL

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private def withContext : CNF Nat :=
  [[(2,false),(3,true)],[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],
    [(0,false),(4,true)],[(0,false),(5,true)]]

private def representative : Plan := (false,[(1,true),(2,true)])

theorem context_enables_collapse :
    collapse (withContext.tail,0) representative = false ∧
    admissible (withContext,0) representative = true ∧
    ((BinarySubstitution.candidates withContext).filter (fun p => p.1.1 == 0)).all
      (fun p => !BinarySubstitution.admissible withContext p) = true ∧
    LiteralSelector.pickSelector (withContext,0) = none ∧
    (BoundedPivot.output (withContext,0)).length = 5 ∧ (applyPivot (withContext,0)).length = 3 := by
  decide +kernel

private def separated : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)]]
private def merged : Clause Nat := [(1,true),(2,true),(3,true),(4,true)]

theorem exact_witness_can_violate_width :
    collapse (separated,0) representative = true ∧ pickPlan (separated,0) = none ∧
    output (separated,0) representative = [merged] := by
  decide +kernel

theorem separated_projection_has_no_width_three (g : CNF Nat)
    (exact : ∀ a : Nat → Bool, g.eval a = true ↔
      ∃ b : Bool, separated.eval (Function.update a 0 b) = true) :
    ∃ r ∈ g, 4 ≤ r.length := by
  have wide : ∀ r ∈ separated, r.length ≤ 3 := by
    intro r hr
    have checked : separated.all WidthThreeProjection.short = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked r hr)
  have good : Collapses (separated,0) representative.1 representative.2 :=
    (collapse_iff wide (by decide)).mp exact_witness_can_violate_width.1
  have model := output_exact good
  apply RelayUnion.equivalent_cnf_has_full_width merged g (by decide)
  intro a
  apply Bool.eq_iff_iff.mpr
  rw [exact a,← model a,exact_witness_can_violate_width.2.2]
  simp

end CanonicalResidual.ProjectionWidth.ClauseCollapse

#print axioms CanonicalResidual.ProjectionWidth.ClauseCollapse.context_enables_collapse
#print axioms CanonicalResidual.ProjectionWidth.ClauseCollapse.separated_projection_has_no_width_three
