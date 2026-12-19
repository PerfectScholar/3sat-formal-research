import ResidualComponentCutLocalClosureNative

/-! Width is stable under replacing residual inputs by bounded derivations. -/
namespace CanonicalResidual.ComponentCutLocalClosure

open Cslib.Logic.PL
open SemanticSupport
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

theorem compositional_refutation {f g : CNF Nat} {prepWidth k : Nat}
    (width : RowBound g 3) (rows : RowsFrom (ClauseInputs f) prepWidth g)
    (roots : RowBound f (max prepWidth (3+k))) (rejects : ComponentCuts.solve k g = some false) :
    Derivation (ClauseInputs f) 2 (max prepWidth (3+k)) (clauseFact []) := by
  apply transfer_rows (le_max_right _ _) (solve_refutation k width rejects)
  intro r used
  exact transfer_rows (le_max_left _ _) (rows r used) (row_input roots)

theorem covered_expander_undecided (n : Nat) (large : 2 ≤ n) :
    ∃ bad : CNF Nat, ¬ bad.Satisfiable ∧ RowBound bad 3 ∧ bad.length ≤ n*2^120*120 ∧
      ∀ (g : CNF Nat) (prepWidth k : Nat), RowBound g 3 →
        (g.Satisfiable → bad.Satisfiable) → RowsFrom (ClauseInputs bad) prepWidth g →
        2160000 * max prepWidth (3+k) < n → ComponentCuts.solve k g = none := by
  obtain ⟨bad,unsat,width,size,bound⟩ := expander_refutation_barrier n large
  refine ⟨bad,unsat,width,size,fun g w k normal lift rows small => ?_⟩
  have fits : 3 ≤ max w (3+k) := (Nat.le_add_right 3 k).trans (le_max_right _ _)
  cases got : ComponentCuts.solve k g with
  | none => rfl
  | some verdict =>
    cases verdict with
    | true => exact (unsat (lift ((ComponentCuts.solve_exact k got).mp rfl))).elim
    | false =>
      have proof := compositional_refutation normal rows (fun r h => (width r h).trans fits) got
      exact (Nat.not_le_of_lt small (bound _ fits proof)).elim

theorem pipeline_expander_undecided (n : Nat) (large : 2 ≤ n) :
    ∃ bad : CNF Nat, ¬ bad.Satisfiable ∧ RowBound bad 3 ∧ bad.length ≤ n*2^120*120 ∧
      ∀ k, 2160000 * (3+k) < n → run k bad = none := by
  obtain ⟨bad,unsat,width,size,barrier⟩ := covered_expander_undecided n large
  refine ⟨bad,unsat,width,size,fun k enough => ?_⟩
  have same := max_eq_right (Nat.le_add_right 3 k)
  exact barrier (prepare bad) 3 k (prepare_width width) (prepare_sat bad).mp
    (prepare_rows le_rfl width) (by simpa only [same] using enough)

theorem every_fixed_depth_pipeline_incomplete (k : Nat) :
    ∃ bad : CNF Nat, RowBound bad 3 ∧ ¬ bad.Satisfiable ∧ run k bad = none := by
  let n := 2160000 * (3+k)+1
  obtain ⟨bad,unsat,width,_,miss⟩ := pipeline_expander_undecided n (by dsimp [n]; omega)
  exact ⟨bad,width,unsat,miss k (Nat.lt_succ_self _)⟩

end CanonicalResidual.ComponentCutLocalClosure
