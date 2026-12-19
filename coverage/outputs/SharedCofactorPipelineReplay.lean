import SharedCofactorPipeline
import SharedCofactorSearchReplay

namespace CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture

open Cslib.Logic.PL SemanticSupport

theorem first_pipeline_step :
    Pipeline.advance (Pipeline.start formula) = Pipeline.start (folded part) := by
  simp [Pipeline.advance, Pipeline.start, Pipeline.stage, normalized_id, actual_368,
    automatically_finds]

/-- The two appended rows are the old binary clause and the first old
ternary clause, the latter with its literals in a different order. -/
theorem folded_eval_old (a : Nat → Bool) :
    (folded part).eval a = FourColumnDisjointExceptions.formula.eval a := by
  let first : Clause Nat := [(0,true),(1,true),(2,true)]
  let extra : Clause Nat := [(1,true),(0,true),(2,true)]
  have expanded : folded part = FourColumnDisjointExceptions.formula ++ [shared, extra] := by
    decide +kernel
  have firstSeen : first ∈ FourColumnDisjointExceptions.formula := by decide +kernel
  have sharedSeen : shared ∈ FourColumnDisjointExceptions.formula := by decide +kernel
  have swap : extra.eval a = first.eval a := by
    simp [first, extra, Clause.eval_cons, Bool.or_left_comm]
  rw [expanded, CNF.eval_append]
  cases model : FourColumnDisjointExceptions.formula.eval a with
  | false => simp
  | true =>
    have all := (CNF.eval_eq_true_iff ..).mp model
    have sharedHolds := all shared sharedSeen
    have extraHolds := swap.trans (all first firstSeen)
    simp [CNF.eval_cons, sharedHolds, extraHolds]

theorem folded_sat_old :
    (folded part).Satisfiable ↔ FourColumnDisjointExceptions.formula.Satisfiable :=
  exists_congr fun a => by rw [folded_eval_old a]

theorem folded_certified_by_old_core :
    DirectRecognition.normalizedSolve 0 FourColumnDisjointExceptions.formula = some true ∧
      (folded part).Satisfiable := by
  have answer := FourColumnDisjointExceptions.four_row_core_answers
  exact ⟨answer, folded_sat_old.mpr ((DirectRecognition.normalized_sound answer).mp rfl).2⟩

end CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture
