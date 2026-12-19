import ResidualSplitPathComponentPeel
import ResidualSemanticSupportParityCatalogExamples

namespace CanonicalResidual.SemanticSupport.SplitPath.ComponentPeel.Controls

open Cslib.Logic.PL Cslib.Complexity

private def ports : List Nat := [17,2,105,31]
private def source : CNF Nat := ParityCatalog.block ports false ++ ParityCatalog.block ports true
private def pristine : CNF Nat := toThreeSAT source
private def link : Nat := (SplitPath.candidates pristine).headD 0

private def positiveSide : CNF Nat :=
  [[(link,true),(1000,true),(2000,true)],
   [(link,true),(2000,false),(3000,false)],
   [(link,true),(3000,true),(1000,false)]]

private def oppositeSide : CNF Nat :=
  [[(link,true),(1000,false),(2000,false)],
   [(link,true),(2000,true),(3000,true)],
   [(link,true),(3000,false),(1000,true)]]

private def cycle : CNF Nat := positiveSide ++ pristine
private def doubled : CNF Nat := oppositeSide ++ cycle

private def unguarded : CNF Nat :=
  ((SplitPath.candidates pristine).map fun v => [(1000,true),(v,true),(2000,false)]) ++ pristine

set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

theorem previous_control_is_pure : PureSweep.sweep unguarded = pristine := by
  decide +kernel

theorem cycle_survives_pure_and_subsumption :
    PureSweep.sweep cycle = cycle ∧ (Subsumption.clean cycle).length = cycle.length := by
  decide +kernel

theorem disjoint_selection_keeps_split_rows : reduced cycle = pristine := by
  decide +kernel

private theorem pristine_rejected : SplitPath.attempt pristine = some false := by
  decide +kernel

theorem cycle_strictly_extends_entry :
    Subsumption.attempt cycle = none ∧ attempt cycle = some false := by
  exact ⟨by decide +kernel,attempt_of_reduced_reject (by
    rw [disjoint_selection_keeps_split_rows]
    exact Subsumption.attempt_extends pristine_rejected)⟩

theorem degree_two_limit :
    Subsumption.attempt doubled = none ∧ attempt doubled = none := by
  have same : reduced doubled = doubled := by decide +kernel
  have prior : Subsumption.attempt doubled = none := by decide +kernel
  exact ⟨prior,by simp [attempt,prior,same]⟩

theorem doubled_noise_has_exterior_independent_model (a : Nat → Bool) :
    ∃ b : Nat → Bool, (∀ v ∉ ([1000,2000,3000] : List Nat), b v = a v) ∧
      (oppositeSide ++ positiveSide).eval b = true := by
  let b (v : Nat) := if v = 1000 ∨ v = 3000 then true else if v = 2000 then false else a v
  refine ⟨b,fun v off => ?_,?_⟩
  · have h : v ≠ 1000 ∧ v ≠ 2000 ∧ v ≠ 3000 := by simpa using off
    simp [b,h.1,h.2.1,h.2.2]
  · simp [CNF.eval,Clause.eval,Literal.eval,positiveSide,oppositeSide,b]

theorem degree_two_limit_unsatisfiable : ¬ doubled.Satisfiable := by
  intro ⟨a,model⟩
  have yes := (CNF.eval_eq_true_iff ..).mp model
  have m : pristine.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    yes r (List.mem_append_right _ (List.mem_append_right _ hr))
  exact Bool.noConfusion ((SplitPath.attempt_sound pristine_rejected).mpr ⟨a,m⟩)

end CanonicalResidual.SemanticSupport.SplitPath.ComponentPeel.Controls
