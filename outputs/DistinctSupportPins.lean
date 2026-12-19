import DistinctSupports

/-! A finite gadget with distinct clause supports forces three variables to be false. -/
namespace DistinctSupportPins

open Cslib.Logic.PL DistinctSupports

private def row (x y z : Fin 8) (mask : Nat) : Clause (Fin 8) :=
  [(x, !mask.testBit 0), (y, !mask.testBit 1), (z, !mask.testBit 2)]

def pins : CNF (Fin 8) :=
  [row 1 2 7 7, row 1 3 7 2, row 1 5 6 2, row 1 6 7 3,
   row 2 3 6 3, row 2 4 6 6, row 2 4 7 4, row 2 5 7 2,
   row 2 6 7 7, row 3 4 6 6, row 3 5 7 2, row 4 6 7 5, row 5 6 7 0]

def excluded : Clause (Fin 8) := [(3, true), (4, true), (5, true)]

private def shapeCheck : Bool :=
  pins.all fun c => decide (c.length = 3 ∧ (support c).card = 3) &&
    pins.all (fun d => decide (support c = support d → c = d))

theorem pins_distinct : DistinctThree pins := by
  have check : shapeCheck = true := by decide
  refine ⟨?_, ?_⟩
  · intro c present
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check c present)).1
  · intro c cIn d dIn eq
    have pair := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check c cIn)).2
    exact (of_decide_eq_true (List.all_eq_true.mp pair d dIn)) eq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem exhaustive :
    ((LocalWitnessRepair.samples (List.finRange 8)).all
      fun a => !CNF.eval a (excluded :: pins)) = true := by decide

theorem contradictory_extension : ¬ CNF.Satisfiable (excluded :: pins) := by
  rintro ⟨a, model⟩
  obtain ⟨b, present, equal⟩ := LocalWitnessRepair.samples_complete (List.finRange 8) a
  have same : b = a := funext (fun i => equal i (List.mem_finRange _))
  have falsifies := List.all_eq_true.mp exhaustive b present
  simp [same, model] at falsifies

theorem pins_force (a : Fin 8 → Bool) (model : pins.eval a = true) :
    a 3 = false ∧ a 4 = false ∧ a 5 = false := by
  have fails : Clause.eval a excluded = false := by
    cases h : Clause.eval a excluded
    · rfl
    · apply False.elim
      apply contradictory_extension
      exact ⟨a, by simp [CNF.eval_cons, h, model]⟩
  simpa [excluded, Bool.or_eq_false_iff] using fails

def pinWitness (v : Fin 8) : Bool := v == 6

theorem witness_holds : pins.eval pinWitness = true := by decide

theorem pins_length : pins.length = 13 := rfl

end DistinctSupportPins

#print axioms DistinctSupportPins.pins_distinct
#print axioms DistinctSupportPins.pins_force
#print axioms DistinctSupportPins.witness_holds
