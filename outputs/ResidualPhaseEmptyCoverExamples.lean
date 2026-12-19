import ResidualPhaseEmptyCoverNative

namespace CanonicalResidual.ProjectionWidth.GuardCover.EmptyCover

open Cslib.Logic.PL

private def satisfiableInput : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def unsatisfiableInput : CNF Nat :=
  [[(0,true),(0,true),(0,true)],[(0,false),(0,false),(0,false)]]

theorem example_has_gap :
    Misses (image satisfiableInput) ∧ ∀ a,
      (exactBinary satisfiableInput).eval a = true ↔ Unate.model (phases satisfiableInput) a := by
  refine ⟨(image_misses _ ?_).mpr ⟨fun _ => true,rfl⟩,exactBinary_spec _⟩
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  decide

theorem example_is_complete : ¬ Misses (image unsatisfiableInput) := by
  have width : ∀ c ∈ unsatisfiableInput, c.length = 3 := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · decide
    · obtain rfl := List.mem_singleton.mp hc
      decide
  intro gap
  obtain ⟨a,h⟩ := (image_misses _ width).mp gap
  cases v : a 0 <;>
    simp [unsatisfiableInput,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,v] at h

end CanonicalResidual.ProjectionWidth.GuardCover.EmptyCover
