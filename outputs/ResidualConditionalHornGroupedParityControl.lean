import ResidualConditionalHornGroupedClosure
import ResidualPhaseK33Parity

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.ParityControl

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth.K33Parity (Vertex vertices)

set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

abbrev formula := ProjectionWidth.K33Parity.cnf
private abbrev plan := prepare formula

private def edges (v : Vertex) : List Nat := [v.1,v.2.1,v.2.2.1]

private def assigned (ps : Row) (e : Nat) : Bool := ps.any (fun l => l.1 == e)

private def on (ps : Row) (e : Nat) : Bool := ps.contains (e,true)

private def needsOne (ps : Row) (v : Vertex) : Bool :=
  (edges v).any (assigned ps) &&
    ((xor (xor (on ps v.1) (on ps v.2.1)) (on ps v.2.2.1)) != v.2.2.2)

private def witness (ps : Row) (e : Nat) : Bool :=
  on ps e || vertices.any (fun v =>
    needsOne ps v && ((edges v).find? (fun i => !assigned ps i)) == some e)

private theorem all_group_models : plan.2.1.all (fun g =>
    g.2.eval (witness (pins (layouts formula) g.1))) = true := by decide +kernel

theorem each_group_relaxation_satisfiable {g : Group} (listed : g ∈ plan.2.1) : g.2.Satisfiable :=
  ⟨_,List.all_eq_true.mp all_group_models g listed⟩

private theorem initial_empty : initial plan = [] := by decide +kernel

private theorem marked_empty : marked plan [] = [] := by
  unfold marked
  have none : ∀ g ∈ plan.2.1,rejects g [] = false := by
    intro g entry
    obtain ⟨a,model⟩ := each_group_relaxation_satisfiable entry
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp entry
    have yes : TwoSAT.solve (group formula (layouts formula) h).2 = true :=
      (TwoSAT.solve_eq_true_iff _).mpr ⟨cofactor_width formula _,⟨a,model⟩⟩
    simp [rejects,yes]
  rw [List.filter_eq_nil_iff.mpr (by exact fun g hg => by simp [none g hg])]
  rfl

theorem parity_close_empty : close plan = [] := by
  have fixed : step plan [] = [] := by simp [step,marked_empty,accepts]
  rw [close,after,initial_empty,Function.iterate_fixed fixed]

theorem parity_remains_unresolved : ¬ formula.Satisfiable ∧ attempt formula = none := by
  refine ⟨ProjectionWidth.K33Parity.unsatisfiable,?_⟩
  have gate : formula.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  have emptySat : TwoSAT.solve ([] : Rows) = true := by decide +kernel
  have still : FusionClosure.reduced formula [] = formula := by
    simp [FusionClosure.reduced,FusionClosure.remaining]
  have none : TwoTerminal.finishBinary formula = none := by decide +kernel
  simp [attempt,gate,parity_close_empty,finish,emptySat,still,none]

#print axioms each_group_relaxation_satisfiable
#print axioms parity_close_empty
#print axioms parity_remains_unresolved

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.ParityControl
