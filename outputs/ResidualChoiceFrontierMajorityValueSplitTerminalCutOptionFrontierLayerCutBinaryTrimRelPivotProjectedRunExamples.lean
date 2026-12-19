import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedRun
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
attribute [local irreducible] core check project

private def held : CNF Nat := [[(4,false)],[(6,true)],[(8,true)]]

def mixed : State :=
  ([[(5,false),(2,true)],[(5,true),(2,true)]] ++ held,[(3,2,4),(3,6,8)])

def dropped : State := (held,mixed.2)

private theorem mixed_width : Width mixed := by
  intro r present
  simp only [mixed,held,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem dropped_width : Width dropped := by
  intro r present
  simp only [dropped,held,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl <;> decide

private theorem boardModel (a : Nat → Bool) :
    mixed.1.eval a = true ↔ a 2 = true ∧ a 4 = false ∧ a 6 = true ∧ a 8 = true := by
  cases choose : a 5 <;>
    simp [mixed,held,CNF.eval_cons,CNF.eval_nil,Cslib.Logic.PL.Clause.eval_cons,
      Cslib.Logic.PL.Clause.eval_nil,Literal.eval,choose]

private theorem mixed3 : CanErase mixed 3 := by
  intro a evidence
  obtain ⟨v,board⟩ := evidence
  have bits := (boardModel (Function.update a 3 v)).mp board
  simp only [Function.update_of_ne (by decide : 2 ≠ 3),Function.update_of_ne (by decide : 4 ≠ 3),
    Function.update_of_ne (by decide : 6 ≠ 3),Function.update_of_ne (by decide : 8 ≠ 3)] at bits
  have retained : mixed.1.eval (Function.update a 3 true) = true := by
    apply (boardModel _).mpr
    simpa only [Function.update_of_ne (by decide : 2 ≠ 3),Function.update_of_ne (by decide : 4 ≠ 3),
      Function.update_of_ne (by decide : 6 ≠ 3),Function.update_of_ne (by decide : 8 ≠ 3)] using bits
  refine ⟨true,retained,fun r present => ?_⟩
  change r ∈ [(3,2,4),(3,6,8)] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl
  · exact .inl (by simp [bits.1])
  · exact .inl (by simp [bits.2.2.1])

private theorem mixed5 : CanErase mixed 5 := by
  intro a facts
  obtain ⟨v,checked⟩ := facts
  exact ⟨v,checked,fun _ used => (List.not_mem_nil used).elim⟩

theorem two_initial_moves : check mixed 3 = true ∧ check mixed 5 = true :=
  ⟨(check_exact mixed_width _).mpr mixed3,(check_exact mixed_width _).mpr mixed5⟩

theorem mixed_projection_keeps_move : check (advance mixed 5) 3 = true := by
  have initial := (represented_ready (represents_start mixed) 3).mp mixed3
  have after := represents_advance (represents_start mixed) 5
  exact (check_exact (advance_width mixed_width 5) 3).mpr ((represented_ready after 3).mpr
    (ready_mono (Finset.empty_subset _) initial))

theorem mixed_naive_deletion_loses_move : check dropped 3 = false := by
  apply Bool.eq_false_iff.mpr
  intro accepts
  let a (v : Nat) := v == 6 || v == 8
  obtain ⟨v,_,found⟩ := ((check_exact dropped_width _).mp accepts) a ⟨false,by decide⟩
  cases v
  · have failure := found (3,6,8) (by decide)
    change false = true ∨ false = true at failure
    exact failure.elim Bool.noConfusion Bool.noConfusion
  · have failure := found (3,2,4) (by decide)
    change true = false ∨ true = false at failure
    exact failure.elim Bool.noConfusion Bool.noConfusion

theorem mixed_orders_same_condition :
    (advance (advance mixed 5) 3).2 = (advance (advance mixed 3) 5).2 ∧
    ∀ a : Nat → Bool,(advance (advance mixed 5) 3).1.eval a =
      (advance (advance mixed 3) 5).1.eval a := by
  have first := represents_advance (represents_advance (represents_start mixed) 5) 3
  have second := represents_advance (represents_advance (represents_start mixed) 3) 5
  have order : (insert 3 (insert 5 (∅ : Finset Nat))) = insert 5 (insert 3 ∅) := by decide
  rw [order] at first
  exact ⟨first.1.trans second.1.symm,fun a => Bool.eq_iff_iff.mpr ((first.2 a).trans (second.2 a).symm)⟩

theorem old_order_query_decided : solve 0 Frozen.orderControl = some true := by
  obtain ⟨gone,trace,_⟩ := core_history (initial_width Frozen.orderControl)
  have raw : (normalize Frozen.orderControl).1.2 = [] := by
    have sub : (core (initial Frozen.orderControl)).1.2.Sublist (initial Frozen.orderControl).2 :=
      history_rows trace
    have initialRows : (initial Frozen.orderControl).2 = [] := old_order_raw_empty
    rw [initialRows] at sub
    unfold normalize
    exact List.eq_nil_of_sublist_nil sub
  have value : solve 0 Frozen.orderControl = some (TwoSAT.solve (normalize Frozen.orderControl).1.1) := by
    simp [solve,raw]
  have accepts := (solve_sound value).mpr Frozen.order_control_pinned
  exact accepts ▸ value

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected
