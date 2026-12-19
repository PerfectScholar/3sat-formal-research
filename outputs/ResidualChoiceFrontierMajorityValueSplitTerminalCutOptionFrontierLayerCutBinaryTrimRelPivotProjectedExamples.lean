import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjected
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotFrozenExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

open Cslib.Logic.PL

set_option maxHeartbeats 1450000

def control (closed : Bool) : State :=
  ([[(2,false)]] ++ if closed then [[(3,false)]] else [],[(2,3,4)])

private theorem control_width (closed : Bool) : Width (control closed) := by
  intro r hr
  cases closed
  · change r ∈ [[(2,false)]] at hr
    obtain rfl := List.mem_singleton.mp hr
    decide
  · change r ∈ [[(2,false)],[(3,false)]] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> decide

private theorem local_star (closed : Bool) : Pivot.incident (control closed).2 2 = [(2,3,4)] := by
  cases closed <;> rfl

theorem control_yes : check (control true) 2 = true := by
  apply (check_exact (control_width _) _).mpr
  intro a board
  obtain ⟨value,good⟩ := board
  change CNF.eval (Function.update a 2 value) [[(2,false)],[(3,false)]] = true at good
  have values : value = false ∧ a 3 = false := by
    simpa [CNF.eval_cons,CNF.eval_nil,Cslib.Logic.PL.Clause.eval_cons,Cslib.Logic.PL.Clause.eval_nil,
      Literal.eval,Function.update_of_ne (by decide : 3 ≠ 2)] using good
  refine ⟨value,good,?_⟩
  rw [local_star]
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact .inl (by simp [values.1,values.2])

theorem control_no : check (control false) 2 = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  let a : Nat → Bool := fun _ => true
  have base : ∃ v, (control false).1.eval (Function.update a 2 v) = true :=
    ⟨false,by decide⟩
  obtain ⟨v,known,star⟩ := ((check_exact (control_width _) _).mp accepted) a base
  have bit : v = false := by
    simpa [control,CNF.eval_cons,CNF.eval_nil,Cslib.Logic.PL.Clause.eval_cons,
      Cslib.Logic.PL.Clause.eval_nil,Literal.eval] using known
  subst v
  have bad := star (2,3,4) (by rw [local_star]; simp)
  change false = true ∨ false = true at bad
  exact bad.elim Bool.noConfusion Bool.noConfusion

theorem same_raw_star : (control true).2 = (control false).2 := rfl

theorem raw_star_was_free : Pivot.accepts (Pivot.incident (control false).2 2) 2 = true := by decide

theorem projected_seed_retains_unit :
    ∀ a : Nat → Bool,
      (project (seed (exterior Frozen.orderControl 3)) 5).eval a = true → a 2 = true := by
  intro a good
  obtain ⟨v,witness⟩ := (project_exact ..).mp good
  have value := Frozen.third_context_loses_unit.1 (Function.update a 5 v) witness
  simpa only [Function.update_of_ne (by decide : 2 ≠ 5)] using value

def oldOrderInput : State := initial Frozen.orderControl

theorem old_order_raw_empty : oldOrderInput.2 = [] := by decide

theorem old_order_pivots_checked :
    check oldOrderInput 5 = true ∧ check (advance oldOrderInput 5) 3 = true := by
  have first : Width oldOrderInput := initial_width _
  constructor
  · apply (check_exact first _).mpr
    intro a base
    obtain ⟨v,witness⟩ := base
    exact ⟨v,witness,by simp [old_order_raw_empty,Pivot.incident,SignedSharing.Source]⟩
  · apply (check_exact (advance_width first 5) _).mpr
    intro a base
    obtain ⟨v,witness⟩ := base
    exact ⟨v,witness,by simp [advance,old_order_raw_empty,Pivot.erase,Pivot.incident,SignedSharing.Source]⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected
