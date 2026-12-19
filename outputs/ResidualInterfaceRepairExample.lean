import ResidualInterfaceRepairSchedule

/-! The six-name phase selection failure is repaired by a witnessed one-literal edit. -/
namespace CanonicalResidual.InterfaceRepairs

open Finset Cslib.Logic.PL InterfaceSplit

private def leftRow : Row := {(0,true),(1,true),(2,true)}
private def rightRow : Row := {(3,true),(4,true),(5,true)}
private def crossing : Row := {(0,false),(3,false),(4,false)}
private def fixture : Key := {leftRow,rightRow,crossing}
private def side : Finset Nat := {0,1,2}

theorem extend_of_hits {f : Key} {p : Row} (consistent : ¬ Tautological p)
    (hits : ∀ r ∈ f, ¬ Disjoint r p) : InterfaceUnits.extend f p = p := by
  have fixed : ForwardKnowledge.Closed (InterfaceUnits.program f) p :=
    InterfaceUnits.closed_of_no_units consistent (by
      intro r known
      obtain ⟨q,source,away,_⟩ := Phase.mem_restrictPlan.mp known
      exact (hits q source away).elim)
  exact Finset.Subset.antisymm (ForwardKnowledge.close_least _ fixed (Finset.Subset.refl _))
    (InterfaceUnits.close_contains _ _)

private theorem edit_found : (trySplit 0 fixture side).isSome := by
  let g := localKey fixture side
  let h := localKey fixture (vars fixture \ side)
  let alternate : Row := {(0,false),(1,true),(2,true)}
  have left : g = {leftRow} := by decide
  have right : h = {rightRow} := by decide
  have seedL : SignedPlan.plan g = leftRow := by rw [left]; decide
  have seedR : SignedPlan.plan h = rightRow := by rw [right]; decide
  have markedL : InterfaceUnits.marks g = leftRow := by
    unfold InterfaceUnits.marks
    rw [seedL]
    apply extend_of_hits (by decide)
    rw [left]
    decide
  have markedR : InterfaceUnits.marks h = rightRow := by
    unfold InterfaceUnits.marks
    rw [seedR]
    apply extend_of_hits (by decide)
    rw [right]
    decide
  have miss : missed fixture side leftRow rightRow = {crossing} := by decide
  have first : firstMiss fixture side leftRow rightRow = some (InterfaceUnits.ordered crossing) := by
    unfold firstMiss
    rw [miss]
    simp [InterfaceUnits.rows,InterfaceUnits.ordered]
    rfl
  have picked : (alternate,rightRow) ∈ offers fixture side := by
    show (alternate,rightRow) ∈ (match firstMiss fixture side (InterfaceUnits.marks g) (InterfaceUnits.marks h) with
     | none => [(InterfaceUnits.marks g,InterfaceUnits.marks h)]
     | some r => r.filterMap (proposal g h side (InterfaceUnits.marks g) (InterfaceUnits.marks h)))
    rw [markedL,markedR,first]
    apply List.mem_filterMap.mpr
    refine ⟨(0,false),InterfaceUnits.ordered_mem.mpr (by decide),?_⟩
    have on : (0 : Nat) ∈ side := by decide
    have active : (0 : Nat) ∈ vars g := by rw [left]; decide
    have flip : pin leftRow (0,false) = alternate := by decide
    have closed : InterfaceUnits.extend g alternate = alternate := by
      apply extend_of_hits (by decide)
      rw [left]
      decide
    simp [proposal,on,active,seedL,flip,closed]
  have yes : checkPair 0 fixture side alternate rightRow = some (∅,∅) := by
    have covered : CrossCovered fixture side alternate rightRow := by decide
    have acceptL : Phase.check 0 g alternate = some ∅ := by rw [left]; decide
    have acceptR : Phase.check 0 h rightRow = some ∅ := by rw [right]; decide
    unfold checkPair
    rw [ite_eq_left covered]
    change (Phase.check 0 g alternate).bind (fun g' => (Phase.check 0 h rightRow).map (fun h' => (g',h'))) = _
    simp [acceptL,acceptR]
  cases found : trySplit 0 fixture side with
  | some _ => rfl
  | none =>
    have skip := List.findSome?_eq_none_iff.mp found (alternate,rightRow) picked
    change checkPair 0 fixture side alternate rightRow = none at skip
    rw [yes] at skip
    nomatch skip

theorem repairs_original_gap : ∃ (f : Key) (L : Finset Nat), L = cone f 0 1 true ∧
    trialWith InterfaceUnits.marks 0 f L = none ∧ (trySplit 0 f L).isSome := by
  refine ⟨fixture,side,by decide,?_,edit_found⟩
  let g := localKey fixture side
  let h := localKey fixture (vars fixture \ side)
  have left : g = {leftRow} := by decide
  have right : h = {rightRow} := by decide
  have mL : InterfaceUnits.marks g = leftRow := by
    unfold InterfaceUnits.marks
    rw [left,show SignedPlan.plan ({leftRow} : Key) = leftRow by decide]
    exact extend_of_hits (by decide) (by decide)
  have mR : InterfaceUnits.marks h = rightRow := by
    unfold InterfaceUnits.marks
    rw [right,show SignedPlan.plan ({rightRow} : Key) = rightRow by decide]
    exact extend_of_hits (by decide) (by decide)
  have uncovered : ¬ CrossCovered fixture side leftRow rightRow := by decide
  unfold trialWith
  change (if CrossCovered fixture side (InterfaceUnits.marks g) (InterfaceUnits.marks h) then _ else none) = none
  rw [mL,mR,ite_eq_right uncovered]

end CanonicalResidual.InterfaceRepairs

#print axioms CanonicalResidual.InterfaceRepairs.repairs_original_gap
