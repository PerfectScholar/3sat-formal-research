import ResidualInterfaceUnitSide

/-! Closing the chosen marks cannot discover a different successful phase. -/
namespace CanonicalResidual.InterfaceUnits

open Finset Cslib.Logic.PL InterfaceSplit

private def leftRow : Row := {(0,true),(1,true),(2,true)}
private def rightRow : Row := {(3,true),(4,true),(5,true)}
private def crossingRow : Row := {(0,false),(3,false),(4,false)}
private def fixture : Key := {leftRow,rightRow,crossingRow}
private def side : Finset Nat := {0,1,2}

private theorem no_extra_marks {f : Key} {p : Row} (seed : SignedPlan.plan f = p)
    (consistent : ¬ Tautological p) (gone : Phase.restrictPlan f p = ∅) : marks f = p := by
  unfold marks
  rw [seed]
  have stable : ForwardKnowledge.Closed (program f) p := closed_of_no_units consistent (by simp [gone])
  exact Finset.Subset.antisymm (ForwardKnowledge.close_least _ stable (Finset.Subset.refl _)) (close_contains _ _)

private theorem fixed_seed : trialWith marks 0 fixture side = none := by
  have l : localKey fixture side = {leftRow} := by decide
  have r : localKey fixture (vars fixture \ side) = {rightRow} := by decide
  have mL : marks ({leftRow} : Key) = leftRow := no_extra_marks (by decide) (by decide) (by decide)
  have mR : marks ({rightRow} : Key) = rightRow := no_extra_marks (by decide) (by decide) (by decide)
  have denied : ¬ CrossCovered fixture side leftRow rightRow := by decide
  simp only [trialWith,l,r,mL,mR,denied,ite_false]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem phase_selection_gap :
    ∃ (f : Key) (L : Finset Nat) (p q : Row),
      L = cone f 0 1 true ∧ trialWith marks 0 f L = none ∧
      ¬ Disjoint crossingRow (p ∪ q) ∧ CrossCovered f L p q ∧
      Phase.check 0 (localKey f L) p = some ∅ ∧
      Phase.check 0 (localKey f (vars f \ L)) q = some ∅ := by
  let alternative : Row := {(0,false),(1,true),(2,true)}
  exact ⟨fixture,side,alternative,rightRow,by decide,fixed_seed,by decide,by decide,by decide,by decide⟩

theorem consequences_of_this_phase_cannot_cover {p q : Row}
    (left : ∀ a : Nat → Bool, Holds a (localKey fixture side) →
      (∀ l ∈ SignedPlan.plan (localKey fixture side), a l.1 = l.2) → ∀ l ∈ p, a l.1 = l.2)
    (right : ∀ a : Nat → Bool, Holds a (localKey fixture (vars fixture \ side)) →
      (∀ l ∈ SignedPlan.plan (localKey fixture (vars fixture \ side)), a l.1 = l.2) → ∀ l ∈ q, a l.1 = l.2) :
    ¬ CrossCovered fixture side p q := by
  intro cover
  let allTrue : Nat → Bool := fun _ => true
  have first := left allTrue (by unfold Holds; decide) (by decide)
  have last := right allTrue (by unfold Holds; decide) (by decide)
  obtain ⟨l,old,known⟩ := Finset.not_disjoint_iff.mp (cover crossingRow (by decide))
  have positive : true = l.2 := (Finset.mem_union.mp known).elim (first l) (last l)
  have negative : l.2 = false := by
    simp only [crossingRow,Finset.mem_insert,Finset.mem_singleton] at old
    rcases old with rfl | rfl | rfl <;> rfl
  rw [negative] at positive
  contradiction

end CanonicalResidual.InterfaceUnits

#print axioms CanonicalResidual.InterfaceUnits.phase_selection_gap
#print axioms CanonicalResidual.InterfaceUnits.consequences_of_this_phase_cannot_cover
