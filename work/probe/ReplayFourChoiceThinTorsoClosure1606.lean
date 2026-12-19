import ResidualFourChoiceThinTorsoSerial

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso.Tests

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso

def demand (odd : Bool) (a : Choice) : Bool :=
  if odd then a == (true,true) else a == (false,true)

def pairedLevels (depth : Nat) (ban : Bool) : Edges (2*(depth+1)) := fun i j a b =>
  let levelI := i.val / 2
  let levelJ := j.val / 2
  if i = j ∧ levelI = 0 then !a.2 && !b.2
  else if i.val + 1 = j.val ∧ levelI = levelJ then
    a.2 || b.2 || (!(ban && decide (levelI = depth)) && a.1 == b.1)
  else if levelI + 1 = levelJ then a.1 == demand (decide (i.val % 2 = 1)) b
  else true

theorem pairedLevels_model (depth : Nat) : original (pairedLevels depth false) (fun _ => (false,false)) := by
  intro i j
  simp [pairedLevels,demand]

private theorem equal_ordinary {a b : Choice} (ha : a.2 = false) (hb : b.2 = false)
    (edge : (a.2 || b.2 || a.1 == b.1) = true) : a.1 = b.1 := by
  simpa [ha,hb] using edge

private theorem ordinary {a : Choice} (h : demand false a = demand true a) : a.2 = false := by
  obtain ⟨a,b⟩ := a
  cases a <;> cases b <;> simp_all [demand]

theorem twoWaves_ban_unsat : ¬ ∃ w, original (pairedLevels 2 true) w := by
  rintro ⟨w,model⟩
  have neat0 : (w 0).2 = false := by
    have h := model 0 0
    change (!(w 0).2 && !(w 0).2) = true at h
    simpa using h
  have neat1 : (w 1).2 = false := by
    have h := model 1 1
    change (!(w 1).2 && !(w 1).2) = true at h
    simpa using h
  have same01 : (w 0).1 = (w 1).1 := by
    have h := model 0 1
    change ((w 0).2 || (w 1).2 || (w 0).1 == (w 1).1) = true at h
    exact equal_ordinary neat0 neat1 h
  have force1 (j : Fin 6) (which : j = 2 ∨ j = 3) :
      demand false (w j) = demand true (w j) := by
    have low : (w 0).1 = demand false (w j) := by
      have h := model 0 j
      rcases which with rfl | rfl <;>
        exact beq_iff_eq.mp (show ((w 0).1 == demand false (w _)) = true from h)
    have high : (w 1).1 = demand true (w j) := by
      have h := model 1 j
      rcases which with rfl | rfl <;>
        exact beq_iff_eq.mp (show ((w 1).1 == demand true (w _)) = true from h)
    exact low.symm.trans (same01.trans high)
  have neat2 := ordinary (force1 2 (Or.inl rfl))
  have neat3 := ordinary (force1 3 (Or.inr rfl))
  have same23 : (w 2).1 = (w 3).1 := by
    have h := model 2 3
    change ((w 2).2 || (w 3).2 || (w 2).1 == (w 3).1) = true at h
    exact equal_ordinary neat2 neat3 h
  have force2 (j : Fin 6) (which : j = 4 ∨ j = 5) :
      demand false (w j) = demand true (w j) := by
    have low : (w 2).1 = demand false (w j) := by
      have h := model 2 j
      rcases which with rfl | rfl <;>
        exact beq_iff_eq.mp (show ((w 2).1 == demand false (w _)) = true from h)
    have high : (w 3).1 = demand true (w j) := by
      have h := model 3 j
      rcases which with rfl | rfl <;>
        exact beq_iff_eq.mp (show ((w 3).1 == demand true (w _)) = true from h)
    exact low.symm.trans (same23.trans high)
  have neat4 := ordinary (force2 4 (Or.inl rfl))
  have neat5 := ordinary (force2 5 (Or.inr rfl))
  have h := model 4 5
  change ((w 4).2 || (w 5).2 || (false && (w 4).1 == (w 5).1)) = true at h
  simp [neat4,neat5] at h

def observe {n : Nat} : Nat → Edges n → List Nat
  | 0, edges => [remaining edges]
  | k+1, edges =>
    let table := prepare edges
    if table.1 then
      let reduced := lookup (table.2 ())
      remaining edges :: observe k reduced
    else [remaining edges]

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso.Tests

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso

#print axioms wideSet_mem
#print axioms remaining_le
#print axioms projected_diagonal
#print axioms projected_one_choice
#print axioms projected_touches_inner
#print axioms projected_supports
#print axioms projected_wide_subset
#print axioms projected_remaining_le
#print axioms ready_after_projection
#print axioms ready_after_non_decrease
#print axioms closeFuel_succ
#print axioms closeFuel_none
#print axioms closeFuel_preserves
#print axioms closeFuel_fixed
#print axioms saturate_fixed
#print axioms saturate_models
#print axioms ready_no_wide_sat
#print axioms solveSaturated_exact
#print axioms solveCascade_exact
#print axioms solveCascade_split_exact
#print axioms Tests.pairedLevels_model
#print axioms Tests.twoWaves_ban_unsat

#print axioms Serial.chain_inner
#print axioms Serial.chain_frame_live
#print axioms Serial.chain_projects_next
#print axioms Serial.chain_progress
#print axioms Serial.chain_closeFuel
#print axioms Serial.chain_next_wide
#print axioms Serial.chain_remaining_initial
#print axioms Serial.chain_saturates
#print axioms Serial.chain_needs_all_rounds

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso

