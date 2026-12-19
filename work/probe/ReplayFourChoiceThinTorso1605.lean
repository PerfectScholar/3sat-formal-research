import ResidualFourChoiceThinTorsoProjection

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso.Tests

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso

def challenges (contradict : Bool) : Edges 3 := fun i j a b =>
  if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then !a.2 && !b.2
  else if i = 1 ∧ j = 2 then a.1 == b.1
  else if i = 0 ∧ j = 1 then (a == (false,false)) == b.1
  else if i = 0 ∧ j = 2 then (if contradict then !(a == (false,false)) else a == (false,true)) == b.1
  else true

def allSingleSupports {n : Nat} (edges : Edges n) : Prop :=
  ∀ i (a : Choice), edges i i a a = true →
    ∀ j, ∃ b : Choice, edges j j b b = true ∧ edges i j a b = true ∧ edges j i b a = true

theorem challenges_keep_local_support :
    allSingleSupports (challenges false) ∧ allSingleSupports (challenges true) := by
  unfold allSingleSupports
  decide +kernel

theorem challenge_sat : ∃ w, original (challenges false) w := by
  refine ⟨fun i => if i = 0 then (true,false) else (false,false),?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem challenge_unsat : ¬ ∃ w, original (challenges true) w := by
  rintro ⟨w,model⟩
  have left : (w 0 == (false,false)) = (w 1).1 := by
    have h := model 0 1
    change ((w 0 == (false,false)) == (w 1).1) = true at h
    exact beq_iff_eq.mp h
  have right : (!(w 0 == (false,false))) = (w 2).1 := by
    have h := model 0 2
    change ((!(w 0 == (false,false))) == (w 2).1) = true at h
    exact beq_iff_eq.mp h
  have wire : (w 1).1 = (w 2).1 := by
    have h := model 1 2
    change ((w 1).1 == (w 2).1) = true at h
    exact beq_iff_eq.mp h
  have conflict := left.trans (wire.trans right.symm)
  cases h : (w 0 == (false,false)) <;> simp [h] at conflict

def separated : Edges 4 := fun i j a b =>
  if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then !a.2 && !b.2
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then a.1 == b.1
  else true

theorem separated_wide_choices_extend_alone :
    (menu (projected separated) 0).length = 4 ∧ (menu (projected separated) 3).length = 4 := by
  decide +kernel

theorem separated_learns_novel_pair :
    separated 0 3 (false,false) (true,false) = true ∧
      projected separated 0 3 (false,false) (true,false) = false ∧
      projected separated 0 3 (false,false) (false,true) = true := by
  decide +kernel

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso.Tests

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso

#print axioms menu_contains
#print axioms inner_exact
#print axioms choiceAt_covers
#print axioms mem_bits
#print axioms frame_width
#print axioms frame_eval
#print axioms packet_fits
#print axioms fits_frame
#print axioms check_components
#print axioms check_packets
#print axioms frame_count
#print axioms packet_count
#print axioms cross_pair_count
#print axioms projected_menu_visible
#print axioms projected_models
#print axioms projected_sat
#print axioms frame_rejects
#print axioms solveThin_exact
#print axioms solveAfterTransport_exact
#print axioms solveAfterTransport_split_exact
#print axioms Tests.challenges_keep_local_support
#print axioms Tests.challenge_sat
#print axioms Tests.challenge_unsat
#print axioms Tests.separated_wide_choices_extend_alone
#print axioms Tests.separated_learns_novel_pair

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso

