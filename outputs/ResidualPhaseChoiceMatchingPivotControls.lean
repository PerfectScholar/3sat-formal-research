import ResidualPhaseChoiceMatchingPivot
import ResidualPhaseChoiceTripleExtensionBarrier
import ResidualPhaseChoiceTripleExtensionControls

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPivot.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 7000000
set_option maxRecDepth 13000

private def pivot : Domain := ([(0,true),(1,true)],0)
private def palette : Clause Nat := [(0,true),(1,true),(2,true),(3,true)]
private def domains : List Domain := pivot :: ([1,2,3,4].map fun i => (palette,i))

private def fitDirected (relaxed : Bool) (a b : Choice) : Bool :=
  if a.1 == 0 && b.1 != 0 then
    if a.2.1 == 0 then (b.2.1 != 0) && !(b.1 == 1 && b.2.1 == 1)
    else if relaxed && b.1 == 2 then true
    else (b.2.1 != 1) && !(b.1 == 2 && b.2.1 == 0)
  else if a.1 != 0 && b.1 != 0 && a.1 != b.1 then a.2.1 != b.2.1 else true

def guarded (relaxed : Bool) : State :=
  let cs := options domains
  (domains,cs.flatMap fun a =>
    (cs.filter fun b => fitDirected relaxed a b && fitDirected relaxed b a).map (a,·))

private theorem guarded_unique (relaxed : Bool) : Unique (guarded relaxed) := by
  change [0,1,2,3,4].Nodup
  decide

theorem strict_global_declines : matchAttempt (guarded false) = none := by decide +kernel

theorem relaxed_global_declines : matchAttempt (guarded true) = none := by decide +kernel

theorem strict_two_branches_refuted : branchAnswers (guarded false) pivot = [some false,some false] := by
  decide +kernel

theorem relaxed_second_branch_decides : branchAnswers (guarded true) pivot = [some false,some true] := by
  decide +kernel

theorem strict_solver_refutes : follow (guarded false) = some true := by
  have branch : split (guarded false) pivot = some false := by
    simp [split,strict_two_branches_refuted,summarize]
  have first : pivotAttempt (guarded false) = some false := by
    unfold pivotAttempt
    change (pivot :: _).findSome? (split (guarded false)) = _
    simp [branch]
  simp [follow,attempt,strict_global_declines,first]

theorem relaxed_solver_accepts : follow (guarded true) = some false := by
  have branch : split (guarded true) pivot = some true := by
    simp [split,relaxed_second_branch_decides,summarize]
  have first : pivotAttempt (guarded true) = some true := by
    unfold pivotAttempt
    change (pivot :: _).findSome? (split (guarded true)) = _
    simp [branch]
  simp [follow,attempt,relaxed_global_declines,first]

theorem guarded_comparison :
    ¬ Model (guarded false) ∧ Model (guarded true) := by
  refine ⟨(follow_exact (guarded_unique false) strict_solver_refutes).mp rfl,?_⟩
  by_contra no
  exact Bool.false_ne_true ((follow_exact (guarded_unique true) relaxed_solver_accepts).mpr no)

theorem four_color_clique_decides : follow TripleExtension.Barrier.fourColorClique = some true := by
  have found : matchAttempt TripleExtension.Barrier.fourColorClique = some false := by decide +kernel
  simp [follow,attempt,found]

theorem shifted_clique_matching_declines : matchAttempt TwoSupport.Barrier.shiftedClique = none := by
  decide +kernel

private abbrev Coord := Nat × Nat
private abbrev Certificate := Coord × Coord × Coord × Coord

private def atChoice (p : Coord) : Choice := (p.1,p.2,true)

/-! One incompatible chain with compatible endpoints per surviving subproblem. -/
private def shiftedCertificates : List Certificate := [
  ((0,0),(1,1),(4,1),(3,1)), ((0,1),(1,0),(4,0),(3,0)), ((0,2),(1,0),(2,0),(4,1)),
  ((1,0),(0,1),(2,1),(3,0)), ((1,1),(0,0),(2,0),(3,1)), ((1,2),(0,0),(2,0),(3,1)),
  ((2,0),(0,1),(1,1),(3,0)), ((2,1),(0,0),(1,0),(3,1)), ((2,2),(0,0),(1,0),(3,1)),
  ((3,0),(0,1),(4,1),(2,0)), ((3,1),(0,0),(4,0),(2,1)), ((3,2),(0,0),(2,0),(4,1)),
  ((4,0),(0,1),(3,1),(2,0)), ((4,1),(0,0),(3,0),(2,1)), ((4,2),(0,0),(1,0),(3,1))]

private def verifiedPin (d : Domain) (x : Literal Nat) (e : Certificate) : Bool :=
  (offer d x == atChoice e.1) &&
  triangle (pin TwoSupport.Barrier.shiftedClique (d,x))
    (atChoice e.2.1) (atChoice e.2.2.1) (atChoice e.2.2.2)

private theorem certificates_valid :
    TwoSupport.Barrier.shiftedClique.1.all (fun d =>
      d.1.all (fun x => shiftedCertificates.any (verifiedPin d x))) = true := by
  decide +kernel

theorem shifted_pin_has_obstruction {d : Domain} (hd : d ∈ TwoSupport.Barrier.shiftedClique.1)
    {x : Literal Nat} (hx : x ∈ d.1) :
    ∃ a b c, triangle (pin TwoSupport.Barrier.shiftedClique (d,x)) a b c = true := by
  have here := List.all_eq_true.mp (List.all_eq_true.mp certificates_valid d hd) x hx
  obtain ⟨e,_,proof⟩ := List.any_eq_true.mp here
  exact ⟨_,_,_,(Bool.and_eq_true_iff.mp proof).2⟩

theorem shifted_clique_pivot_declines : pivotAttempt TwoSupport.Barrier.shiftedClique = none := by
  let s := TwoSupport.Barrier.shiftedClique
  have nonempty : s.1.all (fun d => !d.1.isEmpty) = true := by decide +kernel
  apply List.findSome?_eq_none_iff.mpr
  intro d hd
  have onlyUnknown : branchAnswers s d = d.1.map (fun _ => none) := by
    apply List.map_congr_left
    intro x hx
    obtain ⟨a,b,c,obstruction⟩ := shifted_pin_has_obstruction hd hx
    exact triangle_forces_decline obstruction
  have live : d.1 ≠ [] := fun h => by simpa [h] using List.all_eq_true.mp nonempty d hd
  unfold split
  rw [onlyUnknown]
  cases h : d.1 with
  | nil => exact (live h).elim
  | cons x xs => simp [summarize]

theorem shifted_clique_old_fallback_refutes : follow TwoSupport.Barrier.shiftedClique = some true := by
  simp [follow,attempt,shifted_clique_matching_declines,shifted_clique_pivot_declines,
    TripleExtension.Controls.shifted_refuted]

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPivot.Controls
