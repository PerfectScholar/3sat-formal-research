import ResidualPhaseChoiceHellyCritical

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.Controls

open ChoicePair (Choice Domain State options)
open BinaryAffine (Lit)
open Anchored (Data)

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private def main : Lit := (0,true)
private def spare : Lit := (1,true)
private def chosen (i : Nat) : Choice := (i,main)
private def pivot : Domain := ([(0,true),(1,true),(2,true),(3,true)],0)
private def rows : List Domain := pivot :: ([main,spare],1) :: ([2,3,4,5,6,7].map fun i => ([main],i))

private def directed (cut : Bool) (a b : Choice) : Bool :=
  if a.1 == 0 && b.1 != 0 then b.2 != main || a.2.1 + 1 != b.1
  else !(cut && a == chosen 1 && b == chosen 2)

private def fixture (cut : Bool) : State :=
  let pool := options rows
  (rows,pool.flatMap fun a => (pool.filter fun b => directed cut a b && directed cut b a).map (a,·))

private def data (cut : Bool) : Data :=
  let out := project (fixture cut) pivot
  (((fixture cut).2,pivot),(out.2,options out.1))

theorem neutral_offers_are_removed_from_the_check :
    anchors (data true) = [chosen 1,chosen 2,chosen 3,chosen 4] := by
  decide +kernel

theorem the_old_check_is_stopped_by_neutral_anchors : Anchored.anchored (fixture true) pivot = false := by
  have a : chosen 5 ∈ (data true).2.2 := by decide +kernel
  have b : chosen 6 ∈ (data true).2.2 := by decide +kernel
  have c : chosen 7 ∈ (data true).2.2 := by decide +kernel
  have fails : Anchored.checkTriple (data true) (chosen 5,chosen 6,chosen 7) = false := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro yes
  change Anchored.check (data true) = true at yes
  have good := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp yes _ a) _ b) _ c
  rw [fails] at good
  contradiction

theorem restoring_the_edge_keeps_the_four_offer_obstruction : critical (fixture false) pivot = false := by
  have a : chosen 1 ∈ (trim (data false)).2.2 := by decide +kernel
  have b : chosen 2 ∈ (trim (data false)).2.2 := by decide +kernel
  have c : chosen 3 ∈ (trim (data false)).2.2 := by decide +kernel
  have fails : checkTriple (trim (data false)) (chosen 1,chosen 2,chosen 3) = false := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro yes
  change checkActive (trim (data false)) = true at yes
  have good := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp yes _ a) _ b) _ c
  rw [fails] at good
  contradiction

theorem the_refined_check_accepts_the_padded_projection : critical (fixture true) pivot = true := by
  decide +kernel

theorem the_sweep_eliminates_the_wide_row_first : advance (fixture true) = project (fixture true) pivot := by
  have anyEmpty : ChoicePair.emptyDomain (fixture true) = false := by decide +kernel
  have good : eligible (fixture true) pivot = true := by simp [eligible,the_refined_check_accepts_the_padded_projection]
  have chosenRow : pick (fixture true) = some pivot := by
    change (pivot :: _).find? (eligible (fixture true)) = some pivot
    simp [good]
  simp [advance,anyEmpty,chosenRow]

theorem the_projected_fixture_is_accepted : finish (project (fixture true) pivot) = some false := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.Controls
