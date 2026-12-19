import ResidualPhaseChoiceMatchingRelaxation

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingRelaxation.Controls

open BinaryAffine (Lit)
open CanonicalResidual.SemanticSupport

set_option maxHeartbeats 7600000
set_option maxRecDepth 16000

private def palette : List Lit := [(0,true),(1,true),(2,true)]
private def rows : List Domain := [0,1,2,3,4].map (palette,·)
private def atColor (i k : Nat) : Choice := (i,k,true)

private def plain : State :=
  let pool := options rows
  (rows,pool.flatMap fun a =>
    (pool.filter fun b => a.1 == b.1 || a.2 != b.2).map (a,·))

private def strengthen (ban : Relation) : State := (plain.1,plain.2.filter (MatchingPairFeedback.keep ban))

private def cyclic : State := strengthen ([0,1,2,3,4].map fun i => (atColor i 0,atColor ((i+1)%5) 1))

private def crossed : State := strengthen [(atColor 0 0,atColor 1 1),(atColor 0 1,atColor 1 0)]

private theorem strengthens_plain (ban : Relation) : Strengthens (strengthen ban) plain :=
  ⟨fun d hd => ⟨d,hd,rfl,fun _ h => h⟩, fun _ h => (List.mem_filter.mp h).1⟩

private theorem unique_plain : Unique plain := by
  change [0,1,2,3,4].Nodup
  decide +kernel

private theorem unique_cyclic : Unique cyclic := unique_plain

theorem plain_exact_matching_refutes : MatchingPivot.matchAttempt plain = some false := by
  decide +kernel

theorem cyclic_relaxation_refutes : refutes cyclic = true := by decide +kernel

theorem cyclic_exact_matching_declines : MatchingPivot.matchAttempt cyclic = none := by
  apply MatchingPivot.triangle_forces_decline (a := atColor 0 0) (b := atColor 1 1) (c := atColor 2 1)
  decide +kernel

private def pivotTriangle (d : Domain) : Bool :=
  MatchingPivot.triangle (MatchingPivot.pin cyclic (d,(2,true)))
    (atColor ((d.2+1)%5) 0) (atColor ((d.2+2)%5) 1) (atColor ((d.2+3)%5) 1)

private theorem pivot_checks :
    cyclic.1.all (fun d => d.1.contains (2,true) && pivotTriangle d) = true := by
  decide +kernel

theorem cyclic_exact_pivot_declines : MatchingPivot.pivotAttempt cyclic = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro d live
  have ⟨used,triangle⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pivot_checks d live)
  have unknown := MatchingPivot.triangle_forces_decline triangle
  have openBranch : none ∈ MatchingPivot.branchAnswers cyclic d :=
    unknown ▸ List.mem_map_of_mem (List.contains_iff_mem.mp used)
  cases h : MatchingPivot.split cyclic d with
  | none => rfl
  | some result =>
    have law := MatchingPivot.split_exact unique_cyclic live h
    cases result
    · unfold MatchingPivot.split MatchingPivot.summarize at h
      split at h
      · contradiction
      · split at h
        · rename_i all
          have checked := List.all_eq_true.mp all none openBranch
          contradiction
        · contradiction
    · exact (refutes_sound unique_cyclic cyclic_relaxation_refutes (law.mp rfl)).elim

theorem cyclic_old_entry_declines : MatchingPivot.attempt cyclic = none := by
  simp [MatchingPivot.attempt,cyclic_exact_matching_declines,cyclic_exact_pivot_declines]

private def crossedLists := ChoiceMatching.lists (tags crossed) crossed.1

private def matchingLabels : List Choice := [atColor 0 1,atColor 0 0,atColor 0 2,atColor 2 1,atColor 2 0]

private theorem crossed_size : crossedLists.length = 5 := by decide +kernel

private def matchingPick (i : Fin 5) : Choice := matchingLabels[i.val]'(by exact i.isLt)

private theorem crossed_live : ∀ i : Fin 5,
    matchingPick i ∈ crossedLists[i.val]'(crossed_size.symm ▸ i.isLt) := by
  decide +kernel

private theorem crossed_matchable : ChoiceMatching.Matchable crossedLists := by
  have distinct : matchingLabels.Nodup := by decide +kernel
  refine ⟨fun i => matchingPick (Fin.cast crossed_size i),?_,?_⟩
  · intro i j same
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff distinct
      (hi := (Fin.cast crossed_size i).isLt) (hj := (Fin.cast crossed_size j).isLt)).mp same
  · intro i
    exact crossed_live (Fin.cast crossed_size i)

theorem crossed_relaxation_declines : refutes crossed = false := by
  have bit := (ChoiceMatching.decideMatch_exact crossedLists).mpr crossed_matchable
  change (!ChoiceMatching.decideMatch crossedLists) = false
  simp [bit]

theorem old_refutation_survives_crossed : ¬ Model crossed := by
  have plainNo : refutes plain = true := by decide +kernel
  have check : checkStrengthening crossed plain = true :=
    (strengthening_check_exact crossed plain).mpr (strengthens_plain _)
  exact reuse_refutation unique_plain check plainNo

theorem recomputing_can_lose_refutation : refutes plain = true ∧ refutes crossed = false := by
  exact ⟨by decide +kernel,crossed_relaxation_declines⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingRelaxation.Controls
