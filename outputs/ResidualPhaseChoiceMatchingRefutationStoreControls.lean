import ResidualPhaseChoiceMatchingRefutationStore

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingRefutationStore.Controls

open BinaryAffine (Lit)
open CanonicalResidual.SemanticSupport

set_option maxHeartbeats 7600000
set_option maxRecDepth 16000

private def colors : List Lit := [(0,true),(1,true),(2,true)]
private def atColor (i k : Nat) : Choice := (i,k,true)
private def wideFront : Domain := (colors ++ [(3,true)],0)
private def tightFront : Domain := (colors,0)
private def innerTail : Query := [1,2,3,4].map (colors,·)
private def wide : Query := wideFront :: innerTail
private def tight : Query := tightFront :: innerTail
private def left : Domain := ([(0,true),(1,true)],5)
private def right : Domain := ([(0,true)],6)

private def crossConflicts : Relation :=
  ([0,1,2,3,4].map fun i => (atColor i 0,atColor ((i+1)%5) 1)) ++
    [(atColor 0 1,atColor 1 0),(atColor 0 3,atColor 1 0),(atColor 0 3,atColor 1 1)]

private def permits (a b : Choice) : Bool :=
  if a.1 < 5 && b.1 < 5 && a.1 != b.1 then a.2 != b.2 && !crossConflicts.contains (a,b)
  else !(a == atColor 5 1 && b == atColor 0 3)

def exampleState : State :=
  let ds := wide ++ [left,right]
  let pool := options ds
  (ds,pool.flatMap fun a => (pool.filter fun b => permits a b && permits b a).map (a,·))

private abbrev rel : Relation := exampleState.2

private def weakRequest : Request := ((atColor 5 0,atColor 6 0),wide)
private def narrowRequest : Request := ((atColor 5 1,atColor 6 0),tight)

theorem same_boundary_distinct_queries :
    (requestsAt exampleState (left,right)).contains weakRequest = true ∧
    (requestsAt exampleState (left,right)).contains narrowRequest = true ∧ wide ≠ tight := by
  decide +kernel

theorem wider_trial_refutes : trial rel wide = true := by decide +kernel

private def tightLists := ChoiceMatching.lists (MatchingRelaxation.tags (tight,rel)) tight

private def witnessLabels : List Choice := [atColor 0 2,atColor 0 0,atColor 0 1,atColor 3 1,atColor 2 0]

private theorem tight_size : tightLists.length = 5 := by decide +kernel

private def pick (i : Fin 5) : Choice := witnessLabels[i.val]'(by exact i.isLt)

private theorem local_matching_exists : ChoiceMatching.Matchable tightLists := by
  have distinct : witnessLabels.Nodup := by decide +kernel
  have live : ∀ i : Fin 5, pick i ∈ tightLists[i.val]'(tight_size.symm ▸ i.isLt) := by decide +kernel
  refine ⟨fun i => pick (Fin.cast tight_size i),?_,?_⟩
  · intro i j same
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff distinct
      (hi := (Fin.cast tight_size i).isLt) (hj := (Fin.cast tight_size j).isLt)).mp same
  · intro i
    exact live (Fin.cast tight_size i)

private theorem greedy_declines : MatchingRelaxation.refutes (tight,rel) = false := by
  have bit := (ChoiceMatching.decideMatch_exact tightLists).mpr local_matching_exists
  change (!ChoiceMatching.decideMatch tightLists) = false
  simp [bit]

private theorem wide_unique : Unique (wide,rel) := by
  change [0,1,2,3,4].Nodup
  decide +kernel

private theorem tight_unique : Unique (tight,rel) := wide_unique

private theorem covered : covers wide tight = true := by decide +kernel

private theorem tight_unsat : ¬ Model (tight,rel) :=
  recalled_sound (store := [wide]) (fun q h => by
    have eq : q = wide := by simpa using h
    subst q
    exact trial_sound wide_unique wider_trial_refutes) (by
    apply List.any_eq_true.mpr
    exact ⟨wide,by simp,covered⟩)

private def nextTriangle (d : Domain) : Bool :=
  MatchingPivot.triangle (MatchingPivot.pin (tight,rel) (d,(2,true)))
    (atColor ((d.2+1)%5) 0) (atColor ((d.2+2)%5) 1) (atColor ((d.2+3)%5) 1)

private theorem triangle_checks :
    tight.all (fun d => d.1.contains (2,true) && nextTriangle d) = true := by
  decide +kernel

private theorem exact_pivot_declines : MatchingPivot.pivotAttempt (tight,rel) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro d live
  have ⟨used,triangle⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp triangle_checks d live)
  have unknown := MatchingPivot.triangle_forces_decline triangle
  have openBranch : none ∈ MatchingPivot.branchAnswers (tight,rel) d :=
    unknown ▸ List.mem_map_of_mem (List.contains_iff_mem.mp used)
  cases h : MatchingPivot.split (tight,rel) d with
  | none => rfl
  | some result =>
    have law := MatchingPivot.split_exact tight_unique live h
    cases result
    · unfold MatchingPivot.split MatchingPivot.summarize at h
      split at h
      · contradiction
      · split at h
        · rename_i all
          have checked := List.all_eq_true.mp all none openBranch
          contradiction
        · contradiction
    · exact (tight_unsat (law.mp rfl)).elim

theorem narrower_trial_declines : trial rel tight = false := by
  have exactDeclines : MatchingPivot.matchAttempt (tight,rel) = none := by
    apply MatchingPivot.triangle_forces_decline (a := atColor 0 0) (b := atColor 1 1) (c := atColor 2 1)
    decide +kernel
  simp [trial,greedy_declines,MatchingPivot.attempt,exactDeclines,exact_pivot_declines]

theorem wider_refutation_answers_both :
    harvest rel [] [wide,tight] = [wide] ∧
      banned (harvest rel [] [wide,tight]) [weakRequest,narrowRequest] = [weakRequest.1,narrowRequest.1] := by
  have hit : recalled [wide] tight = true := List.any_eq_true.mpr ⟨wide,by simp,covered⟩
  have made : visit rel [] wide = [wide] := by simp [visit,recalled,wider_trial_refutes]
  have book : harvest rel [] [wide,tight] = [wide] := by
    change visit rel (visit rel [] wide) tight = _
    rw [made,visit_reuses hit]
  refine ⟨book,?_⟩
  rw [book]
  decide +kernel

private def afterOriginRemoval : State := applyBans exampleState [weakRequest.1]

theorem seed_survives_origin_removal :
    let rs := requestsAt afterOriginRemoval (left,right)
    rs.contains weakRequest = false ∧ rs.contains narrowRequest = true ∧
      Valid afterOriginRemoval.2 [wide] ∧
      (banned [wide] rs).contains narrowRequest.1 = true := by
  let rs := requestsAt afterOriginRemoval (left,right)
  have newRequests : rs.contains weakRequest = false ∧ rs.contains narrowRequest = true := by
    dsimp [rs]
    decide +kernel
  have valid : Valid afterOriginRemoval.2 [wide] := by
    intro q h
    have eq : q = wide := by simpa using h
    subst q
    exact trial_sound wide_unique wider_trial_refutes ∘ MatchingRelaxation.stronger_model
      ⟨fun d hd => ⟨d,hd,rfl,fun _ h => h⟩,fun _ h => (List.mem_filter.mp h).1⟩
  have live : narrowRequest ∈ rs := List.contains_iff_mem.mp newRequests.2
  have hit : recalled [wide] narrowRequest.2 = true := List.any_eq_true.mpr ⟨wide,by simp,covered⟩
  exact ⟨newRequests.1,newRequests.2,valid,List.contains_iff_mem.mpr
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨live,hit⟩))⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingRefutationStore.Controls