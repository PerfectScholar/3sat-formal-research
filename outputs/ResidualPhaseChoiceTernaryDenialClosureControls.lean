import ResidualPhaseChoiceTernaryDenialClosure

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Closure.Controls

open BinaryAffine (Lit)
open CanonicalResidual.SemanticSupport
open Ternary (Entry)
open MatchingRefutationStore (trial recalled visit covers)

set_option maxHeartbeats 10500000
set_option maxRecDepth 18000

private def bit (k : Nat) : Lit := (k,true)
private def atBit (i k : Nat) : Choice := (i,bit k)
private def binary (i : Nat) : Domain := ([bit 0,bit 1],i)
private def paletteRow : Domain := ([bit 0,bit 1,bit 2,bit 3],5)
private def ds : List Domain :=
  [binary 4,paletteRow] ++ ([0,1,2,3,6,7,8].map binary)

private def blocked : Relation :=
  [(atBit 0 0,atBit 5 2),(atBit 1 0,atBit 5 3),
   (atBit 2 0,atBit 5 0),(atBit 2 0,atBit 5 1),(atBit 3 0,atBit 2 1),
   (atBit 4 0,atBit 5 0),(atBit 4 1,atBit 5 1),
   (atBit 6 0,atBit 7 0),(atBit 7 0,atBit 8 0)]

def exampleState : State :=
  let pool := options ds
  (ds,pool.flatMap fun a => (pool.filter fun b => MatchingPairFeedback.keep blocked (a,b)).map (a,·))

private def first : Entry := (atBit 0 0,atBit 1 0,atBit 2 0)
private def second : Entry := (atBit 0 0,atBit 1 0,atBit 3 0)
private def problem : Problem := (exampleState,[first,second])

private def initial : State := exampleState

private def afterFirst : State :=
  let extended := ds ++ [(selector,9)]
  let ban := blocked ++ [(atBit 9 0,atBit 0 0),(atBit 9 1,atBit 1 0),(atBit 9 2,atBit 2 0)]
  let pool := options extended
  (extended,pool.flatMap fun a => (pool.filter fun b => MatchingPairFeedback.keep ban (a,b)).map (a,·))

private theorem initial_context : context problem [first,second] = initial := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem next_context : context problem [second] = afterFirst := by
  apply beq_iff_eq.mp
  decide +kernel
private def initialA : State := (query initial first,initial.2)
private def initialB : State := (query initial second,initial.2)
private def laterB : State := (query afterFirst second,afterFirst.2)

private def lists (s : State) := ChoiceMatching.lists (MatchingRelaxation.tags s) s.1

private theorem empty_slot_refutes {s : State} {i : Fin (lists s).length}
    (empty : (lists s)[i.val] = []) : MatchingRelaxation.refutes s = true := by
  change (!ChoiceMatching.decideMatch (lists s)) = true
  cases h : ChoiceMatching.decideMatch (lists s)
  · rfl
  · obtain ⟨f,_,fits⟩ := (ChoiceMatching.decideMatch_exact _).mp h
    exact (List.not_mem_nil ((empty : (lists s)[i.val] = []) ▸ fits i)).elim

private theorem initialASize : (lists initialA).length = 6 := by decide +kernel

theorem first_query_refutes : trial initial.2 initialA.1 = true := by
  let idx : Fin (lists initialA).length := ⟨1,initialASize.symm ▸ (by decide : 1 < 6)⟩
  have atX : (lists initialA)[1]'(initialASize.symm ▸ (by decide : 1 < 6)) = [] := by decide +kernel
  have refuted := empty_slot_refutes (s := initialA) (i := idx) atX
  change (if MatchingRelaxation.refutes initialA then true else MatchingPivot.attempt initialA == some false) = true
  simp [refuted]

private theorem initialB_unique : Unique initialB := by
  change [4,5,2,6,7,8].Nodup
  decide +kernel

private theorem initialB_unsat : ¬ Model initialB := by
  rintro ⟨w,chosen,links⟩
  have atX : binary 5 ∈ initialB.1 := by decide +kernel
  have atA : ([bit 0],2) ∈ initialB.1 := by decide +kernel
  have readA : w 2 = bit 0 := by simpa using chosen _ atA
  have readX : w 5 ∈ [bit 0,bit 1] := chosen _ atX
  have compatible := links ([bit 0],2) atA (binary 5) atX (by decide)
  have no0 : allowed initialB.2 (atBit 2 0) (atBit 5 0) = false := by decide +kernel
  have no1 : allowed initialB.2 (atBit 2 0) (atBit 5 1) = false := by decide +kernel
  change allowed initialB.2 (2,w 2) (5,w 5) = true at compatible
  rw [readA] at compatible
  simp only [List.mem_cons,List.not_mem_nil,or_false] at readX
  rcases readX with x | x
  · exact Bool.false_ne_true (no0.symm.trans (by simpa only [atBit,x] using compatible))
  · exact Bool.false_ne_true (no1.symm.trans (by simpa only [atBit,x] using compatible))

private def firstTags : List Choice :=
  [atBit 4 0,atBit 4 1,atBit 2 0,atBit 6 1,atBit 7 1,atBit 8 1]

private theorem initialListsSize : (lists initialB).length = 6 := by decide +kernel

private def picked (i : Fin 6) : Choice := firstTags[i.val]'(by exact i.isLt)

private theorem initial_matches_relaxation : ChoiceMatching.Matchable (lists initialB) := by
  have nodup : firstTags.Nodup := by decide +kernel
  have live : ∀ i : Fin 6, picked i ∈ (lists initialB)[i.val]'(initialListsSize.symm ▸ i.isLt) := by
    decide +kernel
  refine ⟨fun i => picked (Fin.cast initialListsSize i),?_,?_⟩
  · intro i j same
    exact Fin.ext ((List.Nodup.getElem_inj_iff nodup
      (hi := (Fin.cast initialListsSize i).isLt) (hj := (Fin.cast initialListsSize j).isLt)).mp same)
  · intro i
    exact live (Fin.cast initialListsSize i)

private def pinnedTriangle (d : Domain) : Bool :=
  let s := MatchingPivot.pin initialB (d,bit 0)
  if d.2 < 6 then MatchingPivot.triangle s (atBit 6 0) (atBit 7 0) (atBit 8 0)
  else MatchingPivot.triangle s (atBit 2 0) (atBit 5 0) (atBit 4 0)

private theorem pinned_checks :
    initialB.1.all (fun d => d.1.contains (bit 0) && pinnedTriangle d) = true := by decide +kernel

private theorem old_pivot_declines : MatchingPivot.pivotAttempt initialB = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro d live
  have ⟨used,triangle⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pinned_checks d live)
  have unknown : MatchingPivot.matchAttempt (MatchingPivot.pin initialB (d,bit 0)) = none := by
    dsimp only [pinnedTriangle] at triangle
    split at triangle <;> exact MatchingPivot.triangle_forces_decline triangle
  have openBranch : none ∈ MatchingPivot.branchAnswers initialB d :=
    unknown ▸ List.mem_map_of_mem (List.contains_iff_mem.mp used)
  cases h : MatchingPivot.split initialB d with
  | none => rfl
  | some result =>
    have law := MatchingPivot.split_exact initialB_unique live h
    cases result
    · unfold MatchingPivot.split MatchingPivot.summarize at h
      split at h
      · contradiction
      · split at h
        · rename_i all
          have checked := List.all_eq_true.mp all none openBranch
          contradiction
        · contradiction
    · exact (initialB_unsat (law.mp rfl)).elim

theorem second_query_initially_declines : trial initial.2 initialB.1 = false := by
  have matched := (ChoiceMatching.decideMatch_exact _).mpr initial_matches_relaxation
  have noGreedy : MatchingRelaxation.refutes initialB = false := by
    change (!ChoiceMatching.decideMatch (lists initialB)) = false
    simp [matched]
  have noExact : MatchingPivot.matchAttempt initialB = none := by
    apply MatchingPivot.triangle_forces_decline (a := atBit 6 0) (b := atBit 7 0) (c := atBit 8 0)
    decide +kernel
  change (if MatchingRelaxation.refutes initialB then true else MatchingPivot.attempt initialB == some false) = false
  simp [noGreedy,MatchingPivot.attempt,noExact,old_pivot_declines]

private theorem laterListsSize : (lists laterB).length = 7 := by decide +kernel

private theorem laterDuplicate :
    (lists laterB)[2]'(laterListsSize.symm ▸ (by decide : 2 < 7)) = [atBit 2 0] ∧
    (lists laterB)[6]'(laterListsSize.symm ▸ (by decide : 6 < 7)) = [atBit 2 0] := by
  decide +kernel

theorem second_query_refutes_after_witness : trial afterFirst.2 laterB.1 = true := by
  have no : ¬ ChoiceMatching.Matchable (lists laterB) := by
    rintro ⟨f,inj,fit⟩
    let a : Fin (lists laterB).length := ⟨2,laterListsSize.symm ▸ (by decide : 2 < 7)⟩
    let b : Fin (lists laterB).length := ⟨6,laterListsSize.symm ▸ (by decide : 6 < 7)⟩
    have eqA : f a = atBit 2 0 := by
      have h := fit a
      change f a ∈ (lists laterB)[2]'(laterListsSize.symm ▸ (by decide : 2 < 7)) at h
      simpa only [laterDuplicate.1,List.mem_singleton] using h
    have eqB : f b = atBit 2 0 := by
      have h := fit b
      change f b ∈ (lists laterB)[6]'(laterListsSize.symm ▸ (by decide : 6 < 7)) at h
      simpa only [laterDuplicate.2,List.mem_singleton] using h
    have impossible : (2 : Nat) = 6 := congrArg Fin.val (inj (eqA.trans eqB.symm))
    contradiction
  have greedy : MatchingRelaxation.refutes laterB = true := by
    change (!ChoiceMatching.decideMatch (lists laterB)) = true
    cases h : ChoiceMatching.decideMatch (lists laterB)
    · rfl
    · exact (no ((ChoiceMatching.decideMatch_exact _).mp h)).elim
  change (if MatchingRelaxation.refutes laterB then true else MatchingPivot.attempt laterB == some false) = true
  simp [greedy]

private theorem initial_query_list : queries initial [first,second] = [initialA.1,initialB.1] := by
  decide +kernel

private theorem no_lookup_initial : covers initialA.1 initialB.1 = false := by decide +kernel

theorem first_round_leaves_second : advance problem [first,second] = [second] := by
  have firstVisit : visit initial.2 [] initialA.1 = [initialA.1] := by
    simp [visit,recalled,first_query_refutes]
  have secondVisit : visit initial.2 [initialA.1] initialB.1 = [initialA.1] := by
    simp [visit,second_query_initially_declines]
  have record : reasons initial [first,second] = [initialA.1] := by
    unfold reasons
    rw [initial_query_list]
    change visit initial.2 (visit initial.2 [] initialA.1) initialB.1 = _
    rw [firstVisit,secondVisit]
  rw [advance,initial_context]
  unfold refineBank
  dsimp only
  rw [record]
  have firstHit : recalled [initialA.1] (query initial first) = true :=
    List.any_eq_true.mpr ⟨_,List.mem_singleton_self _,MatchingRefutationStore.covers_self _⟩
  have secondMiss : recalled [initialA.1] (query initial second) = false := by
    change ([initialA.1].any fun old => covers old initialB.1) = false
    simp [no_lookup_initial]
  simp [firstHit,secondMiss]

theorem closure_has_two_changing_rounds :
    advance problem [second] = [] ∧ close problem = [] := by
  have record : reasons afterFirst [second] = [laterB.1] := by
    have single : queries afterFirst [second] = [laterB.1] := by simp [queries,laterB]
    unfold reasons
    rw [single]
    change visit afterFirst.2 [] laterB.1 = _
    simp [visit,recalled,second_query_refutes_after_witness]
  have done : advance problem [second] = [] := by
    rw [advance,next_context]
    unfold refineBank
    dsimp only
    rw [record]
    have hit : recalled [laterB.1] (query afterFirst second) = true :=
      List.any_eq_true.mpr ⟨_,List.mem_singleton_self _,MatchingRefutationStore.covers_self _⟩
    simp [hit]
  refine ⟨done,?_⟩
  change advance problem (advance problem [first,second]) = []
  rw [first_round_leaves_second,done]

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Closure.Controls
