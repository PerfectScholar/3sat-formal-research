import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionFrontier

/-! One new endpoint bit determines both the next cut state and the early conflict check. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)

def bornPairs (done : Finset Nat) (x : Nat) (f : PairFactor) : PairFactor :=
  (todoPairs done f).filter (completePair (insert x done))

theorem mem_bornPairs {done : Finset Nat} {x : Nat} {f : PairFactor} {p : PairScope} :
    p ∈ bornPairs done x f ↔
      p ∈ todoPairs done f ∧ p.1 ∈ insert x done ∧ p.2 ∈ insert x done := by
  simp [bornPairs,completePair]

private theorem complete_monotone {done : Finset Nat} {x : Nat} {p : PairScope} (old : completePair done p = true) :
    completePair (insert x done) p = true := by
  obtain ⟨one,two⟩ := of_decide_eq_true old
  exact decide_eq_true ⟨Finset.mem_insert_of_mem one,Finset.mem_insert_of_mem two⟩

private theorem todo_before {done : Finset Nat} {x : Nat} {f : PairFactor} {p : PairScope}
    (later : p ∈ todoPairs (insert x done) f) : p ∈ todoPairs done f := by
  obtain ⟨inFactor,off⟩ := mem_todoPairs.mp later
  exact mem_todoPairs.mpr ⟨inFactor,fun p => off ⟨Finset.mem_insert_of_mem p.1,Finset.mem_insert_of_mem p.2⟩⟩

theorem history_insert (done : Finset Nat) (x : Nat) (f : PairFactor) (a : Assignment) :
    history (insert x done) f a =
      mergeDemands (history done f a) (demands ((bornPairs done x f).map (readScope a))) := by
  have prior : (donePairs (insert x done) f).filter (completePair done) = donePairs done f := by
    unfold donePairs
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    cases old : completePair done p
    · simp
    · simp [complete_monotone (x := x) old]
  have latest : (donePairs (insert x done) f).filter (fun p => !completePair done p) = bornPairs done x f := by
    simp only [donePairs,bornPairs,todoPairs,List.filter_filter,Bool.and_comm]
  have order := List.filter_append_perm (completePair done) (donePairs (insert x done) f)
  rw [prior,latest] at order
  have agrees := demands_perm (order.map (readScope a))
  simpa only [history,List.map_append,demands_append] using agrees.symm

theorem history_update_outside (done : Finset Nat) (x : Nat) (new : x ∉ done) (f : PairFactor)
    (a : Assignment) (bit : Bool) : history done f (Function.update a x bit) = history done f a := by
  unfold history
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨_,one,two⟩ := mem_donePairs.mp hp
  have distinct (v : Nat) (inside : v ∈ done) : v ≠ x := by
    intro same
    subst v
    exact new inside
  exact Prod.ext (Function.update_of_ne (distinct _ one) _ _)
    (Function.update_of_ne (distinct _ two) _ _)

def valueAtNext {I : Type} [Fintype I] (done : Finset Nat) (net : PairNetwork I)
    (s : CutState done net) (x : Nat) (bit : Bool) : Assignment :=
  fun v => if v=x then bit else if h : v ∈ liveNames done net then s.1 ⟨v,h⟩ else false

theorem valueAtNext_exact {I : Type} [Fintype I] {done : Finset Nat} {net : PairNetwork I}
    (a : Assignment) (x : Nat) (bit : Bool) (i : I) {p : PairScope}
    (unfinished : p ∈ todoPairs done (net i)) {v : Nat} (available : v ∈ insert x done)
    (coordinate : v = p.1 ∨ v = p.2) :
    valueAtNext done net (cutState done net a) x bit v = Function.update a x bit v := by
  by_cases same : v=x
  · subst v
    simp [valueAtNext]
  · have previous : v ∈ done := (Finset.mem_insert.mp available).resolve_left same
    have retained : v ∈ liveNames done net := mem_liveNames.mpr ⟨previous,i,p,unfinished,coordinate⟩
    simp [valueAtNext,same,retained,cutState,Function.update_of_ne]

private theorem saved_flags {I : Type} [Fintype I] [DecidableEq I]
    (done : Finset Nat) (net : PairNetwork I) (a : Assignment)
    (i : I) (unfinished : todoPairs done (net i) ≠ []) :
    (if h : i ∈ activeFactors done net then (cutState done net a).2 ⟨i,h⟩ else (false,false)) =
      history done (net i) a := by
  by_cases old : donePairs done (net i) = []
  · have off : i ∉ activeFactors done net := fun h => (mem_activeFactors.mp h).1 old
    simp [off,history,old,demands]
  · exact dite_eq_left (mem_activeFactors.mpr ⟨old,unfinished⟩)

def nextFlags {I : Type} [Fintype I] [DecidableEq I] (done : Finset Nat) (net : PairNetwork I)
    (s : CutState done net) (x : Nat) (bit : Bool) (i : I) : PairBits :=
  mergeDemands (if h : i ∈ activeFactors done net then s.2 ⟨i,h⟩ else (false,false))
    (demands ((bornPairs done x (net i)).map (readScope (valueAtNext done net s x bit))))

theorem nextFlags_exact {I : Type} [Fintype I] [DecidableEq I]
    (done : Finset Nat) (net : PairNetwork I) (a : Assignment)
    (x : Nat) (new : x ∉ done) (bit : Bool) (i : I) (unfinished : todoPairs done (net i) ≠ []) :
    nextFlags done net (cutState done net a) x bit i =
      history (insert x done) (net i) (Function.update a x bit) := by
  rw [history_insert,history_update_outside done x new]
  unfold nextFlags
  rw [saved_flags done net a i unfinished]
  congr 2
  apply List.map_congr_left
  intro p hp
  obtain ⟨live,one,two⟩ := mem_bornPairs.mp hp
  exact Prod.ext (valueAtNext_exact a x bit i live one (.inl rfl)) (valueAtNext_exact a x bit i live two (.inr rfl))

def nextState {I : Type} [Fintype I] [DecidableEq I]
    (done : Finset Nat) (net : PairNetwork I) (s : CutState done net)
    (x : Nat) (bit : Bool) : CutState (insert x done) net :=
  (fun v => valueAtNext done net s x bit v.val,fun i => nextFlags done net s x bit i.val)

theorem nextState_exact {I : Type} [Fintype I] [DecidableEq I]
    (done : Finset Nat) (net : PairNetwork I) (a : Assignment)
    (x : Nat) (new : x ∉ done) (bit : Bool) :
    nextState done net (cutState done net a) x bit = cutState (insert x done) net (Function.update a x bit) := by
  apply Prod.ext
  · funext v
    obtain ⟨on,i,p,used,seen⟩ := mem_liveNames.mp v.property
    exact valueAtNext_exact a x bit i (todo_before used) on seen
  · funext i
    have after : todoPairs (insert x done) (net i.val) ≠ [] := (mem_activeFactors.mp i.property).2
    obtain ⟨p,used⟩ := List.exists_mem_of_ne_nil _ after
    apply nextFlags_exact done net a x new bit i.val
    intro none
    have before := todo_before used
    rw [none] at before
    exact List.not_mem_nil before

def nextCheck {I : Type} [Fintype I] [DecidableEq I] (indices : List I) (done : Finset Nat) (net : PairNetwork I)
    (s : CutState done net) (x : Nat) (bit : Bool) : Bool :=
  indices.all fun i => (todoPairs done (net i)).isEmpty ||
    let status := nextFlags done net s x bit i
    !(status.1 && status.2)

theorem nextCheck_exact {I : Type} [Fintype I] [DecidableEq I] (indices : List I) (cover : ∀ i, i ∈ indices)
    (done : Finset Nat) (net : PairNetwork I) (a : Assignment) (prior : HistoryOK done net a)
    (x : Nat) (new : x ∉ done) (bit : Bool) :
    nextCheck indices done net (cutState done net a) x bit = true ↔
      HistoryOK (insert x done) net (Function.update a x bit) := by
  simp only [nextCheck,List.all_eq_true]
  have current (i : I) :
      ((todoPairs done (net i)).isEmpty ||
        !((nextFlags done net (cutState done net a) x bit i).1 &&
          (nextFlags done net (cutState done net a) x bit i).2)) = true ↔
        ((history (insert x done) (net i) (Function.update a x bit)).1 &&
          (history (insert x done) (net i) (Function.update a x bit)).2) = false := by
    by_cases finished : todoPairs done (net i) = []
    · have same : history (insert x done) (net i) (Function.update a x bit) = history done (net i) a := by
        rw [history_insert,history_update_outside done x new]
        simp [bornPairs,finished,mergeDemands,demands]
      rw [same]
      exact ⟨fun _ => prior i,fun _ => by simp [finished]⟩
    · have empty : (todoPairs done (net i)).isEmpty = false :=
        Bool.eq_false_of_not_eq_true fun h => finished (List.isEmpty_iff.mp h)
      simp only [empty,Bool.false_or,Bool.not_eq_true',nextFlags_exact done net a x new bit i finished]
  exact ⟨fun checks i => (current i).mp (checks i (cover i)),
    fun ok i _ => (current i).mpr (ok i)⟩

def advanceCut {I : Type} [Fintype I] [DecidableEq I] (indices : List I) (done : Finset Nat) (net : PairNetwork I)
    (s : CutState done net) (x : Nat) (bit : Bool) : Option (CutState (insert x done) net) :=
  if nextCheck indices done net s x bit then some (nextState done net s x bit) else none

theorem advanceCut_exact {I : Type} [Fintype I] [DecidableEq I] (indices : List I) (cover : ∀ i, i ∈ indices)
    (done : Finset Nat) (net : PairNetwork I) (a : Assignment) (prior : HistoryOK done net a)
    (x : Nat) (new : x ∉ done) (bit : Bool) :
    advanceCut indices done net (cutState done net a) x bit =
      some (cutState (insert x done) net (Function.update a x bit)) ↔
      HistoryOK (insert x done) net (Function.update a x bit) := by
  unfold advanceCut
  rw [nextState_exact done net a x new]
  have yes := nextCheck_exact indices cover done net a prior x new bit
  cases result : nextCheck indices done net (cutState done net a) x bit
  · simp [yes.symm,result]
  · simp [yes.symm,result]

private theorem donePairs_empty (f : PairFactor) : donePairs ∅ f = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p _
  simp [completePair]

theorem historyOK_empty {I : Type} (net : PairNetwork I) (a : Assignment) : HistoryOK ∅ net a := by
  intro i
  rw [donePairs_empty]
  rfl

theorem cutState_empty_eq {I : Type} [Fintype I] (net : PairNetwork I) (a b : Assignment) :
    cutState ∅ net a = cutState ∅ net b := by
  apply Prod.ext
  · funext v
    have impossible : v.val ∈ (∅ : Finset Nat) := (mem_liveNames.mp v.property).1
    simp at impossible
  · funext i
    exact False.elim ((mem_activeFactors.mp i.property).1 (donePairs_empty (net i.val)))

theorem historyOK_at_end {I : Type} (done : Finset Nat) (net : PairNetwork I) (a : Assignment)
    (cover : ∀ i (p : PairScope), p ∈ net i → p.1 ∈ done ∧ p.2 ∈ done) :
    HistoryOK done net a ↔ NetworkAccepts net a := by
  have all (i : I) : donePairs done (net i) = net i :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (cover i p hp))
  simp only [HistoryOK,NetworkAccepts,all,factorAccepts,Bool.not_eq_true']

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.nextState_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.advanceCut_exact
