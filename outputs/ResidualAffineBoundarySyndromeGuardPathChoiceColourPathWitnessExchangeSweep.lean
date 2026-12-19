import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeDeficit

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1350000
set_option maxRecDepth 5000

def insertIfPossible (q : Query) (old : Picks) (r : Nat) : Picks :=
  (augment q old r).getD old

def sweep (q : Query) : Picks :=
  (List.range q.2.length).foldl (insertIfPossible q) []

structure SweepState (q : Query) (done : List Nat) (old : Picks) : Prop where
  selected : Selection q old
  seen : old.map Prod.fst ⊆ done
  noExtension : ∀ r ∈ done,r ∉ old.map Prod.fst →
    ¬ ∃ other,Selection q other ∧ (r :: old.map Prod.fst) ⊆ other.map Prod.fst

private theorem miss_no_route {q : Query} {old : Picks} {r : Nat}
    (ambient : XORSAT.Satisfiable q.1) (state : Selection q old) (miss : augment q old r = none) :
    known (close (edges q old r)) r = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨out,hit⟩ := (augment_reachable ambient state.independent state.inCatalog state.distinct).mpr
    ((close_all_routes ..).mp yes)
  rw [miss] at hit
  contradiction

private theorem insert_state {q : Query} {done : List Nat} {old : Picks} {r : Nat}
    (ambient : XORSAT.Satisfiable q.1) (state : SweepState q done old) :
    SweepState q (done ++ [r]) (insertIfPossible q old r) := by
  cases hit : augment q old r with
  | none =>
    have tail : insertIfPossible q old r = old := by simp [insertIfPossible,hit]
    rw [tail]
    refine ⟨state.selected,fun _ hi => List.mem_append_left _ (state.seen hi),?_⟩
    intro i used fresh alternate
    rcases List.mem_append.mp used with earlier | now
    · exact state.noExtension i earlier fresh alternate
    · rcases List.mem_singleton.mp now with rfl
      have cut := actual_deficit ambient state.selected fresh (miss_no_route ambient state.selected hit)
      obtain ⟨other,valid,cover⟩ := alternate
      apply deficit_excludes ambient cut valid
      intro j hj
      apply cover
      rcases List.mem_cons.mp hj with same | retained
      · exact List.mem_cons.mpr (.inl same)
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp retained
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mp hp).1)
  | some out =>
    have tail : insertIfPossible q old r = out := by simp [insertIfPossible,hit]
    rw [tail]
    obtain ⟨valid,rows⟩ := step_selection state.selected hit
    refine ⟨valid,?_ ,?_⟩
    · intro i used
      rcases (rows i).mp used with rfl | prior
      · exact List.mem_append_right _ (by simp)
      · exact List.mem_append_left _ (state.seen prior)
    · intro i used outside extend
      have apart : i ≠ r := fun eq => outside ((rows i).mpr (.inl eq))
      have earlier : i ∈ done := (List.mem_append.mp used).resolve_right
        (fun h => apart (List.mem_singleton.mp h))
      have priorMissing : i ∉ old.map Prod.fst := fun h => outside ((rows i).mpr (.inr h))
      obtain ⟨other,otherValid,cover⟩ := extend
      apply state.noExtension i earlier priorMissing
      refine ⟨other,otherValid,?_⟩
      intro t ht
      apply cover
      rcases List.mem_cons.mp ht with same | oldUsed
      · exact List.mem_cons.mpr (.inl same)
      · exact List.mem_cons_of_mem _ ((rows t).mpr (.inr oldUsed))

private theorem fold_sweep {q : Query} {done todo : List Nat} {old : Picks}
    (ambient : XORSAT.Satisfiable q.1) (state : SweepState q done old) :
    SweepState q (done ++ todo) (todo.foldl (insertIfPossible q) old) := by
  induction todo generalizing done old with
  | nil => simpa using state
  | cons r rest ih =>
    simpa only [List.foldl_cons,List.append_assoc,List.singleton_append] using
      ih (insert_state (r := r) ambient state)

theorem sweep_state {q : Query} (ambient : XORSAT.Satisfiable q.1) :
    SweepState q (List.range q.2.length) (sweep q) := by
  have seed : SweepState q [] [] := ⟨emptySelection q,by simp,by simp⟩
  simpa [sweep] using (fold_sweep (todo := List.range q.2.length) ambient seed)

theorem sweep_no_route {q : Query} {r : Nat} (ambient : XORSAT.Satisfiable q.1)
    (used : r < q.2.length) (fresh : r ∉ (sweep q).map Prod.fst) :
    known (close (edges q (sweep q) r)) r = false := by
  let old := sweep q
  have state := sweep_state ambient
  apply Bool.eq_false_iff.mpr
  intro can
  obtain ⟨out,hit⟩ := (augment_reachable ambient state.selected.independent state.selected.inCatalog
    state.selected.distinct).mpr ((close_all_routes ..).mp can)
  obtain ⟨outValid,rows⟩ := step_selection state.selected hit
  apply state.noExtension r (List.mem_range.mpr used) fresh
  refine ⟨out,outValid,?_⟩
  intro i hi
  exact (rows i).mpr (List.mem_cons.mp hi)

def oldGraph (q : Query) (old : Picks) : Edges := edges q old q.2.length

private theorem edges_split (q : Query) (old : Picks) (r : Nat) :
    edges q old r = (choices q r).flatMap (outgoing q old) ++ oldGraph q old := by
  have no : choices q q.2.length = [] := by simp [choices,List.getD_eq_getElem?_getD]
  simp [edges,oldGraph,no,List.flatMap_append]

private theorem old_source_edge {q : Query} {old : Picks} {r : Nat} {e : Edge}
    (fresh : r ∉ old.map Prod.fst) (source : e.1.1 ∈ old.map Prod.fst)
    (used : e ∈ edges q old r) : e ∈ oldGraph q old := by
  rw [edges_split] at used
  rcases List.mem_append.mp used with starting | oldEdge
  · obtain ⟨p,hp,found⟩ := List.mem_flatMap.mp starting
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    apply (fresh ?_).elim
    rwa [outgoing_source found] at source
  · exact oldEdge

private theorem edge_target {q : Query} {old : Picks} {r : Nat} {e : Edge} {t : Nat}
    (used : e ∈ edges q old r) (dest : e.2 = some t) : t ∈ old.map Prod.fst := by
  obtain ⟨p,next⟩ := e
  change next = some t at dest
  subst next
  obtain ⟨_,_,s,i,slot,rfl,_⟩ := hop_edge.mp used
  exact List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨i,slot⟩)

private theorem canReach_mono_edges {a b : Edges} (sub : a ⊆ b) {n s : Nat}
    (route : CanReach a n s) : CanReach b n s := by
  induction n generalizing s with
  | zero => exact route.elim
  | succ k ih =>
    rcases route with shorter | ⟨e,used,source,tip⟩
    · exact .inl (ih shorter)
    · refine .inr ⟨e,sub used,source,?_⟩
      cases dest : e.2
      · trivial
      · exact ih (by simpa [dest] using tip)

/-- Inserting edges from a fresh row does not change any old row's reachability.
    Every nonterminal edge still points to an old row. -/
theorem old_reach {q : Query} {old : Picks} {r n s : Nat}
    (fresh : r ∉ old.map Prod.fst) (selected : s ∈ old.map Prod.fst) :
    CanReach (edges q old r) n s ↔ CanReach (oldGraph q old) n s := by
  refine ⟨?_,canReach_mono_edges (fun _ h => ?_)⟩
  · intro route
    induction n generalizing s with
    | zero => exact route.elim
    | succ k ih =>
      rcases route with shorter | ⟨e,used,same,tip⟩
      · exact .inl (ih selected shorter)
      · have source : e.1.1 ∈ old.map Prod.fst := same.symm ▸ selected
        refine .inr ⟨e,old_source_edge fresh source used,same,?_⟩
        cases dest : e.2
        · trivial
        · exact ih (edge_target used dest) (by simpa [dest] using tip)
  · rw [edges_split]
    exact List.mem_append_right _ h

theorem old_marks {q : Query} {old : Picks} {r s : Nat}
    (fresh : r ∉ old.map Prod.fst) (selected : s ∈ old.map Prod.fst) :
    known (close (edges q old r)) s = known (close (oldGraph q old)) s := by
  have eq : known (close (edges q old r)) s = true ↔ known (close (oldGraph q old)) s = true := by
    rw [close_all_routes,close_all_routes]
    exact exists_congr (fun _ => old_reach fresh selected)
  cases l : known (close (edges q old r)) s <;>
    cases h : known (close (oldGraph q old)) s <;> simp_all

def sharedBasis (q : Query) (old : Picks) : Picks :=
  let seen := close (oldGraph q old)
  old.filter (fun p => !known seen p.1)

theorem cutBasis_shared {q : Query} {old : Picks} {r : Nat}
    (fresh : r ∉ old.map Prod.fst) : cutBasis q old r = sharedBasis q old := by
  apply List.filter_congr
  intro p used
  rw [old_marks fresh (List.mem_map_of_mem used)]

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
