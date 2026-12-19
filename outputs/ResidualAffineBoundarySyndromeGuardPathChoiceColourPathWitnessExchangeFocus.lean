import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeFocusGraph
import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeWhole

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def allEdges (q : Query) (old : Picks) : Edges :=
  (catalog q).flatMap (outgoing q old)

private theorem all_local {q : Query} {old : Picks} {p : Pick} {link : Option Nat} :
    (p,link) ∈ allEdges q old ↔ p ∈ catalog q ∧ (p,link) ∈ outgoing q old p := by
  constructor
  · intro h
    obtain ⟨k,used,expands⟩ := List.mem_flatMap.mp h
    have same : p = k := outgoing_source expands
    exact ⟨same ▸ used,same ▸ expands⟩
  · rintro ⟨used,expands⟩
    exact List.mem_flatMap.mpr ⟨p,used,expands⟩

theorem all_terminal {q : Query} {old : Picks} {p : Pick} :
    (p,none) ∈ allEdges q old ↔ p ∈ catalog q ∧ free q.1 (rowsAt q old) (equationAt q p) = true := by
  rw [all_local]
  constructor
  · rintro ⟨listed,out⟩
    exact ⟨listed,(terminal_edge.mp (edge_local.mpr ⟨.inl (catalog_choice listed),out⟩)).2⟩
  · rintro ⟨listed,ready⟩
    exact ⟨listed,(edge_local.mp (terminal_edge.mpr ⟨.inl (catalog_choice listed),ready⟩)).2⟩

theorem all_hop {q : Query} {old : Picks} {p : Pick} {t : Nat} :
    (p,some t) ∈ allEdges q old ↔ p ∈ catalog q ∧
      free q.1 (rowsAt q old) (equationAt q p) = false ∧
      ∃ s i,old[i]? = some s ∧ s.1 = t ∧
        free q.1 (rowsAt q (old.eraseIdx i)) (equationAt q p) = true := by
  rw [all_local]
  constructor
  · rintro ⟨listed,out⟩
    exact ⟨listed,(hop_edge.mp (edge_local.mpr ⟨.inl (catalog_choice listed),out⟩)).2⟩
  · rintro ⟨listed,ready⟩
    exact ⟨listed,(edge_local.mp (hop_edge.mpr ⟨.inl (catalog_choice listed),ready⟩)).2⟩

private theorem all_edge_used_inside {q : Query} {old : Picks} {r : Nat} {e : Edge}
    (used : e ∈ allEdges q old) (source : e.1.1 = r ∨ e.1.1 ∈ old.map Prod.fst) :
    e ∈ edges q old r := by
  obtain ⟨p,link⟩ := e
  obtain ⟨listed,out⟩ := all_local.mp used
  have picks := catalog_choice listed
  refine edge_local.mpr ⟨?_,out⟩
  rcases source with src | oldRow
  · exact .inl (src ▸ picks)
  · obtain ⟨s,hs,eq⟩ := List.mem_map.mp oldRow
    exact .inr ⟨s,hs,eq.symm ▸ picks⟩

private theorem all_edge_target {q : Query} {old : Picks} {e : Edge} {t : Nat}
    (used : e ∈ allEdges q old) (target : e.2 = some t) : t ∈ old.map Prod.fst := by
  obtain ⟨p,link⟩ := e
  change link = some t at target
  subst link
  obtain ⟨_,_,s,i,slot,rfl,_⟩ := all_hop.mp used
  exact List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨i,slot⟩)

private theorem all_route_stays {q : Query} {old : Picks} {r s n : Nat}
    (path : CanReach (allEdges q old) n s) (inside : s = r ∨ s ∈ old.map Prod.fst) :
    CanReach (edges q old r) n s := by
  induction n generalizing s with
  | zero => exact path.elim
  | succ k ih =>
    rcases path with earlier | ⟨e,he,source,tip⟩
    · exact .inl (ih earlier inside)
    · have hsource : e.1.1 = r ∨ e.1.1 ∈ old.map Prod.fst := source.symm ▸ inside
      refine .inr ⟨e,all_edge_used_inside he hsource,source,?_⟩
      cases dest : e.2
      · trivial
      · exact ih (by simpa [dest] using tip) (.inr (all_edge_target he dest))

private theorem all_from_old {q : Query} {old : Picks} {e : Edge}
    (used : e ∈ oldGraph q old) : e ∈ allEdges q old := by
  obtain ⟨p,target⟩ := e
  have entry := edge_local.mp used
  exact all_local.mpr ⟨edge_catalog used,entry.2⟩

private theorem old_routes_are_all {q : Query} {old : Picks} {n s : Nat}
    (path : CanReach (oldGraph q old) n s) : CanReach (allEdges q old) n s := by
  induction n generalizing s with
  | zero => exact path.elim
  | succ k ih =>
    rcases path with earlier | ⟨e,he,source,tip⟩
    · exact .inl (ih earlier)
    · refine .inr ⟨e,all_from_old he,source,?_⟩
      cases dest : e.2
      · trivial
      · exact ih (by simpa [dest] using tip)

def focusMarks (q : Query) (old : Picks) : Edges :=
  close (fromRoots (allEdges q old) (unmatched q old))

def focusRows (q : Query) (old : Picks) : List Nat :=
  (List.range q.2.length).filter (known (focusMarks q old))

def focusBasis (q : Query) (old : Picks) : Picks :=
  let marked := focusMarks q old
  old.filter (fun p => known marked p.1)

theorem focusMarks_exact (q : Query) (old : Picks) (r : Nat) :
    known (focusMarks q old) r = true ↔ Reached (allEdges q old) (unmatched q old) r :=
  marks_forward_exact .. 

theorem mem_focusRows {q : Query} {old : Picks} {r : Nat} :
    r ∈ focusRows q old ↔ r < q.2.length ∧ Reached (allEdges q old) (unmatched q old) r := by
  simp only [focusRows,List.mem_filter,List.mem_range,focusMarks_exact]

private theorem seed_cannot_finish {q : Query} (ambient : XORSAT.Satisfiable q.1)
    {r : Nat} (seed : r ∈ unmatched q (sweep q)) : ¬ ∃ n,CanReach (allEdges q (sweep q)) n r := by
  obtain ⟨bounded,fresh⟩ := mem_unmatched.mp seed
  have miss := sweep_no_route ambient bounded fresh
  rintro ⟨n,route⟩
  have yes := (close_all_routes ..).mpr ⟨n,all_route_stays route (.inl rfl)⟩
  rw [miss] at yes
  contradiction

private theorem focused_no_terminal {q : Query} (ambient : XORSAT.Satisfiable q.1)
    {r : Nat} (live : Reached (allEdges q (sweep q)) (unmatched q (sweep q)) r) :
    ¬ ∃ n,CanReach (allEdges q (sweep q)) n r :=
  live.no_terminal (fun _ seed => seed_cannot_finish ambient seed)

/-- Forward closure permits the omitted-coordinate proof with precisely the
    chosen rows reached from an unmatched row. -/
theorem focus_controls {q : Query} (ambient : XORSAT.Satisfiable q.1) :
    ∀ i ∈ focusRows q (sweep q),∀ p ∈ choices q i,
      free q.1 (rowsAt q (focusBasis q (sweep q))) (equationAt q p) = false := by
  intro i inside p offered
  let old := sweep q
  have seen := (mem_focusRows.mp inside).2
  have source := choices_source offered
  have arrived : Reached (allEdges q old) (unmatched q old) p.1 := source.symm ▸ seen
  have stops : free q.1 (rowsAt q old) (equationAt q p) = false := by
    apply Bool.eq_false_iff.mpr
    intro pivot
    have edge := all_terminal.mpr ⟨choices_catalog offered,pivot⟩
    exact focused_no_terminal ambient arrived ⟨1,.inr ⟨(p,none),edge,rfl,True.intro⟩⟩
  let es := rowsAt q old
  let slot (j : Fin es.length) : Fin old.length := ⟨j.val,by simpa [es,rowsAt] using j.isLt⟩
  let keep (j : Fin es.length) : Prop := known (focusMarks q old) old[(slot j).val].1 = true
  have univ : Universal q.1 es :=
    (independence_exact ..).mpr ⟨ambient,(sweep_state ambient).selected.independent⟩
  refine blocked_after_omissions univ keep (fun j kept => ?_) stops (fun j gone => ?_)
  · have retained : old[(slot j).val] ∈ focusBasis q old :=
      List.mem_filter.mpr ⟨List.getElem_mem (slot j).isLt,kept⟩
    simpa [es,rowsAt,slot] using List.mem_map_of_mem (f := equationAt q) retained
  · have no : free q.1 (rowsAt q (old.eraseIdx j.val)) (equationAt q p) = false := by
      apply Bool.eq_false_iff.mpr
      intro pivot
      let s := old[(slot j).val]
      have atSlot : old[j.val]? = some s := List.getElem?_eq_some_iff.mpr ⟨(slot j).isLt,rfl⟩
      have hop := all_hop.mpr ⟨choices_catalog offered,stops,s,j.val,atSlot,rfl,pivot⟩
      exact gone ((focusMarks_exact ..).mpr (Reached.next hop arrived rfl))
    simpa [es,rowsAt,List.eraseIdx_map] using no

theorem focused_exact {q : Query} (ambient : XORSAT.Satisfiable q.1) :
    SatRows q (focusRows q (sweep q)) ↔ SatRows q (List.range q.2.length) := by
  refine retained_rows_exact (basis := focusBasis q (sweep q)) (sweep_state ambient).selected
    (List.filter_sublist ..).subset (fun _ was => (List.filter_sublist ..).subset was) ?_
    (fun _ => focus_controls ambient)
  intro i used outside
  have old : i ∈ (sweep q).map Prod.fst := by
    by_contra missed
    have seed := mem_unmatched.mpr ⟨List.mem_range.mp used,missed⟩
    exact outside (mem_focusRows.mpr ⟨List.mem_range.mp used,Reached.seed seed⟩)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp old
  refine ⟨p,hp,rfl,fun kept => outside ?_⟩
  exact List.mem_filter.mpr ⟨used,(List.mem_filter.mp kept).2⟩

theorem focused_subset_fullCut {q : Query} (ambient : XORSAT.Satisfiable q.1) :
    focusRows q (sweep q) ⊆ fullCut q (sweep q) := by
  intro i used
  obtain ⟨bound,reached⟩ := mem_focusRows.mp used
  have someRoot : unmatched q (sweep q) ≠ [] := by
    exact reached.least (P := fun _ => unmatched q (sweep q) ≠ [])
      (fun _ h => by intro eq; simp [eq] at h) (fun _ _ _ _ h => h)
  have shape : fullCut q (sweep q) =
      unmatched q (sweep q) ++ (sharedBasis q (sweep q)).map Prod.fst := by
    simp [fullCut,someRoot]
  rw [shape]
  by_cases selected : i ∈ (sweep q).map Prod.fst
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp selected
    have misses : known (close (oldGraph q (sweep q))) p.1 = false := Bool.eq_false_iff.mpr
      (fun yes => by
        obtain ⟨n,route⟩ := (close_all_routes ..).mp yes
        exact focused_no_terminal ambient reached ⟨n,old_routes_are_all route⟩)
    have stays : p ∈ sharedBasis q (sweep q) := List.mem_filter.mpr ⟨hp,by simp [misses]⟩
    exact List.mem_append_right _ (List.mem_map_of_mem stays)
  · exact List.mem_append_left _ (mem_unmatched.mpr ⟨bound,selected⟩)

private theorem block_mono {h a b : Equations} {e : Eqn} (subset : a ⊆ b)
    (no : free h a e = false) : free h b e = false :=
  (blocked_iff ..).mpr (fun d ambient kills => (blocked_iff ..).mp no d ambient
    (fun row used => kills row (subset used)))

/-- For fixed chosen rows, every retained set containing the roots and
    controlling its offers by its own chosen rows must include the focus. -/
theorem focus_least_controlled {q : Query} {old : Picks} {kept : List Nat}
    (roots : unmatched q old ⊆ kept)
    (control : ∀ i ∈ kept,∀ p ∈ choices q i,
      free q.1 (rowsAt q (old.filter (fun s => kept.contains s.1))) (equationAt q p) = false) :
    focusRows q old ⊆ kept := by
  intro i hi
  apply (mem_focusRows.mp hi).2.least (fun _ h => roots h)
  intro e used t dest prior
  obtain ⟨p,link⟩ := e
  change link = some t at dest
  subst link
  change p.1 ∈ kept at prior
  obtain ⟨offered,_,s,j,slot,id,pivot⟩ := all_hop.mp used
  by_contra missing
  have no := control p.1 prior p (catalog_choice offered)
  have subset : rowsAt q (old.filter (fun s => kept.contains s.1)) ⊆ rowsAt q (old.eraseIdx j) := by
    intro e listed
    obtain ⟨picked,hp,rfl⟩ := List.mem_map.mp listed
    obtain ⟨past,keptThere⟩ := List.mem_filter.mp hp
    have diff : picked.1 ≠ s.1 := fun eq => missing
      ((eq.trans id) ▸ List.contains_iff_mem.mp keptThere)
    exact List.mem_map_of_mem (row_mem_erase past slot diff)
  have blocked := block_mono subset no
  rw [blocked] at pivot
  contradiction


theorem focusRows_partition {q : Query} (ambient : XORSAT.Satisfiable q.1) :
    (focusRows q (sweep q)).Perm
      (unmatched q (sweep q) ++ (focusBasis q (sweep q)).map Prod.fst) := by
  let old := sweep q
  have startNodup : (unmatched q old).Nodup := List.nodup_range.filter _
  have focusNodup : (focusRows q old).Nodup := List.nodup_range.filter _
  have eachOnce : ((focusBasis q old).map Prod.fst).Nodup :=
    (sweep_state ambient).selected.distinct.sublist ((List.filter_sublist ..).map _)
  have apart : ∀ i ∈ unmatched q old, ∀ j ∈ (focusBasis q old).map Prod.fst, i ≠ j := by
    intro i hi j hj same
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    exact (mem_unmatched.mp hi).2 (same.symm ▸ List.mem_map_of_mem (List.mem_filter.mp hp).1)
  apply (List.perm_ext_iff_of_nodup focusNodup (List.nodup_append.mpr ⟨startNodup,eachOnce,apart⟩)).mpr
  intro i
  constructor
  · intro inFocus
    have traced := (mem_focusRows.mp inFocus).2
    have visited := (focusMarks_exact ..).mpr traced
    have origins : i ∈ unmatched q old ∨ i ∈ old.map Prod.fst := by
      cases traced with
      | seed used => exact .inl used
      | next used _ dest => exact .inr (all_edge_target used dest)
    rcases origins with seed | prior
    · exact List.mem_append_left _ seed
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp prior
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hp,visited⟩))
  · intro inside
    rcases List.mem_append.mp inside with root | carried
    · exact mem_focusRows.mpr ⟨(mem_unmatched.mp root).1,.seed root⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp carried
      obtain ⟨listed,known⟩ := List.mem_filter.mp hp
      have bound := List.mem_range.mp ((sweep_state ambient).seen (List.mem_map_of_mem listed))
      exact mem_focusRows.mpr ⟨bound,(focusMarks_exact ..).mp known⟩

theorem focused_deficit {q : Query} (ambient : XORSAT.Satisfiable q.1)
    (nonempty : unmatched q (sweep q) ≠ []) :
    RankDeficit q (focusRows q (sweep q)) (rowsAt q (focusBasis q (sweep q))) ∧
      (focusRows q (sweep q)).length =
        (unmatched q (sweep q)).length + (rowsAt q (focusBasis q (sweep q))).length := by
  have count := (focusRows_partition ambient).length_eq
  simp only [List.length_append,List.length_map] at count
  have pos : 0 < (unmatched q (sweep q)).length := List.length_pos_iff.mpr nonempty
  exact ⟨⟨List.nodup_range.filter _,by simpa [rowsAt] using
    (show (focusBasis q (sweep q)).length < (focusRows q (sweep q)).length from by omega),
      focus_controls ambient⟩,by simpa [rowsAt] using count⟩

def reduceFocused (q : Query) : Query := restrictRows q (focusRows q (sweep q))

theorem reduceFocused_exact (q : Query) : Satisfiable (reduceFocused q) ↔ Satisfiable q := by
  rw [reduceFocused,restrictRows_exact,← satRows_range]
  by_cases ambient : XORSAT.Satisfiable q.1
  · exact focused_exact ambient
  · constructor <;> rintro ⟨a,ha,_⟩ <;> exact (ambient ⟨a,ha⟩).elim

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
