import ResidualProbeSharedSeedPairSaturationClones

/-! The joint closure has fixed points with arbitrarily encoded nonlocal cover choices. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SaturationClones

open Cslib.Logic.PL Cslib.Complexity
open Pivot (neighbors neighbors_iff)
open Leaves.Closure.Joint
open Neighborhood.Crown (incident incident_iff)
open DoubleCover.Tie.FixedPoint (Port tag tag_eq Adjoins Loopless pad localEdges
  frame_edge vertices_pad pad_degree pad_no_tight loopless_pad)

def Dense (g : Edges) : Prop := ∀ x ∈ vertices g,8 ≤ (neighbors g x).length

theorem blow_degree {g : Edges} {u : Nat} (i : Port) :
    7*(neighbors g u).length ≤ (neighbors (blow g) (tag u i)).length := by
  have sub : allCopies (neighbors g u).toFinset ⊆ (neighbors (blow g) (tag u i)).toFinset := by
    intro x hx
    obtain ⟨v,hv,j,_,rfl⟩ := DoubleCover.Tie.FixedPoint.mem_cells.mp hx
    exact List.mem_toFinset.mpr (neighbors_iff.mpr (tagged_adj.mpr
      (neighbors_iff.mp (List.mem_toFinset.mp hv))))
  have sizes := Finset.card_le_card sub
  rw [block_count,List.toFinset_card_of_nodup (Pivot.neighbors_nodup _ _),
    List.toFinset_card_of_nodup (Pivot.neighbors_nodup _ _)] at sizes
  exact sizes

theorem pad_clone_degree {g : Edges} (safe : Loopless g) {x : Nat} (hx : x ∈ vertices (blow (pad g))) :
    21 ≤ (neighbors (blow (pad g)) x).length := by
  obtain ⟨u,hu,i,rfl⟩ := vertices_blow.mp hx
  have old := pad_degree safe hu
  have bound := blow_degree (g := pad g) (u := u) i
  omega

theorem dense_pad {g : Edges} (safe : Loopless g) : Dense (blow (pad g)) :=
  fun _ hx => (by decide : 8 ≤ 21).trans (pad_clone_degree safe hx)

theorem boundary_degree_bound {g : Edges} (safe : Loopless g)
    {xs roots : List Nat} {x : Nat} (xIn : x ∈ xs)
    (scope : ∀ e ∈ incident g xs,
      (e.1 ∈ xs ∨ e.1 ∈ roots) ∧ (e.2 ∈ xs ∨ e.2 ∈ roots)) :
    (neighbors g x).length+1 ≤ xs.length+roots.length := by
  let privateNames := xs.toFinset.erase x
  have sub : (neighbors g x).toFinset ⊆ privateNames ∪ roots.toFinset := by
    intro y hy
    have adj := neighbors_iff.mp (List.mem_toFinset.mp hy)
    have apart : y ≠ x := by
      intro eq
      subst y
      exact safe x (adj.elim id id)
    have inScope : y ∈ xs ∨ y ∈ roots := by
      rcases adj with left | right
      · exact (scope _ (incident_iff.mpr ⟨left,.inl xIn⟩)).2
      · exact (scope _ (incident_iff.mpr ⟨right,.inr xIn⟩)).1
    exact inScope.elim
      (fun h => Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨apart,List.mem_toFinset.mpr h⟩))
      (fun h => Finset.mem_union_right _ (List.mem_toFinset.mpr h))
  have count := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [List.toFinset_card_of_nodup (Pivot.neighbors_nodup _ _)] at count
  have erase := Finset.card_erase_add_one (List.mem_toFinset.mpr xIn)
  change privateNames.card+1 = xs.toFinset.card at erase
  have a := List.toFinset_card_le xs
  have b := List.toFinset_card_le roots
  omega

theorem small_boundary_impossible {g : Edges} (safe : Loopless g) (dense : Dense g)
    {xs roots : List Nat} {x : Nat} (maxInside : xs.length ≤ 6) (maxOutside : roots.length ≤ 2)
    (xIn : x ∈ xs) (xLive : x ∈ vertices g)
    (scope : ∀ e ∈ incident g xs,
      (e.1 ∈ xs ∨ e.1 ∈ roots) ∧ (e.2 ∈ xs ∨ e.2 ∈ roots)) : False := by
  have localBound := boundary_degree_bound safe xIn scope
  have old := dense x xLive
  omega

theorem dense_no_two_offer {g : Edges} (safe : Loopless g) (dense : Dense g)
    {u v : Nat} {xs : List Nat} (inside : xs ⊆ vertices g) :
    TwoBoundary.offer g u v xs = none := by
  by_cases h : TwoBoundary.screen g u v xs = true
  · obtain ⟨lo,hi,_,_,_,scope⟩ := TwoBoundary.screen_exact.mp h
    cases xs with
    | nil => simp at lo
    | cons x xs =>
      have kept (e : Nat × Nat) (he : e ∈ incident g (x::xs)) :
          (e.1 ∈ x::xs ∨ e.1 ∈ [u,v]) ∧ (e.2 ∈ x::xs ∨ e.2 ∈ [u,v]) := by
        simpa [or_assoc] using scope e he
      exact (small_boundary_impossible safe dense hi (roots := [u,v]) (by simp)
        List.mem_cons_self (inside List.mem_cons_self) kept).elim
  · simp [TwoBoundary.offer,h]

theorem dense_no_one_offer {g : Edges} (safe : Loopless g) (dense : Dense g)
    {u : Nat} {xs : List Nat} (inside : xs ⊆ vertices g) : Pendant.offer g u xs = none := by
  cases xs with
  | nil =>
    have empty : incident g [] = [] := by simp [incident]
    have a : Pendant.cost [] [u] [] = some 0 := rfl
    have b : Pendant.cost [] [] [] = some 0 := rfl
    simp [Pendant.offer,Pendant.profile_eq,empty,a,b,Pendant.combine]
  | cons x xs =>
    by_cases h : Pendant.screen g u (x :: xs) = true
    · obtain ⟨hi,_,scope⟩ := Pendant.screen_exact.mp h
      have kept (e : Nat × Nat) (he : e ∈ incident g (x::xs)) :
          (e.1 ∈ x::xs ∨ e.1 ∈ [u]) ∧ (e.2 ∈ x::xs ∨ e.2 ∈ [u]) := by
        simpa using scope e he
      exact (small_boundary_impossible safe dense hi (roots := [u]) (by simp)
        List.mem_cons_self (inside List.mem_cons_self) kept).elim
    · simp [Pendant.offer,h]

theorem dense_single_stops {g : Edges} (safe : Loopless g) (dense : Dense g) :
    TwoBoundary.extra g = none := by
  have probe (q : TwoBoundary.Candidate) : TwoBoundary.probe g q = none :=
    dense_no_two_offer safe dense (TwoBoundary.region_inside g q)
  have find : TwoBoundary.pick g = none :=
    List.find?_eq_none.mpr (fun q _ => by simp [probe q])
  simp [TwoBoundary.extra,find]

theorem dense_pendant_stops {g : Edges} (safe : Loopless g) (dense : Dense g) :
    Pendant.extra g = none := by
  have probe (e : Nat × Nat) : Pendant.probe g e = none :=
    dense_no_one_offer safe dense (Pendant.region_inside ..)
  have find : Pendant.pick g = none :=
    List.find?_eq_none.mpr (fun e _ => by simp [probe e])
  simp [Pendant.extra,find]

theorem dense_merge_stops {g : Edges} (safe : Loopless g) (dense : Dense g) :
    TwoBoundary.Saturation.merged g = none := by
  have no (q : TwoBoundary.Saturation.Pairing) (active : q ∈ TwoBoundary.Saturation.pairs g) :
      TwoBoundary.Saturation.mergeProbe g q = none := by
    obtain ⟨a,ha,row⟩ := List.mem_flatMap.mp active
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp row
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
    have inside : (TwoBoundary.region g p ++ TwoBoundary.region g r).dedup ⊆ vertices g := by
      intro x hx
      exact (List.mem_append.mp (List.mem_dedup.mp hx)).elim
        (fun first => TwoBoundary.region_inside g p first) (fun last => TwoBoundary.region_inside g r last)
    have miss := dense_no_two_offer (u := p.1.1) (v := p.2) safe dense inside
    simp [TwoBoundary.Saturation.mergeProbe,miss]
  have find : TwoBoundary.Saturation.mergePick g = none := List.find?_eq_none.mpr
    (fun q present => by simp [no q present])
  simp [TwoBoundary.Saturation.merged,find]

private theorem blow_no_domination {g : Edges} (safe : Loopless g) {x : Nat} (hx : x ∈ vertices (blow g))
    (y : Nat) : ¬Neighborhood.Dominates (blow g) x y := by
  intro dom
  have near := Neighborhood.dominator_neighbor dom
  have hy : y ∈ vertices (blow g) := (List.mem_filter.mp near).1
  obtain ⟨u,_,i,rfl⟩ := vertices_blow.mp hx
  obtain ⟨v,_,j,rfl⟩ := vertices_blow.mp hy
  let l : Port := if j = 0 then 1 else 0
  have diff : l ≠ j := by by_cases h : j = 0 <;> simp [l,h,ne_comm]
  have base := tagged_adj.mp (neighbors_iff.mp near)
  have neighbor : tag v l ∈ neighbors (blow g) (tag u i) := neighbors_iff.mpr (tagged_adj.mpr base)
  have must := dom.2.2 (List.mem_cons_of_mem _ neighbor)
  rcases List.mem_cons.mp must with equal | nearTwin
  · exact diff (tag_eq equal).2
  · exact safe v ((tagged_adj.mp (neighbors_iff.mp nearTwin)).elim id id)

private theorem pad_triangle {g : Edges} {u : Nat} (hu : u ∈ vertices (pad g)) :
    ∃ a b : Nat,Adjoins (pad g) u a ∧ Adjoins (pad g) u b ∧ Adjoins (pad g) a b := by
  obtain ⟨v,hv,i,rfl⟩ := vertices_pad.mp hu
  have frameTriangle : ∀ i : Port,∃ a b : Port,
      Adjoins localEdges i a ∧ Adjoins localEdges i b ∧ Adjoins localEdges a b := by decide +kernel
  obtain ⟨a,b,first,last,side⟩ := frameTriangle i
  have lift {x y : Port} (h : Adjoins localEdges x y) : Adjoins (pad g) (tag v x) (tag v y) :=
    h.imp (frame_edge hv) (frame_edge hv)
  exact ⟨tag v a,tag v b,lift first,lift last,lift side⟩

private theorem blow_crown_misses {g : Edges} {x : Nat} (hx : x ∈ vertices (blow (pad g))) :
    Neighborhood.Crown.probe (blow (pad g)) x = none := by
  obtain ⟨u,hu,i,rfl⟩ := vertices_blow.mp hx
  obtain ⟨a,b,first,last,edge⟩ := pad_triangle hu
  have an : tag a 0 ∈ neighbors (blow (pad g)) (tag u i) := neighbors_iff.mpr (tagged_adj.mpr first)
  have bn : tag b 0 ∈ neighbors (blow (pad g)) (tag u i) := neighbors_iff.mpr (tagged_adj.mpr last)
  have bad : Neighborhood.Crown.independent (blow (pad g)) (neighbors (blow (pad g)) (tag u i)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have no := Neighborhood.Crown.independent_exact.mp h
    have side : Adjoins (blow (pad g)) (tag a 0) (tag b 0) := tagged_adj.mpr edge
    exact side.elim (fun h => no _ h ⟨an,bn⟩) (fun h => no _ h ⟨bn,an⟩)
  simp [Neighborhood.Crown.probe,Neighborhood.Crown.accept,bad]

private theorem dense_settled {g : Edges} (safe : Loopless g) (dense : Dense g) :
    Leaves.Closure.Joint.Settled g := by
  refine ⟨?_,?_,?_⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun v hv => safe v (Leaves.Closure.Joint.loop_pin_iff.mp hv)
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨u,hu,offer⟩ := Leaves.hub_iff.mp hv
    have eq := (Leaves.mate_some.mp (Leaves.offer_some offer).1).1
    have count := dense u hu
    simp [eq] at count
  · intro v hv
    cases found : Leaves.Closure.Folding.mark g v with
    | none => rfl
    | some p =>
      have ⟨eq,neigh,_⟩ := Leaves.Closure.Folding.mark_exact.mp found
      rw [eq] at neigh
      have count := dense v hv
      simp [neigh] at count

theorem old_fixed {g : Edges} (safe : Loopless g) : DoubleCover.Tie.simplify (blow (pad g)) = none := by
  let graph := blow (pad g)
  have loop : Loopless graph := blow_loopless (loopless_pad safe)
  have dense : Dense graph := dense_pad safe
  have near : Neighborhood.simplify graph = none := (Neighborhood.simplify_none _).mpr
    ⟨dense_settled loop dense,fun _ hx => blow_no_domination (loopless_pad safe) hx⟩
  have prior : Neighborhood.Crown.simplify graph = none := (Neighborhood.Crown.simplify_none _).mpr
    ⟨near,fun _ h => blow_crown_misses h⟩
  have noneTight := blow_no_tight (pad_no_tight g)
  have stop := (DoubleCover.Tie.pick_none_tight graph).mpr noneTight
  let s := MatchingCover.recover (DoubleCover.lifted graph)
  have no : DoubleCover.both graph s.toFinset = ∅ :=
    (DoubleCover.Tie.pick_none graph).mp stop _ (DoubleCover.recovered_optimal _)
  have pinsEmpty : DoubleCover.pins graph s = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    have contains := List.mem_toFinset.mpr hv
    rw [DoubleCover.pins_set graph s,no] at contains
    exact Finset.notMem_empty _ contains
  have batch : DoubleCover.extra graph = none := by
    change (if (DoubleCover.pins graph s).isEmpty then none else
      some (Pivot.drop graph (DoubleCover.pins graph s),(DoubleCover.pins graph s).length)) = none
    rw [pinsEmpty]
    rfl
  have older : DoubleCover.simplify graph = none := by simp [DoubleCover.simplify,prior,batch]
  change DoubleCover.Tie.simplify graph = none
  simp [DoubleCover.Tie.simplify,older,DoubleCover.Tie.extra,stop]

theorem saturated_fixed {g : Edges} (safe : Loopless g) :
    TwoBoundary.Saturation.simplify (blow (pad g)) = none := by
  let graph := blow (pad g)
  have noLoops : Loopless graph := blow_loopless (loopless_pad safe)
  have degree : Dense graph := dense_pad safe
  have one := dense_pendant_stops noLoops degree
  have two := dense_single_stops noLoops degree
  have merge := dense_merge_stops noLoops degree
  have old : DoubleCover.Tie.simplify graph = none := old_fixed safe
  change TwoBoundary.Saturation.simplify graph = none
  simp [TwoBoundary.Saturation.simplify,two,merge,Pendant.simplify,one,old]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SaturationClones
