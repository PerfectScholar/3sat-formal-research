import ResidualProbeSharedSeedPairCoverConstantProfile

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FreeProjection

open DoubleCover.Tie.FixedPoint (Adjoins)
open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (LocalCover LocalMin demand inner need ports score)
open ConstantProfile (freeNames mem_free)
open DemandUnions (Names)

def strip (q : WeightedQuery) (xs : Names) : WeightedQuery :=
  ((Pivot.drop q.1.1 (freeNames q.1.2 xs),q.1.2),q.2)

def live (q : WeightedQuery) (xs : Names) : Names := xs.filter (vertices q.1.1).contains

def project (q : WeightedQuery) (xs : Names) : WeightedQuery × Names :=
  let next := strip q xs
  (next,live next xs)

theorem mem_live {q : WeightedQuery} {xs : Names} {x : Nat} :
    x ∈ live q xs ↔ x ∈ xs ∧ x ∈ vertices q.1.1 := by
  simp [live]

theorem strip_edge {q : WeightedQuery} {xs : Names} {e : Nat × Nat} :
    e ∈ (strip q xs).1.1 ↔ e ∈ q.1.1 ∧ e.1 ∉ freeNames q.1.2 xs ∧ e.2 ∉ freeNames q.1.2 xs :=
  Pivot.drop_iff

theorem strip_vertices {q : WeightedQuery} {xs : Names} {x : Nat}
    (h : x ∈ vertices (strip q xs).1.1) : x ∈ vertices q.1.1 ∧ x ∉ freeNames q.1.2 xs := by
  obtain ⟨e,he,seen⟩ := vertices_iff.mp h
  obtain ⟨before,left,right⟩ := strip_edge.mp he
  exact ⟨vertices_iff.mpr ⟨e,before,seen⟩,seen.elim (· ▸ left) (· ▸ right)⟩

theorem live_positive {q : WeightedQuery} {xs : Names} {x : Nat} (h : x ∈ live (strip q xs) xs) :
    0 < readWeight q.1.2 x := by
  obtain ⟨scope,visible⟩ := mem_live.mp h
  exact Nat.pos_of_ne_zero (fun z => (strip_vertices visible).2 (mem_free.mpr ⟨scope,z⟩))

private theorem adjoins_strip {q : WeightedQuery} {xs : Names} {x y : Nat} :
    Adjoins (strip q xs).1.1 x y ↔
      Adjoins q.1.1 x y ∧ x ∉ freeNames q.1.2 xs ∧ y ∉ freeNames q.1.2 xs := by
  constructor
  · rintro (direct | reverse)
    · obtain ⟨e,hx,hy⟩ := strip_edge.mp direct
      exact ⟨.inl e,hx,hy⟩
    · obtain ⟨e,hy,hx⟩ := strip_edge.mp reverse
      exact ⟨.inr e,hx,hy⟩
  · rintro ⟨direct | reverse,hx,hy⟩
    · exact .inl (strip_edge.mpr ⟨direct,hx,hy⟩)
    · exact .inr (strip_edge.mpr ⟨reverse,hy,hx⟩)

private theorem adjoins_active {g : Edges} {x y : Nat} (h : Adjoins g x y) :
    x ∈ vertices g ∧ y ∈ vertices g := by
  rcases h with direct | reverse
  · exact ⟨vertices_iff.mpr ⟨(x,y),direct,.inl rfl⟩,vertices_iff.mpr ⟨(x,y),direct,.inr rfl⟩⟩
  · exact ⟨vertices_iff.mpr ⟨(y,x),reverse,.inr rfl⟩,vertices_iff.mpr ⟨(y,x),reverse,.inl rfl⟩⟩

theorem strip_inner {q : WeightedQuery} {xs : Names} {e : Nat × Nat} :
    e ∈ inner (strip q xs).1.1 (live (strip q xs) xs) ↔
      e ∈ inner q.1.1 xs ∧ e.1 ∉ freeNames q.1.2 xs ∧ e.2 ∉ freeNames q.1.2 xs := by
  constructor
  · intro h
    obtain ⟨he,a,b⟩ := CoverPlateau.mem_inner.mp h
    obtain ⟨original,one,two⟩ := strip_edge.mp he
    exact ⟨CoverPlateau.mem_inner.mpr ⟨original,(mem_live.mp a).1,(mem_live.mp b).1⟩,one,two⟩
  · rintro ⟨h,one,two⟩
    obtain ⟨original,a,b⟩ := CoverPlateau.mem_inner.mp h
    have he := strip_edge.mpr ⟨original,one,two⟩
    exact CoverPlateau.mem_inner.mpr ⟨he,
      mem_live.mpr ⟨a,vertices_iff.mpr ⟨e,he,.inl rfl⟩⟩,mem_live.mpr ⟨b,vertices_iff.mpr ⟨e,he,.inr rfl⟩⟩⟩

theorem demand_projection (q : WeightedQuery) (xs : Names) (outside : Finset Nat) :
    demand (strip q xs).1.1 (live (strip q xs) xs) outside =
      demand q.1.1 xs outside \ (freeNames q.1.2 xs).toFinset := by
  ext x
  simp only [Finset.mem_sdiff,List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨active,z,boundary,omitted,edge⟩ := CoverPlateau.mem_demand.mp h
    have zLive := (adjoins_active edge).1
    have zOff : z ∉ xs := fun zIn => (CoverPlateau.mem_ports.mp boundary).1 (mem_live.mpr ⟨zIn,zLive⟩)
    have oldEdge := (adjoins_strip.mp edge).1
    have xIn := (mem_live.mp active).1
    exact ⟨CoverPlateau.mem_demand.mpr
      ⟨xIn,z,CoverPlateau.mem_ports.mpr ⟨zOff,x,xIn,oldEdge⟩,omitted,oldEdge⟩,(adjoins_strip.mp edge).2.2⟩
  · rintro ⟨h,retained⟩
    obtain ⟨xIn,z,boundary,omitted,edge⟩ := CoverPlateau.mem_demand.mp h
    have zOff := (CoverPlateau.mem_ports.mp boundary).1
    have kept : Adjoins (strip q xs).1.1 z x :=
      adjoins_strip.mpr ⟨edge,fun zIn => zOff (mem_free.mp zIn).1,retained⟩
    have xLive : x ∈ live (strip q xs) xs := mem_live.mpr ⟨xIn,(adjoins_active kept).2⟩
    have nport := CoverPlateau.mem_ports.mpr ⟨fun hz => zOff (mem_live.mp hz).1,x,xLive,kept⟩
    exact CoverPlateau.mem_demand.mpr ⟨xLive,z,nport,omitted,kept⟩

theorem score_add_free (weights : Edges) (xs : Names) (s : Finset Nat) :
    score weights (s ∪ (freeNames weights xs).toFinset) = score weights s := by
  let more := (freeNames weights xs).toFinset \ s
  have same : s ∪ more = s ∪ (freeNames weights xs).toFinset := by
    ext x
    simp only [more,Finset.mem_union,Finset.mem_sdiff]
    tauto
  have apart : Disjoint s more := Finset.disjoint_left.mpr
    (fun _ hs hm => (Finset.mem_sdiff.mp hm).2 hs)
  have value : score weights more = 0 := Finset.sum_eq_zero (fun _ hx =>
    (mem_free.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1)).2)
  rw [← same]
  calc
    score weights (s ∪ more) = score weights s + score weights more := Finset.sum_union apart
    _ = score weights s := by rw [value,Nat.add_zero]

theorem strip_exact (q : WeightedQuery) (xs : Names) : weightedWithin (strip q xs) ↔ weightedWithin q := by
  let free := (freeNames q.1.2 xs).toFinset
  constructor
  · rintro ⟨s,cover,limit⟩
    refine ⟨s ∪ free,?_,?_⟩
    · intro e he
      by_cases left : e.1 ∈ free
      · exact .inl (Finset.mem_union_right _ left)
      by_cases right : e.2 ∈ free
      · exact .inr (Finset.mem_union_right _ right)
      have kept := strip_edge.mpr ⟨he,fun h => left (List.mem_toFinset.mpr h),
        fun h => right (List.mem_toFinset.mpr h)⟩
      exact (cover e kept).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
    · change score q.1.2 (s ∪ free) ≤ q.2
      rw [score_add_free]
      exact limit
  · rintro ⟨s,cover,limit⟩
    exact ⟨s,fun e he => cover e (strip_edge.mp he).1,limit⟩

theorem local_restrict {q : WeightedQuery} {xs : Names} {outside s : Finset Nat}
    (h : LocalCover q.1.1 xs (demand q.1.1 xs outside) s) :
    LocalCover (strip q xs).1.1 (live (strip q xs) xs) (demand (strip q xs).1.1 (live (strip q xs) xs) outside)
      (s ∩ (live (strip q xs) xs).toFinset) := by
  refine ⟨Finset.inter_subset_right,?_,?_⟩
  · intro x hx
    refine Finset.mem_inter.mpr ⟨h.2.1 ?_,List.mem_toFinset.mpr (CoverPlateau.mem_demand.mp hx).1⟩
    rw [demand_projection] at hx
    exact (Finset.mem_sdiff.mp hx).1
  · intro e he
    have old := h.2.2 e (strip_inner.mp he).1
    have inside := (CoverPlateau.mem_inner.mp he).2
    exact old.imp (fun x => Finset.mem_inter.mpr ⟨x,List.mem_toFinset.mpr inside.1⟩)
      (fun x => Finset.mem_inter.mpr ⟨x,List.mem_toFinset.mpr inside.2⟩)

theorem local_extend {q : WeightedQuery} {xs : Names} {outside s : Finset Nat}
    (h : LocalCover (strip q xs).1.1 (live (strip q xs) xs) (demand (strip q xs).1.1 (live (strip q xs) xs) outside) s) :
    LocalCover q.1.1 xs (demand q.1.1 xs outside) (s ∪ (freeNames q.1.2 xs).toFinset) := by
  let free := (freeNames q.1.2 xs).toFinset
  have fits : free ⊆ xs.toFinset := fun _ v => List.mem_toFinset.mpr (mem_free.mp (List.mem_toFinset.mp v)).1
  refine ⟨Finset.union_subset (h.1.trans (fun _ v =>
    List.mem_toFinset.mpr (mem_live.mp (List.mem_toFinset.mp v)).1)) fits,?_,?_⟩
  · intro x hx
    by_cases yes : x ∈ free
    · exact Finset.mem_union_right _ yes
    · have kept : x ∈ demand (strip q xs).1.1 (live (strip q xs) xs) outside := by
        rw [demand_projection]
        exact Finset.mem_sdiff.mpr ⟨hx,yes⟩
      exact Finset.mem_union_left _ (h.2.1 kept)
  · intro e he
    by_cases a : e.1 ∈ free
    · exact .inl (Finset.mem_union_right _ a)
    by_cases b : e.2 ∈ free
    · exact .inr (Finset.mem_union_right _ b)
    have kept := strip_inner.mpr ⟨he,fun hx => a (List.mem_toFinset.mpr hx),
      fun hx => b (List.mem_toFinset.mpr hx)⟩
    exact (h.2.2 e kept).imp (Finset.mem_union_left _) (Finset.mem_union_left _)

theorem local_price_exact (q : WeightedQuery) (xs : Names) (outside : Finset Nat) (price : Nat) :
    LocalMin (strip q xs).1.1 q.1.2 (live (strip q xs) xs) (demand (strip q xs).1.1 (live (strip q xs) xs) outside) price ↔
      LocalMin q.1.1 q.1.2 xs (demand q.1.1 xs outside) price := by
  let free := (freeNames q.1.2 xs).toFinset
  let scope := (live (strip q xs) xs).toFinset
  have below (s : Finset Nat) : score q.1.2 (s ∩ scope) ≤ score q.1.2 s :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_left
  constructor
  · intro new
    obtain ⟨t,ht,eq⟩ := new.exists_cover
    refine ⟨⟨t ∪ free,local_extend ht,by rwa [score_add_free]⟩,?_⟩
    intro s h
    exact (new.lower _ (local_restrict h)).trans (below s)
  · intro old
    have lower (s : Finset Nat) (h : LocalCover (strip q xs).1.1 (live (strip q xs) xs)
        (demand (strip q xs).1.1 (live (strip q xs) xs) outside) s) : price ≤ score q.1.2 s := by
      have h₀ := old.lower _ (local_extend h)
      rwa [score_add_free] at h₀
    obtain ⟨s,hs,eq⟩ := old.exists_cover
    have restricted := local_restrict hs
    exact ⟨⟨s ∩ scope,restricted,Nat.le_antisymm (eq ▸ below s) (lower _ restricted)⟩,lower⟩

private theorem realized_union {g : Edges} {xs ps : Names} {mask : Finset Nat}
    (h : DemandUnions.UnionMask (ps.map (need g xs)) mask) :
    ∃ omitted ⊆ ps.toFinset, omitted.biUnion (fun z => (need g xs z).toFinset) = mask := by
  induction ps generalizing mask with
  | nil =>
    cases h
    exact ⟨∅,Finset.Subset.rfl,by simp⟩
  | cons p tail ih =>
    change DemandUnions.UnionMask (need g xs p :: tail.map (need g xs)) mask at h
    have intoCons : tail.toFinset ⊆ (p :: tail).toFinset := fun _ z =>
      List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp z))
    cases h with
    | skip _ h =>
      obtain ⟨o,scope,price⟩ := ih h
      exact ⟨o,scope.trans intoCons,price⟩
    | take _ h =>
      obtain ⟨o,scope,price⟩ := ih h
      refine ⟨insert p o,Finset.insert_subset_iff.mpr ⟨by simp,scope.trans intoCons⟩,?_⟩
      rw [Finset.biUnion_insert,price]

theorem full_state_realized {g : Edges} {xs row : Names}
    (h : row ∈ DemandUnions.full xs (DemandUnions.neighborhood g xs)) :
    ∃ outside, row.toFinset = demand g xs outside := by
  have inside : ∀ ns ∈ DemandUnions.neighborhood g xs, ns ⊆ xs := by
    intro ns h x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact (CoverPlateau.mem_need.mp hx).1
  have union := (DemandUnions.full_exact inside row.toFinset).mp ⟨row,h,rfl⟩
  obtain ⟨omitted,scope,price⟩ := realized_union (g := g) (xs := xs) (ps := ports g xs) union
  refine ⟨(ports g xs).toFinset \ omitted,price.symm.trans ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,inside⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨xIn,edge⟩ := CoverPlateau.mem_need.mp (List.mem_toFinset.mp inside)
    exact CoverPlateau.mem_demand.mpr ⟨xIn,z,List.mem_toFinset.mp (scope hz),
      fun against => (Finset.mem_sdiff.mp against).2 hz,edge⟩
  · intro hx
    obtain ⟨xIn,z,port,out,edge⟩ := CoverPlateau.mem_demand.mp hx
    have zIn : z ∈ omitted := Classical.byContradiction (fun missing =>
      out (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr port,missing⟩))
    exact Finset.mem_biUnion.mpr ⟨z,zIn,List.mem_toFinset.mpr (CoverPlateau.mem_need.mpr ⟨xIn,edge⟩)⟩

theorem projected_state_count (q : WeightedQuery) (xs : Names) :
    (DemandUnions.full (live (strip q xs) xs)
      (DemandUnions.neighborhood (strip q xs).1.1 (live (strip q xs) xs))).length ≤
    (DemandUnions.full xs (DemandUnions.neighborhood q.1.1 xs)).length := by
  let next := strip q xs
  let keep := live next xs
  let before := DemandUnions.full xs (DemandUnions.neighborhood q.1.1 xs)
  let after := DemandUnions.full keep (DemandUnions.neighborhood next.1.1 keep)
  let restrict (raw : Names) := keep.filter raw.contains
  have includes : after.toFinset ⊆ (before.map restrict).toFinset := by
    intro row hrow
    have here : row ∈ after := List.mem_toFinset.mp hrow
    obtain ⟨outside,admitted⟩ := full_state_realized here
    obtain ⟨original,origIn,origEq⟩ := DemandUnions.demand_represented q.1.1 xs outside
    have sameSet : (restrict original).toFinset = row.toFinset := by
      ext x
      rw [admitted]
      change x ∈ (keep.filter original.contains).toFinset ↔ x ∈ demand _ _ _
      simp only [List.mem_toFinset,List.mem_filter,List.contains_iff_mem]
      constructor
      · rintro ⟨active,prior⟩
        have asked : x ∈ demand q.1.1 xs outside := origEq ▸ List.mem_toFinset.mpr prior
        have no := (strip_vertices (mem_live.mp active).2).2
        rw [demand_projection]
        exact Finset.mem_sdiff.mpr ⟨asked,fun h => no (List.mem_toFinset.mp h)⟩
      · intro h
        have active := (CoverPlateau.mem_demand.mp h).1
        rw [demand_projection] at h
        exact ⟨active,List.mem_toFinset.mp (origEq.symm ▸ (Finset.mem_sdiff.mp h).1)⟩
    have can : DemandUnions.Canon keep (restrict original) := by
      unfold DemandUnions.Canon restrict
      apply List.filter_congr
      intro x hx
      apply Bool.eq_iff_iff.mpr
      simp [hx]
    have same := DemandUnions.canonical_unique can
      (DemandUnions.full_canonical _ _ _ here) sameSet
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨original,origIn,same⟩)
  have sizes := (Finset.card_le_card includes).trans (List.toFinset_card_le (before.map restrict))
  simpa only [show after.toFinset.card = after.length from
    List.toFinset_card_of_nodup (DemandUnions.full_nodup _ _),List.length_map] using sizes

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FreeProjection
