import ResidualProbeSharedSeedPairWeightedTwinsClosure

/-! Two cover costs suffice when all single boundary demands attain the joint demand cost. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverPlateau

open Cslib.Logic.PL Cslib.Complexity
open DoubleCover.Tie.FixedPoint (Adjoins)
open TwinQuotient (WeightedQuery readWeight weightedWithin)
open WeightedTwins (adjacent_iff)

def inner (g : Edges) (xs : List Nat) : Edges :=
  g.filter fun e => xs.contains e.1 && xs.contains e.2

def need (g : Edges) (xs : List Nat) (z : Nat) : List Nat := xs.filter (adjacent g z)

def ports (g : Edges) (xs : List Nat) : List Nat :=
  (vertices g).filter fun z => !xs.contains z && xs.any (adjacent g z)

def allNeed (g : Edges) (xs : List Nat) : List Nat :=
  xs.filter fun x => (ports g xs).any fun z => adjacent g z x

theorem mem_inner {g : Edges} {xs : List Nat} {e : Nat × Nat} :
    e ∈ inner g xs ↔ e ∈ g ∧ e.1 ∈ xs ∧ e.2 ∈ xs := by
  simp [inner,List.mem_filter,Bool.and_eq_true]

theorem mem_need {g : Edges} {xs : List Nat} {z x : Nat} :
    x ∈ need g xs z ↔ x ∈ xs ∧ Adjoins g z x := by
  simp [need,adjacent_iff]

theorem mem_ports {g : Edges} {xs : List Nat} {z : Nat} :
    z ∈ ports g xs ↔ z ∉ xs ∧ ∃ x ∈ xs, Adjoins g z x := by
  have no : (!xs.contains z) = true ↔ z ∉ xs := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr List.contains_iff_mem
  simp only [ports,List.mem_filter,Bool.and_eq_true,no,List.any_eq_true,adjacent_iff]
  refine ⟨And.right,?_⟩
  intro h
  obtain ⟨x,_,edge⟩ := h.2
  refine ⟨vertices_iff.mpr (edge.elim (fun hz => ⟨(z,x),hz,.inl rfl⟩)
    (fun hz => ⟨(x,z),hz,.inr rfl⟩)),h⟩

theorem mem_allNeed {g : Edges} {xs : List Nat} {x : Nat} :
    x ∈ allNeed g xs ↔ x ∈ xs ∧ ∃ z ∈ ports g xs, Adjoins g z x := by
  simp [allNeed,List.any_eq_true,adjacent_iff]

noncomputable def demand (g : Edges) (xs : List Nat) (o : Finset Nat) : Finset Nat := by
  classical
  exact xs.toFinset.filter fun x => ∃ z ∈ ports g xs, z ∉ o ∧ Adjoins g z x

theorem mem_demand {g : Edges} {xs : List Nat} {o : Finset Nat} {x : Nat} :
    x ∈ demand g xs o ↔ x ∈ xs ∧ ∃ z ∈ ports g xs, z ∉ o ∧ Adjoins g z x := by
  classical
  simp [demand]

def score (table : Edges) (s : Finset Nat) : Nat := ∑ x ∈ s, readWeight table x

def LocalCover (g : Edges) (xs : List Nat) (forced s : Finset Nat) : Prop :=
  s ⊆ xs.toFinset ∧ forced ⊆ s ∧ edgeCover (inner g xs) s

structure LocalMin (g table : Edges) (xs : List Nat) (forced : Finset Nat) (cost : Nat) : Prop where
  exists_cover : ∃ s, LocalCover g xs forced s ∧ score table s = cost
  lower : ∀ s, LocalCover g xs forced s → cost ≤ score table s

theorem localCover_shrink {g : Edges} {xs : List Nat} {a b s : Finset Nat}
    (h : LocalCover g xs b s) (sub : a ⊆ b) : LocalCover g xs a s :=
  ⟨h.1,sub.trans h.2.1,h.2.2⟩

theorem localMin_mono {g table : Edges} {xs : List Nat} {a b : Finset Nat} {lo hi : Nat}
    (low : LocalMin g table xs a lo) (high : LocalMin g table xs b hi) (sub : a ⊆ b) : lo ≤ hi := by
  obtain ⟨s,hs,cost⟩ := high.exists_cover
  exact cost ▸ low.lower s (localCover_shrink hs sub)

structure Plateau (g table : Edges) (xs : List Nat) (lo hi : Nat) : Prop where
  empty : LocalMin g table xs ∅ lo
  total : LocalMin g table xs (allNeed g xs).toFinset hi
  each : ∀ z ∈ ports g xs, LocalMin g table xs (need g xs z).toFinset hi

theorem plateau_order {g table : Edges} {xs : List Nat} {lo hi : Nat}
    (profile : Plateau g table xs lo hi) : lo ≤ hi :=
  localMin_mono profile.empty profile.total (Finset.empty_subset _)

theorem demand_min {g table : Edges} {xs : List Nat} {lo hi : Nat}
    (profile : Plateau g table xs lo hi) (o : Finset Nat) :
    LocalMin g table xs (demand g xs o)
      (if (ports g xs).toFinset ⊆ o then lo else hi) := by
  by_cases all : (ports g xs).toFinset ⊆ o
  · rw [ite_eq_left all]
    have empty : demand g xs o = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,z,hz,absent,_⟩ := mem_demand.mp hx
      exact absent (all (List.mem_toFinset.mpr hz))
    exact empty ▸ profile.empty
  · rw [ite_eq_right all]
    obtain ⟨z,hz,absent⟩ := Finset.not_subset.mp all
    have port := List.mem_toFinset.mp hz
    refine ⟨?_,?_⟩
    · obtain ⟨s,hit,eq⟩ := profile.total.exists_cover
      refine ⟨s,localCover_shrink hit ?_,eq⟩
      intro x hx
      obtain ⟨inside,y,hy,_,edge⟩ := mem_demand.mp hx
      exact List.mem_toFinset.mpr (mem_allNeed.mpr ⟨inside,y,hy,edge⟩)
    · intro s hit
      apply (profile.each z port).lower s (localCover_shrink hit ?_)
      intro x hx
      obtain ⟨inside,edge⟩ := mem_need.mp (List.mem_toFinset.mp hx)
      exact mem_demand.mpr ⟨inside,z,port,absent,edge⟩

theorem plateau_iff_profile {g table : Edges} {xs : List Nat} {lo hi : Nat}
    (nonempty : ∃ z, z ∈ ports g xs) :
    Plateau g table xs lo hi ↔ ∀ o : Finset Nat,
      LocalMin g table xs (demand g xs o)
        (if (ports g xs).toFinset ⊆ o then lo else hi) := by
  refine ⟨demand_min,?_⟩
  intro exactProfile
  let p := (ports g xs).toFinset
  have full : demand g xs p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨_,z,hz,missing,_⟩ := mem_demand.mp hx
    exact missing (List.mem_toFinset.mpr hz)
  have empty : demand g xs ∅ = (allNeed g xs).toFinset := by
    ext x
    simp [mem_demand,mem_allNeed]
  obtain ⟨somePort,active⟩ := nonempty
  have missesAll : ¬p ⊆ ∅ := fun h => Finset.notMem_empty _ (h (List.mem_toFinset.mpr active))
  refine ⟨?_,?_,?_⟩
  · have h := exactProfile p
    change LocalMin g table xs (demand g xs p) (if p ⊆ p then lo else hi) at h
    simpa only [full,ite_eq_left (Finset.Subset.refl p)] using h
  · have h := exactProfile ∅
    change LocalMin g table xs (demand g xs ∅) (if p ⊆ ∅ then lo else hi) at h
    simpa only [empty,ite_eq_right missesAll] using h
  · intro z hz
    have concerns : demand g xs (p.erase z) = (need g xs z).toFinset := by
      ext x
      rw [mem_demand,List.mem_toFinset,mem_need]
      constructor
      · rintro ⟨inside,y,hy,absent,link⟩
        have same : y = z := by
          by_contra different
          exact absent (Finset.mem_erase.mpr ⟨different,List.mem_toFinset.mpr hy⟩)
        exact ⟨inside,same ▸ link⟩
      · rintro ⟨inside,link⟩
        exact ⟨inside,z,hz,Finset.notMem_erase _ _,link⟩
    have h := exactProfile (p.erase z)
    have misses : ¬p ⊆ p.erase z := fun gone => Finset.notMem_erase _ _ (gone (List.mem_toFinset.mpr hz))
    change LocalMin g table xs (demand g xs (p.erase z)) (if p ⊆ p.erase z then lo else hi) at h
    simpa only [concerns,ite_eq_right misses] using h

private theorem cover_adj {g : Edges} {s : Finset Nat} {x z : Nat}
    (cover : edgeCover g s) (edge : Adjoins g x z) : x ∈ s ∨ z ∈ s :=
  edge.elim (cover (x,z)) (fun he => Or.symm (cover (z,x) he))

theorem original_split {g : Edges} {xs : List Nat} {s : Finset Nat} (cover : edgeCover g s) :
    edgeCover (Pivot.drop g xs) (s \ xs.toFinset) ∧
      LocalCover g xs (demand g xs (s \ xs.toFinset)) (s ∩ xs.toFinset) := by
  refine ⟨?_,Finset.inter_subset_right,?_,?_⟩
  · intro e he
    obtain ⟨he,first,second⟩ := Pivot.drop_iff.mp he
    exact (cover e he).imp (fun h => Finset.mem_sdiff.mpr ⟨h,by simpa⟩)
      (fun h => Finset.mem_sdiff.mpr ⟨h,by simpa⟩)
  · intro x hx
    obtain ⟨inside,z,hz,missing,edge⟩ := mem_demand.mp hx
    have outside := (mem_ports.mp hz).1
    have miss : z ∉ s := fun hit => missing (Finset.mem_sdiff.mpr ⟨hit,by simpa⟩)
    exact Finset.mem_inter.mpr ⟨(cover_adj cover edge).resolve_left miss,List.mem_toFinset.mpr inside⟩
  · intro e he
    obtain ⟨he,first,second⟩ := mem_inner.mp he
    exact (cover e he).imp (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr first⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr second⟩)

theorem original_join {g : Edges} {xs : List Nat} {o s : Finset Nat}
    (outer : edgeCover (Pivot.drop g xs) o) (localHit : LocalCover g xs (demand g xs o) s) :
    edgeCover g (o ∪ s) := by
  intro ⟨x,y⟩ edge
  change x ∈ o ∪ s ∨ y ∈ o ∪ s
  have boundary {u v : Nat} (inside : u ∈ xs) (outside : v ∉ xs) (h : Adjoins g v u) :
      u ∈ s ∨ v ∈ o := by
    by_cases kept : v ∈ o
    · exact .inr kept
    · exact .inl (localHit.2.1 (mem_demand.mpr
        ⟨inside,v,mem_ports.mpr ⟨outside,u,inside,h⟩,kept,h⟩))
  by_cases hx : x ∈ xs
  · by_cases hy : y ∈ xs
    · exact (localHit.2.2 _ (mem_inner.mpr ⟨edge,hx,hy⟩)).imp
        (fun h => Finset.mem_union_right _ h) (fun h => Finset.mem_union_right _ h)
    · exact (boundary hx hy (.inr edge)).imp (fun h => Finset.mem_union_right _ h)
        (fun h => Finset.mem_union_left _ h)
  · by_cases hy : y ∈ xs
    · exact (boundary hy hx (.inl edge)).symm.imp (fun h => Finset.mem_union_left _ h)
        (fun h => Finset.mem_union_right _ h)
    · exact (outer _ (Pivot.drop_iff.mpr ⟨edge,hx,hy⟩)).imp
        (fun h => Finset.mem_union_left _ h) (fun h => Finset.mem_union_left _ h)

def replacement (g : Edges) (xs : List Nat) (r : Nat) : Edges :=
  Pivot.drop g xs ++ (ports g xs).map (r, ·)

theorem replacement_cover {g : Edges} {xs : List Nat} {r : Nat} {u : Finset Nat} :
    edgeCover (replacement g xs r) u ↔
      edgeCover (Pivot.drop g xs) u ∧ (r ∈ u ∨ (ports g xs).toFinset ⊆ u) := by
  constructor
  · intro hit
    refine ⟨fun e he => hit e (List.mem_append_left _ he),?_⟩
    by_cases selected : r ∈ u
    · exact .inl selected
    · refine .inr fun z hz => ?_
      exact (hit (r,z) (List.mem_append_right _ (List.mem_map.mpr
        ⟨z,List.mem_toFinset.mp hz,rfl⟩))).resolve_left selected
  · rintro ⟨base,links⟩ e he
    rcases List.mem_append.mp he with before | link
    · exact base e before
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp link
      exact links.imp id (fun all => all (List.mem_toFinset.mpr hz))

private theorem score_mono {table : Edges} {s t : Finset Nat} (sub : s ⊆ t) :
    score table s ≤ score table t := Finset.sum_le_sum_of_subset sub

private theorem score_union {table : Edges} {s t : Finset Nat} (h : Disjoint s t) :
    score table (s ∪ t) = score table s + score table t :=
  Finset.sum_union h

private theorem score_split (table : Edges) (s t : Finset Nat) :
    score table s = score table (s \ t) + score table (s ∩ t) := by
  rw [← score_union (Finset.disjoint_left.mpr
    (fun _ h j => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp j).2))]
  congr 1
  ext x
  by_cases h : x ∈ t <;> simp_all

def retable (table : Edges) (r delta : Nat) : Edges := (r,delta) :: table

theorem retable_here (table : Edges) (r delta : Nat) : readWeight (retable table r delta) r = delta := by
  simp [retable,readWeight]

private theorem retable_outside (table : Edges) (r delta : Nat) (o : Finset Nat) (hr : r ∉ o) :
    score (retable table r delta) o = score table o := by
  apply Finset.sum_congr rfl
  intro x hx
  have different : r ≠ x := fun eq => hr (eq ▸ hx)
  simp [retable,readWeight,different]

def reduced (q : WeightedQuery) (xs : List Nat) (r lo hi : Nat) : WeightedQuery :=
  ((replacement q.1.1 xs r,retable q.1.2 r (hi-lo)),q.2-lo)

theorem reduction_exact (q : WeightedQuery) {xs : List Nat} {r lo hi : Nat}
    (hr : r ∈ xs) (profile : Plateau q.1.1 q.1.2 xs lo hi) :
    weightedWithin q ↔ lo ≤ q.2 ∧ weightedWithin (reduced q xs r lo hi) := by
  classical
  let tab := retable q.1.2 r (hi-lo)
  have order := plateau_order profile
  constructor
  · rintro ⟨s,hit,lim⟩
    let o := s \ xs.toFinset
    have separated := original_split (xs := xs) hit
    have least := (demand_min profile o).lower _ separated.2
    have add := score_split q.1.2 s xs.toFinset
    change score q.1.2 s ≤ q.2 at lim
    have away : r ∉ o := fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hr)
    have reweight := retable_outside q.1.2 r (hi-lo) o away
    have finish (t : Finset Nat) (covers : edgeCover (replacement q.1.1 xs r) t)
        (cost : lo + score tab t ≤ q.2) :
        lo ≤ q.2 ∧ weightedWithin (reduced q xs r lo hi) := by
      refine ⟨by omega,t,covers,?_⟩
      change score tab t ≤ q.2-lo
      omega
    by_cases all : (ports q.1.1 xs).toFinset ⊆ o
    · apply finish o (replacement_cover.mpr ⟨separated.1,.inr all⟩)
      rw [ite_eq_left all] at least
      change score q.1.2 s = score q.1.2 o + _ at add
      rw [show score tab o = score q.1.2 o from reweight]
      omega
    · have ext := Pendant.cover_mono (Finset.subset_insert r o) separated.1
      apply finish (insert r o) (replacement_cover.mpr ⟨ext,.inl (Finset.mem_insert_self _ _)⟩)
      rw [ite_eq_right all] at least
      change score q.1.2 s = score q.1.2 o + _ at add
      have inserted : score tab (insert r o) = hi-lo + score q.1.2 o := by
        unfold score at ⊢
        rw [Finset.sum_insert away]
        change readWeight (retable q.1.2 r (hi-lo)) r + score tab o = _
        rw [retable_here,reweight]
        rfl
      rw [inserted]
      omega
  · rintro ⟨budget,u,hit,lim⟩
    let o := u \ xs.toFinset
    change score tab u ≤ q.2-lo at lim
    obtain ⟨outer,boundary⟩ := replacement_cover.mp hit
    have portsOutside : (ports q.1.1 xs).toFinset ⊆ u → (ports q.1.1 xs).toFinset ⊆ o :=
      fun all z hz => Finset.mem_sdiff.mpr ⟨all hz,by
        simpa using (mem_ports.mp (List.mem_toFinset.mp hz)).1⟩
    have outerKeep : edgeCover (Pivot.drop q.1.1 xs) o := by
      intro e he
      obtain ⟨_,ha,hb⟩ := Pivot.drop_iff.mp he
      exact (outer e he).imp (fun h => Finset.mem_sdiff.mpr ⟨h,by simpa⟩)
        (fun h => Finset.mem_sdiff.mpr ⟨h,by simpa⟩)
    obtain ⟨s,localHit,hCost⟩ := (demand_min profile o).exists_cover
    have disjoint : Disjoint o s := Finset.disjoint_left.mpr
      (fun _ outside inside => (Finset.mem_sdiff.mp outside).2 (localHit.1 inside))
    have away : r ∉ o := fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hr)
    have reweight : score tab o = score q.1.2 o := retable_outside _ _ _ _ away
    refine ⟨o ∪ s,original_join outerKeep localHit,?_⟩
    change score q.1.2 (o ∪ s) ≤ q.2
    rw [score_union disjoint,hCost,← reweight]
    by_cases all : (ports q.1.1 xs).toFinset ⊆ o
    · rw [ite_eq_left all]
      have sub : o ⊆ u := Finset.sdiff_subset
      have lower := score_mono (table := tab) sub
      omega
    · rw [ite_eq_right all]
      have selected := boundary.resolve_right (fun h => all (portsOutside h))
      have sub : insert r o ⊆ u := Finset.insert_subset_iff.mpr ⟨selected,Finset.sdiff_subset⟩
      have lower := score_mono (table := tab) sub
      have inserted : score tab (insert r o) = hi-lo + score tab o := by
        unfold score at ⊢
        rw [Finset.sum_insert away]
        exact congrArg (· + score tab o) (retable_here _ _ _)
      rw [inserted] at lower
      omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverPlateau
