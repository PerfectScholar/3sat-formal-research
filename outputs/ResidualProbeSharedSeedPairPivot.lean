import ResidualProbeSharedSeedPairBipartiteNative

/-! Exact cover costs after branching on one vertex whose deletion is bipartite. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pivot

open Cslib.Logic.PL Cslib.Complexity

def Exact (es : Edges) (cost : Nat) : Prop :=
  (∃ s : Finset Nat,s ⊆ (vertices es).toFinset ∧ edgeCover es s ∧ s.card = cost) ∧
  ∀ s : Finset Nat,edgeCover es s → cost ≤ s.card

def drop (es : Edges) (force : List Nat) : Edges :=
  es.filter fun e => !(force.contains e.1 || force.contains e.2)

theorem drop_iff {es : Edges} {force : List Nat} {e : Nat × Nat} :
    e ∈ drop es force ↔ e ∈ es ∧ e.1 ∉ force ∧ e.2 ∉ force := by
  simp [drop,List.mem_filter,Bool.eq_false_iff]

theorem vertices_mono {a b : Edges} (sub : a ⊆ b) : vertices a ⊆ vertices b := by
  intro x hx
  obtain ⟨e,he,eq⟩ := vertices_iff.mp hx
  exact vertices_iff.mpr ⟨e,sub he,eq⟩

theorem bipartite_mono {a b : Edges} (sub : a ⊆ b) (ok : Bipartite b) : Bipartite a := by
  obtain ⟨a,works⟩ := ok
  exact ⟨a,fun e hi => works e (sub hi)⟩

def neighbors (es : Edges) (v : Nat) : List Nat :=
  (vertices es).filter fun w => adjacent es v w

theorem neighbors_iff {es : Edges} {v w : Nat} :
    w ∈ neighbors es v ↔ (v,w) ∈ es ∨ (w,v) ∈ es := by
  simp only [neighbors,List.mem_filter,adjacent,Bool.or_eq_true,List.contains_iff_mem]
  exact ⟨And.right,fun h => ⟨vertices_iff.mpr (h.elim
    (fun he => ⟨(v,w),he,Or.inr rfl⟩) (fun he => ⟨(w,v),he,Or.inl rfl⟩)),h⟩⟩

theorem neighbors_nodup (es : Edges) (u : Nat) : (neighbors es u).Nodup :=
  (List.nodup_dedup _).filter _

private theorem omit_subset {es : Edges} {u : Nat} :
    drop es (neighbors es u) ⊆ drop es [u] := by
  intro ⟨v,w⟩ used
  obtain ⟨inEs,left,right⟩ := drop_iff.mp used
  refine drop_iff.mpr ⟨inEs,?_,?_⟩
  · intro h
    have eq : v = u := List.mem_singleton.mp h
    subst v
    exact right (neighbors_iff.mpr (Or.inl inEs))
  · intro h
    have eq : w = u := List.mem_singleton.mp h
    subst w
    exact left (neighbors_iff.mpr (Or.inr inEs))

private theorem neighbors_forced {es : Edges} {u : Nat} {s : Finset Nat} (cover : edgeCover es s)
    (missing : u ∉ s) : (neighbors es u).toFinset ⊆ s := by
  intro x seen
  rcases neighbors_iff.mp (List.mem_toFinset.mp seen) with forward | reverse
  · exact (cover _ forward).resolve_left missing
  · exact (cover _ reverse).resolve_right missing

theorem force_exact {es : Edges} {force : List Nat} (unique : force.Nodup)
    (inside : force ⊆ vertices es) {cost : Nat} (best : Exact (drop es force) cost) :
    (∃ s : Finset Nat,s ⊆ (vertices es).toFinset ∧ force.toFinset ⊆ s ∧
      edgeCover es s ∧ s.card = force.length + cost) ∧
    ∀ s : Finset Nat,edgeCover es s → force.toFinset ⊆ s → force.length + cost ≤ s.card := by
  obtain ⟨⟨t,within,hit,count⟩,lower⟩ := best
  have len : force.toFinset.card = force.length := List.toFinset_card_of_nodup unique
  have disjoint : Disjoint force.toFinset t := by
    refine Finset.disjoint_left.mpr fun v fixed selected => ?_
    obtain ⟨e,he,hv⟩ := vertices_iff.mp (List.mem_toFinset.mp (within selected))
    obtain ⟨_,first,second⟩ := drop_iff.mp he
    rcases hv with rfl | rfl
    · exact first (List.mem_toFinset.mp fixed)
    · exact second (List.mem_toFinset.mp fixed)
  refine ⟨⟨force.toFinset ∪ t,?_,Finset.subset_union_left,?_,?_⟩,?_⟩
  · apply Finset.union_subset
    · exact fun _ hx => List.mem_toFinset.mpr (inside (List.mem_toFinset.mp hx))
    · exact fun _ hx => List.mem_toFinset.mpr
        (vertices_mono (fun _ he => (drop_iff.mp he).1) (List.mem_toFinset.mp (within hx)))
  · intro e he
    by_cases a : e.1 ∈ force
    · exact .inl (Finset.mem_union_left _ (List.mem_toFinset.mpr a))
    by_cases b : e.2 ∈ force
    · exact .inr (Finset.mem_union_left _ (List.mem_toFinset.mpr b))
    exact (hit e (drop_iff.mpr ⟨he,a,b⟩)).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
  · rw [Finset.card_union_of_disjoint disjoint,len,count]
  · intro s cover required
    have left : edgeCover (drop es force) (s \ force.toFinset) := by
      intro e he
      obtain ⟨use,a,b⟩ := drop_iff.mp he
      exact (cover e use).imp
        (fun h => Finset.mem_sdiff.mpr ⟨h,fun p => a (List.mem_toFinset.mp p)⟩)
        (fun h => Finset.mem_sdiff.mpr ⟨h,fun p => b (List.mem_toFinset.mp p)⟩)
    have size := Finset.card_sdiff_add_card_inter s force.toFinset
    rw [Finset.inter_eq_right.mpr required,len] at size
    have bound := lower _ left
    omega

def pivot (es : Edges) : Option Nat :=
  (vertices es).find? fun u => TwoSAT.solve (coloring (drop es [u]))

def omission (es : Edges) (u : Nat) : Option Nat :=
  let forced := neighbors es u
  (pairMinimum (drop es forced)).map fun n => forced.length + n

def atPivot (es : Edges) (u : Nat) : Option Nat :=
  (pairMinimum (drop es [u])).bind fun selected =>
    if (neighbors es u).contains u then some (1 + selected)
    else (omission es u).map fun omitted => min (1 + selected) omitted

def localMinimum (es : Edges) : Option Nat :=
  (pairMinimum es).orElse fun _ => (pivot es).bind (atPivot es)

theorem pivot_some {es : Edges} {u : Nat} (found : pivot es = some u) :
    u ∈ vertices es ∧ Bipartite (drop es [u]) :=
  ⟨List.mem_of_find?_eq_some found,(recognizes_bipartite _).mp
    (List.find?_some (p := fun w => TwoSAT.solve (coloring (drop es [w]))) found)⟩

theorem pivot_none {es : Edges} : pivot es = none ↔ ∀ u ∈ vertices es, ¬ Bipartite (drop es [u]) := by
  simp only [pivot,List.find?_eq_none,← recognizes_bipartite]

theorem at_pivot_exact {es : Edges} {u n : Nat} (inside : u ∈ vertices es)
    (value : atPivot es u = some n) : Exact es n := by
  cases yes : pairMinimum (drop es [u]) with
  | none => simp [atPivot,yes] at value
  | some y =>
    obtain ⟨⟨s,inEs,_,cover,size⟩,hasBound⟩ := force_exact (force := [u])
      (by simp) (by simpa) (pair_minimum_exact yes)
    change s.card = 1 + y at size
    have lowerHas (t : Finset Nat) (hit : edgeCover es t) (take : u ∈ t) : 1 + y ≤ t.card :=
      hasBound t hit (by simpa)
    by_cases loop : u ∈ neighbors es u
    · have same : 1 + y = n := by simpa [atPivot,yes,loop] using value
      refine ⟨⟨s,inEs,cover,size.trans same⟩,fun t hit => ?_⟩
      have on : (u,u) ∈ es := by simpa using neighbors_iff.mp loop
      exact same ▸ lowerHas t hit ((hit (u,u) on).elim id id)
    · cases no : pairMinimum (drop es (neighbors es u)) with
      | none => simp [atPivot,yes,loop,omission,no] at value
      | some d =>
        obtain ⟨⟨t,inEs',_,cover',size'⟩,noBound⟩ := force_exact (es := es) (neighbors_nodup es u)
          (fun _ h => (List.mem_filter.mp h).1) (pair_minimum_exact no)
        have same : min (1 + y) ((neighbors es u).length + d) = n := by
          simpa [atPivot,yes,loop,omission,no] using value
        refine ⟨?_,fun a hit => ?_⟩
        · rcases Nat.le_total (1 + y) ((neighbors es u).length + d) with l | r
          · exact ⟨s,inEs,cover,size.trans ((Nat.min_eq_left l).symm.trans same)⟩
          · exact ⟨t,inEs',cover',size'.trans ((Nat.min_eq_right r).symm.trans same)⟩
        · by_cases pick : u ∈ a
          · exact same ▸ (min_le_left ..).trans (lowerHas a hit pick)
          · exact same ▸ (min_le_right ..).trans (noBound a hit (neighbors_forced hit pick))

theorem at_pivot_defined {es : Edges} {u : Nat} (ok : Bipartite (drop es [u])) :
    (atPivot es u).isSome = true := by
  have existsCost {g : Edges} (works : Bipartite g) : ∃ n,pairMinimum g = some n := by
    cases got : pairMinimum g with
    | none => exact ((pair_minimum_none g).mp got works).elim
    | some n => exact ⟨n,rfl⟩
  obtain ⟨y,yes⟩ := existsCost ok
  by_cases loop : u ∈ neighbors es u
  · simp [atPivot,yes,loop]
  · obtain ⟨n,no⟩ := existsCost (bipartite_mono omit_subset ok)
    simp [atPivot,yes,loop,omission,no]

theorem local_minimum_exact {es : Edges} {n : Nat} (value : localMinimum es = some n) : Exact es n := by
  cases h : pairMinimum es with
  | some k =>
    have same : k = n := by simpa [localMinimum,h] using value
    exact same ▸ pair_minimum_exact h
  | none =>
    cases p : pivot es with
    | none => simp [localMinimum,h,p] at value
    | some u => exact at_pivot_exact (pivot_some p).1 (by simpa [localMinimum,h,p] using value)

theorem local_minimum_none (es : Edges) : localMinimum es = none ↔
    ¬ Bipartite es ∧ ∀ u ∈ vertices es, ¬ Bipartite (drop es [u]) := by
  cases base : pairMinimum es with
  | some n =>
    have ok : Bipartite es := by
      by_contra no
      have bad := (pair_minimum_none es).mpr no
      simp [base] at bad
    simp [localMinimum,base,ok]
  | none =>
    have no := (pair_minimum_none es).mp base
    cases trial : pivot es with
    | none =>
      constructor
      · exact fun _ => ⟨no,pivot_none.mp trial⟩
      · intro _
        simp [localMinimum,base,trial]
    | some u =>
      obtain ⟨inside,bip⟩ := pivot_some trial
      have result := at_pivot_defined bip
      have avoid : atPivot es u ≠ none := fun h => by simp [h] at result
      constructor
      · intro h
        exact (avoid (by simpa [localMinimum,base,trial] using h)).elim
      · exact fun h => (h.2 u inside bip).elim

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pivot
