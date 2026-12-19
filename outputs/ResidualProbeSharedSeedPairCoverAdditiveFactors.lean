import ResidualProbeSharedSeedPairCoverAdditive

/-! Discover interior components, then cache each component's cover choices separately. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverAdditive

open Cslib.Logic.PL Cslib.Complexity
open DoubleCover.Tie.FixedPoint (Adjoins)
open CoverPlateau (LocalCover LocalMin CostRows inner demand ports score costRows listScore readCost)
open TwinQuotient (WeightedQuery)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases representative)

def isolated (h : Edges) (xs : List Nat) : List Nat :=
  xs.filter fun x => !(vertices h).contains x

theorem mem_isolated {h : Edges} {xs : List Nat} {x : Nat} :
    x ∈ isolated h xs ↔ x ∈ xs ∧ x ∉ vertices h := by
  have absent : (!(vertices h).contains x) = true ↔ x ∉ vertices h := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr List.contains_iff_mem
  simp only [isolated,List.mem_filter,absent]

def partition (h : Edges) (xs : List Nat) : List (List Nat) :=
  (Components.split h).map vertices ++ (isolated h xs).map fun x => [x]

def parts (g : Edges) (xs : List Nat) : List (List Nat) := partition (inner g xs) xs

private theorem interior_active {g : Edges} {xs : List Nat} {x : Nat}
    (h : x ∈ vertices (inner g xs)) : x ∈ xs := by
  obtain ⟨e,he,side⟩ := vertices_iff.mp h
  have within := (CoverPlateau.mem_inner.mp he).2
  rcases side with rfl | rfl
  · exact within.1
  · exact within.2

private theorem block_active {h : Edges} {c : Edges} (block : c ∈ Components.split h) :
    vertices c ⊆ vertices h := by
  intro x hx
  obtain ⟨e,he,side⟩ := vertices_iff.mp hx
  exact vertices_iff.mpr ⟨e,(Components.split_edges h e).mp
    (List.mem_flatten.mpr ⟨c,block,he⟩),side⟩

private theorem inside_isolated {g : Edges} {xs : List Nat} {x y : Nat}
    (hx : x ∈ isolated (inner g xs) xs) (hy : y ∈ xs) : ¬ Adjoins g x y := by
  obtain ⟨inside,absent⟩ := mem_isolated.mp hx
  intro h
  rcases h with forward | back
  · exact absent (vertices_iff.mpr ⟨(x,y),CoverPlateau.mem_inner.mpr ⟨forward,inside,hy⟩,.inl rfl⟩)
  · exact absent (vertices_iff.mpr ⟨(y,x),CoverPlateau.mem_inner.mpr ⟨back,hy,inside⟩,.inr rfl⟩)

theorem parts_cover (g : Edges) (xs : List Nat) : (parts g xs).flatten.toFinset = xs.toFinset := by
  ext x
  simp only [List.mem_toFinset,List.mem_flatten]
  constructor
  · rintro ⟨c,hc,hx⟩
    rcases List.mem_append.mp hc with active | lone
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp active
      exact interior_active (block_active hp hx)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp lone
      exact (List.mem_singleton.mp hx) ▸ (mem_isolated.mp hz).1
  · intro hx
    by_cases active : x ∈ vertices (inner g xs)
    · obtain ⟨e,he,side⟩ := vertices_iff.mp active
      obtain ⟨c,hc,edge⟩ := List.mem_flatten.mp ((Components.split_edges (inner g xs) e).mpr he)
      exact ⟨vertices c,List.mem_append_left _ (List.mem_map_of_mem hc),vertices_iff.mpr ⟨e,edge,side⟩⟩
    · exact ⟨[x],List.mem_append_right _ (List.mem_map_of_mem (mem_isolated.mpr ⟨hx,active⟩)),by simp⟩

private theorem component_parts_separated (g : Edges) (xs : List Nat) :
    ((Components.split (inner g xs)).map vertices).Pairwise (Separated g) := by
  let h := inner g xs
  unfold Components.split Components.splitWith
  rw [List.map_map]
  apply List.pairwise_map.mpr
  apply (List.nodup_iff_pairwise_ne.mp (List.nodup_dedup _)).imp
  intro a b different
  let ca := Components.block h (aliases h) a
  let cb := Components.block h (aliases h) b
  have leftIn : vertices ca ⊆ xs := by
    intro x hx
    exact interior_active (Pivot.vertices_mono (fun _ he => (Components.block_iff.mp he).1) hx)
  have rightIn : vertices cb ⊆ xs := by
    intro x hx
    exact interior_active (Pivot.vertices_mono (fun _ he => (Components.block_iff.mp he).1) hx)
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · intro x hx hy
    exact different ((Components.block_vertex (List.mem_toFinset.mp hx)).symm.trans
      (Components.block_vertex (List.mem_toFinset.mp hy)))
  · intro x hx y hy edge
    have label : representative h x = representative h y := by
      rcases edge with forward | back
      · exact Components.edge_labels (CoverPlateau.mem_inner.mpr ⟨forward,leftIn hx,rightIn hy⟩)
      · exact (Components.edge_labels (CoverPlateau.mem_inner.mpr ⟨back,rightIn hy,leftIn hx⟩)).symm
    exact different ((Components.block_vertex hx).symm.trans (label.trans (Components.block_vertex hy)))

private theorem isolated_parts_separated {g : Edges} {xs : List Nat} (unique : xs.Nodup) :
    ((isolated (inner g xs) xs).map (fun x => [x])).Pairwise (Separated g) := by
  rw [List.pairwise_map]
  let ys := isolated (inner g xs) xs
  have ordered : ys.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp (unique.filter _)
  have witnesses : ys.Pairwise (fun a b => a ∈ ys ∧ b ∈ ys ∧ a ≠ b) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj lt =>
      ⟨List.getElem_mem hi,List.getElem_mem hj,List.pairwise_iff_getElem.mp ordered i j hi hj lt⟩
  apply witnesses.imp
  intro a b info
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · intro z hz hz'
    have ea : z = a := by simpa using hz
    have eb : z = b := by simpa using hz'
    exact info.2.2 (ea.symm.trans eb)
  · intro u hu v hv edge
    obtain rfl := List.mem_singleton.mp hu
    obtain rfl := List.mem_singleton.mp hv
    exact inside_isolated info.1 (mem_isolated.mp info.2.1).1 edge

theorem parts_separated {g : Edges} {xs : List Nat} (unique : xs.Nodup) :
    (parts g xs).Pairwise (Separated g) := by
  unfold parts partition
  apply List.pairwise_append.mpr
  refine ⟨component_parts_separated g xs,isolated_parts_separated unique,?_⟩
  intro c hc d hd
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hd
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · intro x hx hy
    have eq : x = z := by simpa using hy
    subst x
    exact (mem_isolated.mp hz).2 (block_active hp (List.mem_toFinset.mp hx))
  · intro x hx y hy edge
    obtain rfl := List.mem_singleton.mp hy
    exact inside_isolated hz (interior_active (block_active hp hx)) edge.symm

theorem parts_nodup {g : Edges} {xs p : List Nat} (member : p ∈ parts g xs) : p.Nodup := by
  rcases List.mem_append.mp member with component | single
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp component
    exact List.nodup_dedup _
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp single
    simp

def forced (g : Edges) (p outside : List Nat) : List Nat :=
  p.filter fun x => (ports g p).any fun z => !outside.contains z && adjacent g z x

theorem forced_exact (g : Edges) (p outside : List Nat) :
    (forced g p outside).toFinset = demand g p outside.toFinset := by
  ext x
  have absent (z : Nat) : (!outside.contains z) = true ↔ z ∉ outside := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr List.contains_iff_mem
  simp only [forced,List.mem_toFinset,List.mem_filter,List.any_eq_true,Bool.and_eq_true,absent,
    WeightedTwins.adjacent_iff,CoverPlateau.mem_demand]

abbrev Factor := List Nat × (CostRows × Nat)
abbrev Factors := List Factor

def cache (cap : Nat) (q : WeightedQuery) (p : List Nat) : Factor :=
  (p,costRows cap q p,listScore q.1.2 p)

def compile (cap : Nat) (q : WeightedQuery) (region : List Nat) : Option Factors :=
  let chunks := parts q.1.1 region.dedup
  if chunks.all (fun p => decide (p.length ≤ cap)) then some (chunks.map (cache cap q)) else none

def factorCost (g : Edges) (outside : List Nat) (p : Factor) : Nat :=
  readCost p.2.1 p.2.2 (forced g p.1 outside)

def replay (g : Edges) (outside : List Nat) (fs : Factors) : Nat :=
  (fs.map (factorCost g outside)).sum

def evaluate (cap : Nat) (q : WeightedQuery) (region outside : List Nat) : Option Nat :=
  (compile cap q region).map (replay q.1.1 outside)

theorem replay_exact {cap : Nat} {q : WeightedQuery} {region outside : List Nat} {fs : Factors}
    (compiled : compile cap q region = some fs) :
    LocalMin q.1.1 q.1.2 region (demand q.1.1 region outside.toFinset) (replay q.1.1 outside fs) := by
  let xs := region.dedup
  let chunks := parts q.1.1 xs
  change (if chunks.all (fun p => decide (p.length ≤ cap)) then some (chunks.map (cache cap q)) else none)
    = some fs at compiled
  split at compiled <;> rename_i test
  · rw [← Option.some.inj compiled]
    have same : chunks.flatten.toFinset = region.toFinset := by
      rw [parts_cover]
      ext x
      simp [xs]
    apply (localMin_congr same).mp
    unfold replay
    rw [List.map_map]
    apply factorMin (parts_separated (List.nodup_dedup _))
    intro p hp
    have fit := of_decide_eq_true (List.all_eq_true.mp test p hp)
    have best := CoverPlateau.readCost_exact (q := q) (forced := forced q.1.1 p outside)
      (parts_nodup hp) fit (fun _ h => (List.mem_filter.mp h).1)
    rw [forced_exact] at best
    exact best
  · contradiction

theorem evaluate_exact {cap : Nat} {q : WeightedQuery} {region outside : List Nat} {cost : Nat}
    (h : evaluate cap q region outside = some cost) :
    LocalMin q.1.1 q.1.2 region (demand q.1.1 region outside.toFinset) cost := by
  cases built : compile cap q region with
  | none => simp [evaluate,built] at h
  | some fs =>
    have repaired : replay q.1.1 outside fs = cost := by simpa [evaluate,built] using h
    exact repaired ▸ replay_exact built

def keptOutside (region picked : List Nat) : List Nat :=
  picked.dedup.filter fun x => !region.contains x

theorem keptOutside_disjoint (region picked : List Nat) :
    Disjoint (keptOutside region picked).toFinset region.toFinset := by
  apply Finset.disjoint_left.mpr
  intro x out inside
  have omitted := (List.mem_filter.mp (List.mem_toFinset.mp out)).2
  simp at omitted
  exact omitted (List.mem_toFinset.mp inside)

def OnExterior (q : WeightedQuery) (region : List Nat) (outside : Finset Nat) : Prop :=
  ∃ s : Finset Nat, s \ region.toFinset = outside ∧ edgeCover q.1.1 s ∧ score q.1.2 s ≤ q.2

def decideAt (cap : Nat) (q : WeightedQuery) (region picked : List Nat) : Option Bool :=
  let outside := keptOutside region picked
  (evaluate cap q region outside).map fun cost =>
    Pendant.hits (Pivot.drop q.1.1 region) outside && decide (listScore q.1.2 outside + cost ≤ q.2)

theorem decideAt_exact {cap : Nat} {q : WeightedQuery} {region picked : List Nat} {answer : Bool}
    (h : decideAt cap q region picked = some answer) :
    answer = true ↔ OnExterior q region (keptOutside region picked).toFinset := by
  let outside := keptOutside region picked
  let o := outside.toFinset
  have unique : outside.Nodup := (List.nodup_dedup _).filter _
  have dis := keptOutside_disjoint region picked
  cases found : evaluate cap q region outside with
  | none => simp [decideAt,outside,found] at h
  | some cost =>
    have result : (Pendant.hits (Pivot.drop q.1.1 region) outside &&
        decide (listScore q.1.2 outside + cost ≤ q.2)) = answer := by
      simpa [decideAt,outside,found] using h
    rw [← result,Bool.and_eq_true,decide_eq_true_eq,Pendant.hits_exact,CoverPlateau.listScore_eq _ unique]
    have best := evaluate_exact found
    constructor
    · rintro ⟨outer,budget⟩
      obtain ⟨s,localHit,pay⟩ := best.exists_cover
      refine ⟨o ∪ s,?_,CoverPlateau.original_join outer localHit,?_⟩
      · ext x
        simp only [Finset.mem_sdiff,Finset.mem_union]
        refine ⟨fun h => h.1.elim id (fun hs => (h.2 (localHit.1 hs)).elim),?_⟩
        exact fun ho => ⟨.inl ho,Finset.disjoint_left.mp dis ho⟩
      · have hs : Disjoint o s := dis.mono_right localHit.1
        unfold score at ⊢
        rw [Finset.sum_union hs]
        change score q.1.2 o + score q.1.2 s ≤ _
        rw [pay]
        exact budget
    · rintro ⟨s,eq,cover,limit⟩
      obtain ⟨outer,localHit⟩ := CoverPlateau.original_split (xs := region) cover
      rw [eq] at outer localHit
      have lower := best.lower _ localHit
      have split : score q.1.2 s = score q.1.2 o + score q.1.2 (s ∩ region.toFinset) := by
        have separate : Disjoint (s \ region.toFinset) (s ∩ region.toFinset) :=
          Finset.disjoint_left.mpr (fun _ a b => (Finset.mem_sdiff.mp a).2 (Finset.mem_inter.mp b).2)
        have all : (s \ region.toFinset) ∪ (s ∩ region.toFinset) = s := by
          ext x
          simp only [Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union]
          tauto
        have add : score q.1.2 ((s \ region.toFinset) ∪ (s ∩ region.toFinset)) =
            score q.1.2 (s \ region.toFinset) + score q.1.2 (s ∩ region.toFinset) :=
          Finset.sum_union separate
        rwa [all,eq] at add
      change edgeCover (Pivot.drop q.1.1 region) o ∧ score q.1.2 o + cost ≤ q.2
      refine ⟨outer,(Nat.add_le_add_left lower (score q.1.2 o)).trans ?_⟩
      rwa [split] at limit

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverAdditive
