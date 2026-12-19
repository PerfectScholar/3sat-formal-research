import ResidualProbeSharedSeedPairDoubleCoverTieNative

/-! Attach a private complete tripartite graph at each original endpoint. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie.FixedPoint

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact)
open scoped BigOperators

abbrev Port := Fin 7

def localEdges : List (Port × Port) :=
  [(0,1),(0,3),
   (1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),
   (3,5),(3,6),(4,5),(4,6)]

def paid : Finset Port := {1,2,3,4}

def localCover (s : Finset Port) : Prop := ∀ e ∈ localEdges,e.1 ∈ s ∨ e.2 ∈ s

theorem paid_covers : localCover paid := by unfold localCover; decide +kernel

theorem paid_card : paid.card = 4 := by decide

theorem port_unpaid : (0 : Port) ∉ paid := by decide

theorem local_cost (s : Finset Port) (hit : localCover s) :
    4+(if 0 ∈ s then 1 else 0) ≤ s.card := by
  have finite : ∀ t ∈ (Finset.univ : Finset Port).powerset,
      (∀ e ∈ localEdges,e.1 ∈ t ∨ e.2 ∈ t) → 4+(if 0 ∈ t then 1 else 0) ≤ t.card := by
    decide +kernel
  exact finite s (Finset.mem_powerset.mpr (Finset.subset_univ _)) hit

def Adjoins {α : Type} [DecidableEq α] (g : List (α × α)) (a b : α) : Prop :=
  (a,b) ∈ g ∨ (b,a) ∈ g

instance {α : Type} [DecidableEq α] (g : List (α × α)) (a b : α) : Decidable (Adjoins g a b) :=
  inferInstanceAs (Decidable ((a,b) ∈ g ∨ (b,a) ∈ g))

def localNeighbors (s : Finset Port) : Finset Port :=
  Finset.univ.filter fun r => ∃ i ∈ s,Adjoins localEdges i r

theorem local_surplus (s : Finset Port) (nonempty : s.Nonempty)
    (apart : Disjoint s (localNeighbors s)) : s.card < (localNeighbors s).card := by
  have finite : ∀ t ∈ (Finset.univ : Finset Port).powerset,
      t.Nonempty → Disjoint t (localNeighbors t) → t.card < (localNeighbors t).card := by
    decide +kernel
  exact finite s (Finset.mem_powerset.mpr (Finset.subset_univ _)) nonempty apart

def tag (v : Nat) (i : Port) : Nat := 8*v+i.val

theorem tag_eq {v w : Nat} {i j : Port} (same : tag v i = tag w j) : v = w ∧ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold tag at same
  exact ⟨by omega,Fin.ext (by omega)⟩

def embed (v : Nat) : Port ↪ Nat := ⟨tag v,fun _ _ h => (tag_eq h).2⟩

def root (v : Nat) : Nat := tag v 0

def rootEdge (e : Nat × Nat) : Nat × Nat := (root e.1,root e.2)

def frame (v : Nat) : Edges := localEdges.map (fun e => (tag v e.1,tag v e.2))

def pad (g : Edges) : Edges := g.map rootEdge ++ (vertices g).flatMap frame

theorem root_edge {g : Edges} {e : Nat × Nat} (h : e ∈ g) : rootEdge e ∈ pad g :=
  List.mem_append_left _ (List.mem_map.mpr ⟨e,h,rfl⟩)

theorem frame_edge {g : Edges} {v : Nat} {e : Port × Port} (hv : v ∈ vertices g)
    (he : e ∈ localEdges) : (tag v e.1,tag v e.2) ∈ pad g :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨e,he,rfl⟩⟩)

theorem edge_cases {g : Edges} {e : Nat × Nat} (he : e ∈ pad g) :
    (∃ f ∈ g,rootEdge f = e) ∨
      ∃ v ∈ vertices g,∃ f ∈ localEdges,(tag v f.1,tag v f.2) = e := by
  rcases List.mem_append.mp he with old | guard
  · exact .inl (List.mem_map.mp old)
  · obtain ⟨v,hv,inFrame⟩ := List.mem_flatMap.mp guard
    exact .inr ⟨v,hv,List.mem_map.mp inFrame⟩

theorem vertices_pad {g : Edges} {x : Nat} :
    x ∈ vertices (pad g) ↔ ∃ v ∈ vertices g,∃ i : Port,x = tag v i := by
  constructor
  · intro hx
    obtain ⟨e,he,side⟩ := vertices_iff.mp hx
    rcases edge_cases he with ⟨f,hf,rfl⟩ | ⟨v,hv,f,_,rfl⟩
    · rcases side with rfl | rfl
      · exact ⟨f.1,vertices_iff.mpr ⟨f,hf,.inl rfl⟩,0,rfl⟩
      · exact ⟨f.2,vertices_iff.mpr ⟨f,hf,.inr rfl⟩,0,rfl⟩
    · exact side.elim (fun h => ⟨v,hv,f.1,h⟩) (fun h => ⟨v,hv,f.2,h⟩)
  · rintro ⟨v,hv,i,rfl⟩
    have available : ∀ j : Port,∃ e ∈ localEdges,j = e.1 ∨ j = e.2 := by decide +kernel
    obtain ⟨e,he,side⟩ := available i
    exact vertices_iff.mpr ⟨_,frame_edge hv he,side.imp (congrArg (tag v)) (congrArg (tag v))⟩

def slice (s : Finset Nat) (v : Nat) : Finset Port :=
  Finset.univ.filter fun i => tag v i ∈ s

@[simp] theorem mem_slice {s : Finset Nat} {v : Nat} {i : Port} : i ∈ slice s v ↔ tag v i ∈ s := by
  simp [slice]

def cells (vs : Finset Nat) (rows : Nat → Finset Port) : Finset Nat :=
  vs.biUnion fun v => (rows v).map (embed v)

theorem mem_cells {vs : Finset Nat} {rows : Nat → Finset Port} {x : Nat} :
    x ∈ cells vs rows ↔ ∃ v ∈ vs,∃ i ∈ rows v,tag v i = x := by
  simp only [cells,Finset.mem_biUnion,Finset.mem_map,embed]
  rfl

theorem card_cells (vs : Finset Nat) (rows : Nat → Finset Port) :
    (cells vs rows).card = ∑ v ∈ vs,(rows v).card := by
  unfold cells
  rw [Finset.card_biUnion]
  · simp only [Finset.card_map]
  · intro v _ w _ distinct
    apply Finset.disjoint_left.mpr
    intro x a b
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp a
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp b
    exact distinct (tag_eq (hi.trans hj.symm)).1

theorem cells_slice_le (vs s : Finset Nat) : cells vs (slice s) ⊆ s := by
  intro x hx
  obtain ⟨v,_,i,hi,rfl⟩ := mem_cells.mp hx
  exact mem_slice.mp hi

theorem cells_active {g : Edges} {s : Finset Nat} (within : s ⊆ (vertices (pad g)).toFinset) :
    cells (vertices g).toFinset (slice s) = s := by
  refine Finset.Subset.antisymm (cells_slice_le _ _) ?_
  intro x hx
  obtain ⟨v,hv,i,rfl⟩ := vertices_pad.mp (List.mem_toFinset.mp (within hx))
  exact mem_cells.mpr ⟨v,List.mem_toFinset.mpr hv,i,mem_slice.mpr hx,rfl⟩

def project (g : Edges) (s : Finset Nat) : Finset Nat :=
  (vertices g).toFinset.filter fun v => root v ∈ s

theorem project_covers {g : Edges} {s : Finset Nat} (hit : edgeCover (pad g) s) :
    edgeCover g (project g s) := by
  intro e he
  exact (hit _ (root_edge he)).imp
    (fun h => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩),h⟩)
    (fun h => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩),h⟩)

theorem project_cost {g : Edges} {s : Finset Nat} (hit : edgeCover (pad g) s) :
    4*(vertices g).toFinset.card+(project g s).card ≤ s.card := by
  let vs := (vertices g).toFinset
  have localHit (v : Nat) (hv : v ∈ vs) : localCover (slice s v) :=
    fun e he => (hit _ (frame_edge (List.mem_toFinset.mp hv) he)).imp mem_slice.mpr mem_slice.mpr
  have size := Finset.card_le_card (cells_slice_le vs s)
  rw [card_cells] at size
  have sum := Finset.sum_le_sum (s := vs) (fun v hv => local_cost (slice s v) (localHit v hv))
  have card : (∑ v ∈ vs, (if (0 : Port) ∈ slice s v then 1 else 0)) = (project g s).card := by
    simp only [mem_slice,root,project,vs,Finset.sum_boole]
    rfl
  rw [Finset.sum_add_distrib,card] at sum
  simpa [vs,Nat.mul_comm] using sum.trans size

def extend (g : Edges) (t : Finset Nat) : Finset Nat :=
  cells (vertices g).toFinset fun v => if v ∈ t then insert 0 paid else paid

private theorem extend_paid {g : Edges} {t : Finset Nat} {v : Nat} {i : Port}
    (hv : v ∈ vertices g) (has : i ∈ paid) : tag v i ∈ extend g t :=
  mem_cells.mpr ⟨v,List.mem_toFinset.mpr hv,i,by split <;> simp [has],rfl⟩

theorem extend_covers {g : Edges} {t : Finset Nat} (hit : edgeCover g t) :
    edgeCover (pad g) (extend g t) := by
  intro e he
  rcases edge_cases he with ⟨f,hf,rfl⟩ | ⟨v,hv,f,used,rfl⟩
  · have addRoot {v : Nat} (inside : v ∈ vertices g) (has : v ∈ t) : root v ∈ extend g t :=
      mem_cells.mpr ⟨v,List.mem_toFinset.mpr inside,0,by simp [has],rfl⟩
    exact (hit _ hf).imp
      (addRoot (vertices_iff.mpr ⟨f,hf,.inl rfl⟩)) (addRoot (vertices_iff.mpr ⟨f,hf,.inr rfl⟩))
  · exact (paid_covers f used).imp (extend_paid hv) (extend_paid hv)

theorem extend_inside (g : Edges) (t : Finset Nat) :
    extend g t ⊆ (vertices (pad g)).toFinset := by
  intro x hx
  obtain ⟨v,hv,i,_,rfl⟩ := mem_cells.mp hx
  exact List.mem_toFinset.mpr (vertices_pad.mpr ⟨v,List.mem_toFinset.mp hv,i,rfl⟩)

theorem extend_cost {g : Edges} {t : Finset Nat} (within : t ⊆ (vertices g).toFinset) :
    (extend g t).card = 4*(vertices g).toFinset.card+t.card := by
  let vs := (vertices g).toFinset
  have units (v : Nat) : (if v ∈ t then insert 0 paid else paid).card =
      4+(if v ∈ t then 1 else 0) := by
    by_cases inT : v ∈ t <;> simp [inT,Finset.card_insert_of_notMem port_unpaid,paid_card]
  have share : (∑ v ∈ vs,(if v ∈ t then 1 else 0)) = t.card := by
    have h : vs.filter (· ∈ t) = t := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hx => ⟨within hx,hx⟩⟩
    rw [Finset.sum_boole,h]
    rfl
  unfold extend
  rw [card_cells]
  simp [units,Finset.sum_add_distrib,← show vs = (vertices g).toFinset from rfl,share,Nat.mul_comm]

theorem pad_exact {g : Edges} {k : Nat} (best : Exact g k) :
    Exact (pad g) (4*(vertices g).toFinset.card+k) := by
  obtain ⟨s,inside,hit,count⟩ := best.1
  refine ⟨⟨extend g s,extend_inside _ _,extend_covers hit,(extend_cost inside).trans (congrArg _ count)⟩,?_⟩
  intro t cover
  have a := best.2 _ (project_covers cover)
  have b := project_cost cover
  omega

theorem budget_iff (g : Edges) (k : Nat) :
    (∃ s : Finset Nat,edgeCover (pad g) s ∧ s.card ≤ 4*(vertices g).toFinset.card+k) ↔
      ∃ t : Finset Nat,edgeCover g t ∧ t.card ≤ k := by
  constructor
  · rintro ⟨s,cover,cap⟩
    have bound := project_cost cover
    exact ⟨project g s,project_covers cover,by omega⟩
  · rintro ⟨t,cover,cap⟩
    let active := t ∩ (vertices g).toFinset
    have hits : edgeCover g active := by
      intro e he
      exact (cover e he).imp
        (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
        (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)
    have count : active.card ≤ t.card := Finset.card_le_card Finset.inter_subset_left
    have size := extend_cost (g := g) (t := active) Finset.inter_subset_right
    exact ⟨extend g active,extend_covers hits,by omega⟩

theorem pad_no_tight (g : Edges) : ¬∃ i h,Tight (pad g) i h := by
  rintro ⟨i,h,nonempty,withinI,withinH,disjoint,edges,cap⟩
  let vs := (vertices g).toFinset
  have carried (v : Nat) (hv : v ∈ vs) : localNeighbors (slice i v) ⊆ slice h v := by
    intro r hr
    obtain ⟨q,hq,edge⟩ := (Finset.mem_filter.mp hr).2
    have atI := mem_slice.mp hq
    have present := List.mem_toFinset.mp hv
    rcases edge with forward | reverse
    · exact mem_slice.mpr ((edges _ (frame_edge present forward)).1 atI)
    · exact mem_slice.mpr ((edges _ (frame_edge present reverse)).2 atI)
  have localStrict (v : Nat) (hv : v ∈ vs) (used : (slice i v).Nonempty) :
      (slice i v).card < (slice h v).card := by
    have sep : Disjoint (slice i v) (localNeighbors (slice i v)) := Finset.disjoint_left.mpr
      (fun _ hi hn => Finset.disjoint_left.mp disjoint (mem_slice.mp hi) (mem_slice.mp (carried v hv hn)))
    exact (local_surplus _ used sep).trans_le (Finset.card_le_card (carried v hv))
  have weak (v : Nat) (hv : v ∈ vs) : (slice i v).card ≤ (slice h v).card := by
    by_cases used : (slice i v).Nonempty
    · exact (localStrict v hv used).le
    · simp [Finset.not_nonempty_iff_eq_empty.mp used]
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨v,hv,r,rfl⟩ := vertices_pad.mp (List.mem_toFinset.mp (withinI hx))
  have better := Finset.sum_lt_sum weak ⟨v,List.mem_toFinset.mpr hv,
    localStrict v (List.mem_toFinset.mpr hv) ⟨r,mem_slice.mpr hx⟩⟩
  rw [← card_cells vs (slice i),← card_cells vs (slice h),cells_active withinI,cells_active withinH] at better
  omega

theorem pad_pin_stops (g : Edges) : pick (pad g) = none :=
  (pick_none_tight _).mpr (pad_no_tight g)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie.FixedPoint
