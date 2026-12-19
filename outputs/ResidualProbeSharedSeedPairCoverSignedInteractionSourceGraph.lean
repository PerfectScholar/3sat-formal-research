import ResidualProbeSharedSeedPairCoverSignedInteractionBoundaryNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceGraph

open Cslib.Logic.PL Cslib.Complexity
open TwoPortPrices (Prices)
open DoubleCover.Tie.FixedPoint (clean)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup)

def ordered (x y : Nat) : Nat × Nat := (min x y,max x y)

def Linked (rows : List Term) (x y : Nat) : Prop :=
  ∃ r ∈ rows, r.1 = ordered x y ∧ offDiagonal r.2 < diagonal r.2

private theorem ordered_flip (x y : Nat) : ordered x y = ordered y x := by
  simp only [ordered,min_comm,max_comm]

theorem Linked.symm {rows : List Term} {x y : Nat} (h : Linked rows x y) : Linked rows y x := by
  rwa [Linked,← ordered_flip x y]

theorem linked_live {rows : List Term} {x y : Nat} (link : Linked rows x y) : x ∈ names rows := by
  obtain ⟨r,seen,key,_⟩ := link
  apply Boundary.mem_names.mpr
  refine ⟨r,seen,?_⟩
  by_cases order : x ≤ y
  · simp [key,ordered,min_eq_left order,max_eq_right order]
  · have back : y ≤ x := by omega
    simp [key,ordered,min_eq_right back,max_eq_left back]

private theorem key_away {r : Term} {x y : Nat} {cut : List Nat}
    (key : r.1 = ordered x y) (hx : x ∉ cut) (hy : y ∉ cut) :
    r.1.1 ∉ cut ∧ r.1.2 ∉ cut := by
  by_cases h : x ≤ y
  · simpa [key,ordered,min_eq_left h,max_eq_right h] using And.intro hx hy
  · have back : y ≤ x := by omega
    simpa [key,ordered,min_eq_right back,max_eq_left back] using And.intro hy hx

theorem linked_labels {rows : List Term} {x y : Nat} (link : Linked rows x y)
    {cut : List Nat} (hx : x ∉ cut) (hy : y ∉ cut) :
    lookup (aliases ((Pins.freeRows rows cut).map Prod.fst)) x =
      lookup (aliases ((Pins.freeRows rows cut).map Prod.fst)) y := by
  obtain ⟨r,used,key,_⟩ := link
  obtain ⟨h₁,h₂⟩ := key_away key hx hy
  have kept : r ∈ Pins.freeRows rows cut := Pins.free_rows_mem.mpr ⟨used,h₁,h₂⟩
  have eq := Components.edge_labels (List.mem_map_of_mem (f := Prod.fst) kept)
  change lookup (aliases ((Pins.freeRows rows cut).map Prod.fst)) r.1.1 =
    lookup (aliases ((Pins.freeRows rows cut).map Prod.fst)) r.1.2 at eq
  by_cases h : x ≤ y
  · simpa [key,ordered,min_eq_left h,max_eq_right h] using eq
  · have back : y ≤ x := by omega
    simpa [key,ordered,min_eq_right back,max_eq_left back] using eq.symm

theorem linked_forces_flip {rows : List Term} {x y : Nat} {a : Assignment}
    (xy : x ≠ y) (link : Linked rows x y) (frame : Compatible rows a) : a x ≠ a y := by
  obtain ⟨r,used,key,strict⟩ := link
  intro eq
  have distinct : r.1.1 ≠ r.1.2 := by
    by_cases order : x ≤ y
    · simpa [key,ordered,min_eq_left order,max_eq_right order] using xy
    · have back : y ≤ x := by omega
      simpa [key,ordered,min_eq_right back,max_eq_left back] using Ne.symm xy
  have same : a r.1.1 = a r.1.2 := by
    by_cases order : x ≤ y
    · simpa [key,ordered,min_eq_left order,max_eq_right order] using eq
    · have back : y ≤ x := by omega
      simpa [key,ordered,min_eq_right back,max_eq_left back] using eq.symm
  have sub := (frame r used).resolve_left distinct
  have bound := (submodular_under_flip r.2 (a r.1.1) (a r.1.2)).mp sub
  simp only [same,ite_true] at bound
  omega

theorem linked_region_free {rows : List Term} {p : Nat × Nat} {key x y : Nat} {cut : List Nat}
    (link : Linked rows x y) (inside : Boundary.inRegion (Boundary.prepare rows p) key x = true)
    (hx : x ∉ Boundary.ports p) (hy : y ∉ Boundary.ports p) (cx : x ∉ cut) (cy : y ∉ cut) :
    Linked (Pins.freeRows
      (Pins.freeRows (Boundary.blocks rows (Boundary.inRegion (Boundary.prepare rows p) key)).1
        (Boundary.ports p)) cut) x y := by
  obtain ⟨r,used,ends,strict⟩ := link
  have owned : Boundary.owns (Boundary.inRegion (Boundary.prepare rows p) key) r = true := by
    by_cases order : x ≤ y
    · simp [Boundary.owns,ends,ordered,min_eq_left order,max_eq_right order,inside]
    · have back : y ≤ x := by omega
      simp [Boundary.owns,ends,ordered,min_eq_right back,max_eq_left back,inside]
  have region : r ∈ (Boundary.blocks rows (Boundary.inRegion (Boundary.prepare rows p) key)).1 :=
    List.mem_filter.mpr ⟨used,owned⟩
  obtain ⟨left,right⟩ := key_away ends hx hy
  obtain ⟨cl,cr⟩ := key_away ends cx cy
  exact ⟨r,Pins.free_rows_mem.mpr ⟨Pins.free_rows_mem.mpr ⟨region,left,right⟩,cl,cr⟩,ends,strict⟩

private theorem normalized_edge_key (e : Nat × Nat) : (oriented (Pins.edgeRow e)).1 = ordered e.1 e.2 := by
  by_cases h : e.1 ≤ e.2
  · simp [Pins.edgeRow,oriented,h,ordered]
  · have back : e.2 ≤ e.1 := by omega
    simp [Pins.edgeRow,oriented,h,ordered,min_eq_right back,max_eq_left back,Prod.swap]

private theorem normalized_edge_price (e : Nat × Nat) : (oriented (Pins.edgeRow e)).2 = (1,0,0,0) := by
  by_cases h : e.1 ≤ e.2 <;> simp [Pins.edgeRow,oriented,h,swapped]

private theorem normalized_choice (v : Nat) : oriented (Pins.choiceRow v) = Pins.choiceRow v := by
  simp [Pins.choiceRow,oriented]

private theorem group_price {g : Edges} {key : Nat × Nat} {r : Term} (different : key.1 ≠ key.2)
    (seen : r ∈ byKey ((Pins.coverRows g).map oriented) key) : r.2 = (1,0,0,0) := by
  obtain ⟨there,atKey⟩ := List.mem_filter.mp seen
  have same : r.1 = key := by simpa using atKey
  obtain ⟨raw,used,rfl⟩ := List.mem_map.mp there
  rcases List.mem_append.mp used with choice | edge
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp choice
    rw [normalized_choice] at same
    have clash : key.1 = key.2 :=
      (congrArg Prod.fst same).symm.trans (congrArg Prod.snd same)
    exact (different clash).elim
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp edge
    exact normalized_edge_price e

private theorem sum_constant_table (rs : List Term) (same : ∀ r ∈ rs, r.2 = (1,0,0,0)) :
    sumTables rs = (rs.length,0,0,0) := by
  have constant (f : Prices → Nat) :
      (rs.map fun x => f x.2) = List.replicate rs.length (f (1,0,0,0)) := by
    rw [← List.map_const']
    apply List.map_congr_left
    intro x hx
    rw [same x hx]
  simp only [sumTables,constant,List.sum_replicate]
  simp [Prices.empty,Prices.left,Prices.right,Prices.both]

private theorem merge_row_spec {g : Edges} {r : Term} (seen : r ∈ merge (Pins.coverRows g))
    (different : r.1.1 ≠ r.1.2) : offDiagonal r.2 < diagonal r.2 := by
  let raw := (Pins.coverRows g).map oriented
  obtain ⟨key,candidate,rfl⟩ := List.mem_map.mp seen
  have live : key ∈ raw.map Prod.fst := List.mem_dedup.mp candidate
  obtain ⟨old,oldSeen,same⟩ := List.mem_map.mp live
  have groupMember : old ∈ byKey raw key := by simp [byKey,oldSeen,same]
  have nonempty : 0 < (byKey raw key).length := List.length_pos_of_mem groupMember
  have table := sum_constant_table (byKey raw key) (fun row hr => group_price different hr)
  change offDiagonal (sumTables (byKey raw key)) < diagonal (sumTables (byKey raw key))
  rw [table]
  exact nonempty

theorem cover_stable (g : Edges) :
    Factor.splitNeutral (merge (Pins.coverRows g)) = merge (Pins.coverRows g) := by
  have unchanged (r : Term) (hr : r ∈ merge (Pins.coverRows g)) : Factor.splitTerm r = [r] := by
    by_cases same : r.1.1 = r.1.2
    · simp [Factor.splitTerm,same]
    · have strict := merge_row_spec hr same
      have no : diagonal r.2 ≠ offDiagonal r.2 := by omega
      simp [Factor.splitTerm,no]
  unfold Factor.splitNeutral
  rw [List.flatMap_congr (fun r hr => unchanged r hr)]
  simp

theorem cover_linked {g : Edges} {x y : Nat} (found : (x,y) ∈ g) (different : x ≠ y) :
    Linked (Factor.splitNeutral (merge (Pins.coverRows g))) x y := by
  rw [cover_stable]
  let row := gather ((Pins.coverRows g).map oriented) (ordered x y)
  have raw : Pins.edgeRow (x,y) ∈ Pins.coverRows g :=
    List.mem_append_right _ (List.mem_map_of_mem found)
  have key : ordered x y ∈ ((Pins.coverRows g).map oriented).map Prod.fst :=
    List.mem_map.mpr ⟨oriented (Pins.edgeRow (x,y)),List.mem_map_of_mem raw,normalized_edge_key _⟩
  have selected : row ∈ merge (Pins.coverRows g) :=
    List.mem_map.mpr ⟨_,List.mem_dedup.mpr key,rfl⟩
  have proper : row.1.1 ≠ row.1.2 := by
    by_cases order : x ≤ y
    · simpa [row,gather,ordered,min_eq_left order,max_eq_right order] using different
    · have back : y ≤ x := by omega
      simpa [row,gather,ordered,min_eq_right back,max_eq_left back] using Ne.symm different
  exact ⟨row,selected,rfl,merge_row_spec selected proper⟩

private theorem cover_names_contained (g : Edges) : names (merge (Pins.coverRows g)) ⊆ vertices g := by
  intro v live
  obtain ⟨r,hr,here⟩ := Boundary.mem_names.mp live
  obtain ⟨key,seen,rfl⟩ := List.mem_map.mp hr
  obtain ⟨o,ho,eq⟩ := List.mem_map.mp (List.mem_dedup.mp seen)
  obtain ⟨raw,hRaw,rfl⟩ := List.mem_map.mp ho
  change v = key.1 ∨ v = key.2 at here
  rw [← eq] at here
  rcases List.mem_append.mp hRaw with one | two
  · obtain ⟨w,h,er⟩ := List.mem_map.mp one
    subst raw
    rw [normalized_choice] at here
    have eq : v = w := by simpa [Pins.choiceRow] using here
    rwa [eq]
  · obtain ⟨e,he,er⟩ := List.mem_map.mp two
    subst raw
    rw [normalized_edge_key] at here
    apply vertices_iff.mpr
    refine ⟨e,he,?_⟩
    by_cases sorted : e.1 ≤ e.2
    · simpa [ordered,min_eq_left sorted,max_eq_right sorted] using here
    · have back : e.2 ≤ e.1 := by omega
      simpa [ordered,min_eq_right back,max_eq_left back,or_comm] using here

def actualRows (f : CNF Nat) : List Term :=
  Factor.splitNeutral (merge (Pins.coverRows (clean (SAT.toIndependentSet f).graph)))

theorem source_names {f : CNF Nat} {v : Nat} (live : v ∈ names (actualRows f)) :
    ∃ o ∈ occurrences f, o.vertex = v := by
  unfold actualRows at live
  rw [cover_stable] at live
  obtain ⟨e,he,whereItIs⟩ := vertices_iff.mp (cover_names_contained _ live)
  have declared := (VertexCover.mem_declaredEdges.mp (List.mem_filter.mp he).1)
  have seen : v ∈ (SAT.toIndependentSet f).graph.vertices := by
    rcases whereItIs with rfl | rfl
    · exact declared.2.1
    · exact declared.2.2
  exact List.mem_map.mp seen

theorem source_linked {f : CNF Nat} {x y : Occurrence Nat} (hx : x ∈ occurrences f)
    (hy : y ∈ occurrences f) (conflict : x.Conflict y) (different : x.vertex ≠ y.vertex) :
    Linked (actualRows f) x.vertex y.vertex := by
  let graph := (SAT.toIndependentSet f).graph
  have a : x.vertex ∈ graph.vertices := List.mem_map_of_mem hx
  have b : y.vertex ∈ graph.vertices := List.mem_map_of_mem hy
  have adj := Graph.toSimpleGraph_adj.mp ((SAT.adj_toIndependentSet_iff hx hy).mpr conflict)
  have forward {u v : Nat} (hu : u ∈ graph.vertices) (hv : v ∈ graph.vertices)
      (seen : (u,v) ∈ graph.edges) (ne : u ≠ v) : (u,v) ∈ clean graph :=
    List.mem_filter.mpr ⟨VertexCover.mem_declaredEdges.mpr ⟨seen,hu,hv⟩,by simpa using ne⟩
  rcases adj.2 with old | back
  · exact cover_linked (forward a b old different) different
  · exact (cover_linked (forward b a back (Ne.symm different)) (Ne.symm different)).symm

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceGraph
