import ResidualPairClauseCycleLocality
import ResidualPairClauseCycleDistinct

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2400000

private theorem project_link {tree : List Edge} {retract : Nat → Nat} {i : Nat}
    (covers : ∀ e ∈ tree, retract e.1 = retract e.2 ∨ (retract e.1,retract e.2) ∈ regionEdges tree i)
    {u v : Nat} (link : Linked tree u v) : Linked (regionEdges tree i) (retract u) (retract v) := by
  induction link with
  | rel u v seen =>
    rcases covers (u,v) seen with same | present
    · exact same ▸ Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ present
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ h => exact Relation.EqvGen.symm _ _ h
  | trans _ _ _ _ _ h k => exact Relation.EqvGen.trans _ _ _ h k

theorem frame_spanning (bs : List ClauseBlock) (i : Nat) :
    Spanning (regionEdges (allEdges (menus bs)) i) (regionEdges (greedyTree (allEdges (menus bs))) i) := by
  let full := allEdges (menus bs)
  let tree := greedyTree full
  have base : Spanning full tree := greedyTree_spans (menus_edges_nodup bs)
  refine ⟨base.subset.filter _,?_,?_⟩
  · apply freeLabels_forest ((forest_nodup base.forest).filter _)
    intro labels
    obtain ⟨p,fit⟩ := forest_realizes base.forest labels
    exact ⟨p,fun e he => fit e (List.mem_filter.mp he).1⟩
  · intro e he
    obtain ⟨live,eq⟩ := List.mem_filter.mp he
    have left : e.1/8 = i := beq_iff_eq.mp eq
    have right := (edge_has_single_frame live).symm.trans left
    let collapse (v : Nat) := if v/8 = i then v else e.1
    have rule (d : Edge) (hd : d ∈ tree) : collapse d.1 = collapse d.2 ∨
        (collapse d.1,collapse d.2) ∈ regionEdges tree i := by
      have same := edge_has_single_frame (base.subset.subset hd)
      by_cases atI : d.1/8 = i
      · have other := same.symm.trans atI
        have inside : d ∈ regionEdges tree i := List.mem_filter.mpr ⟨hd,beq_iff_eq.mpr atI⟩
        exact Or.inr (by simpa only [collapse,atI,other,ite_true,Prod.eta] using inside)
      · have other : d.2/8 ≠ i := fun h => atI (same.trans h)
        exact Or.inl (by simp [collapse,atI,other])
    have link := project_link rule (base.path e live)
    simpa only [collapse,left,right,ite_true] using link

private def star (i n : Nat) : List Edge :=
  (List.range n).map fun j => atEdge i 0 (j+1)

private theorem star_nodup (i n : Nat) : (star i n).Nodup := by
  apply List.Nodup.map _ (List.nodup_range (n := n))
  intro x y same
  have eq := congrArg Prod.snd same
  simp [atEdge,vertex] at eq
  omega

private theorem star_forest (i n : Nat) : Forest (star i n) := by
  apply freeLabels_forest (star_nodup i n)
  intro labels
  let p (v : Nat) := if v = vertex i 0 then false else labels (vertex i 0,v)
  refine ⟨p,?_⟩
  intro e he
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
  have apart : vertex i (j+1) ≠ vertex i 0 := by simp [vertex]
  simp [p,atEdge,edgeBit,apart]

private theorem star_link (i n k : Nat) (bound : k ≤ n) :
    Linked (star i n) (vertex i 0) (vertex i k) := by
  cases k with
  | zero => exact Relation.EqvGen.refl _
  | succ j =>
    apply Relation.EqvGen.rel
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩

private def tips (b : ClauseBlock) : Nat := if b.2.isNone then 2 else 3

private theorem star_inside (b : ClauseBlock) (i : Nat) :
    star (blockRegion i) (tips b) ⊆ (localSlots b i).map physical := by
  intro e mem
  cases when : b.2 <;>
    simp [star,tips,when,List.range_succ,localSlots,physical,triangle,theta] at mem ⊢
  · rcases mem with rfl | rfl <;> simp
  · rcases mem with rfl | rfl | rfl <;> simp

private theorem local_link (b : ClauseBlock) (i : Nat) {e : Edge}
    (mem : e ∈ (localSlots b i).map physical) :
    Linked (star (blockRegion i) (tips b)) e.1 e.2 := by
  have together (u v : Nat) (hu : u ≤ tips b) (hv : v ≤ tips b) :
      Linked (star (blockRegion i) (tips b)) (vertex (blockRegion i) u) (vertex (blockRegion i) v) :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (star_link _ _ _ hu)) (star_link _ _ _ hv)
  cases when : b.2
  · simp only [localSlots,when,triangle,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> apply together <;> simp [tips,when]
  · simp only [localSlots,when,theta,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> apply together <;> simp [tips,when]

private theorem frame_tree_length {bs : List ClauseBlock} (nd : (labels (slots bs)).Nodup)
    {b : ClauseBlock} {i : Nat} (atIdx : (b,i) ∈ bs.zipIdx) :
    (regionEdges (greedyTree (allEdges (menus bs))) (blockRegion i)).length = tips b := by
  let region := regionEdges (allEdges (menus bs)) (blockRegion i)
  let spoke := star (blockRegion i) (tips b)
  let arranged := region.filter spoke.contains
  have base : Spanning region (regionEdges (greedyTree (allEdges (menus bs))) (blockRegion i)) :=
    frame_spanning bs (blockRegion i)
  have perm : arranged.Perm spoke := by
    have unique : region.Nodup := (menus_edges_nodup bs).filter _
    apply (List.perm_ext_iff_of_nodup (unique.filter _) (star_nodup _ _)).mpr
    intro e
    change (e ∈ region.filter spoke.contains) ↔ e ∈ spoke
    simp only [List.mem_filter,List.contains_iff_mem,and_iff_right_iff_imp]
    exact fun h => (edge_in_region nd atIdx e).mpr (star_inside b i h)
  have control : Spanning region arranged := by
    refine ⟨List.filter_sublist,?_,?_⟩
    · apply freeLabels_forest (perm.nodup_iff.mpr (star_nodup _ _))
      intro lab
      obtain ⟨p,fit⟩ := forest_realizes (star_forest (blockRegion i) (tips b)) lab
      exact ⟨p,fun e he => fit e (perm.mem_iff.mp he)⟩
    · intro e he
      exact Relation.EqvGen.mono (fun u v h => perm.mem_iff.mpr h) _ _
        (local_link b i ((edge_in_region nd atIdx e).mp he))
  have len := (Nat.pow_right_inj (by decide : 1 < 2)).mp ((profile_count base).symm.trans (profile_count control))
  exact len.trans (perm.length_eq.trans (by simp [spoke,star]))

private theorem frame_partition_length (bs : List ClauseBlock) (i : Nat) :
    (regionEdges (allEdges (menus bs)) i).length =
      (regionEdges (greedyTree (allEdges (menus bs))) i).length +
      (regionEdges (Fundamental.chords (allEdges (menus bs)) (greedyTree (allEdges (menus bs)))) i).length := by
  let es := allEdges (menus bs)
  let tree := greedyTree es
  let regional := regionEdges es i
  let kept := regionEdges tree i
  let missing := regionEdges (Fundamental.chords es tree) i
  have basis := greedyTree_spans (menus_edges_nodup bs)
  have regionNd : regional.Nodup := (menus_edges_nodup bs).filter _
  have treeNd : kept.Nodup := (forest_nodup basis.forest).filter _
  have missNd : missing.Nodup := ((menus_edges_nodup bs).filter _).filter _
  have keepEq : (regional.filter kept.contains).Perm kept := by
    apply (List.perm_ext_iff_of_nodup (regionNd.filter _) treeNd).mpr
    intro e
    simp only [List.mem_filter,List.contains_iff_mem,and_iff_right_iff_imp]
    intro he
    obtain ⟨found,frame⟩ := List.mem_filter.mp he
    exact List.mem_filter.mpr ⟨basis.subset.subset found,frame⟩
  have missingEq : (regional.filter fun e => !kept.contains e).Perm missing := by
    apply (List.perm_ext_iff_of_nodup (regionNd.filter _) missNd).mpr
    intro e
    change e ∈ (es.filter fun d => frame d == i).filter (fun d => !(tree.filter fun x => frame x == i).contains d) ↔
      e ∈ (es.filter fun d => !tree.contains d).filter (fun d => frame d == i)
    simp [List.mem_filter,List.contains_eq_mem]
    tauto
  have length := List.length_eq_length_filter_add (l := regional) kept.contains
  rw [keepEq.length_eq,missingEq.length_eq] at length
  exact length

private theorem no_block_subset {bs : List ClauseBlock} {i : Nat}
    (absent : ¬ ∃ b j, (b,j) ∈ bs.zipIdx ∧ blockRegion j = i) :
    regionEdges (allEdges (menus bs)) i ⊆ [atEdge i 0 0] := by
  intro e he
  obtain ⟨seen,h⟩ := List.mem_filter.mp he
  have same : frame e = i := beq_iff_eq.mp h
  rcases every_edge_origin seen with ⟨s,hs,rfl⟩ | ⟨j,rfl⟩ | ⟨l,rfl⟩
  · obtain ⟨⟨b,j⟩,inList,inside⟩ := List.mem_flatMap.mp hs
    have own : frame (physical s) = blockRegion j := (local_region inside).1
    exact (absent ⟨b,j,inList,own.symm.trans same⟩).elim
  · rw [frame_impossible] at same
    simp [impossible,same]
  · rw [frame_loose] at same
    simp [loose,same]

theorem block_chord_count {bs : List ClauseBlock} (nd : (labels (slots bs)).Nodup)
    {b : ClauseBlock} {j : Nat} (atIdx : (b,j) ∈ bs.zipIdx) :
    (regionEdges (Fundamental.chords (allEdges (menus bs)) (greedyTree (allEdges (menus bs))))
      (blockRegion j)).length = if b.2.isNone then 1 else 2 := by
  have sizes := frame_partition_length bs (blockRegion j)
  have unique : (regionEdges (allEdges (menus bs)) (blockRegion j)).Nodup := (menus_edges_nodup bs).filter _
  have perm := (List.perm_ext_iff_of_nodup unique (local_edges_nodup b j)).mpr (edge_in_region nd atIdx)
  rw [perm.length_eq,frame_tree_length nd atIdx,List.length_map] at sizes
  cases when : b.2 <;> simp [localSlots,when,triangle,theta,tips] at sizes ⊢ <;> omega

theorem menus_chord_limit {bs : List ClauseBlock} (nd : (labels (slots bs)).Nodup) : ChordLimit (menus bs) := by
  intro i
  by_cases present : ∃ b j, (b,j) ∈ bs.zipIdx ∧ blockRegion j = i
  · obtain ⟨b,j,atIdx,rfl⟩ := present
    rw [block_chord_count nd atIdx]
    split <;> decide
  · have upper := (List.subperm_of_subset ((menus_edges_nodup bs).filter _) (no_block_subset present)).length_le
    change (regionEdges (allEdges (menus bs)) i).length ≤ 1 at upper
    have sizes := frame_partition_length bs i
    omega

theorem menus_layout {bs : List ClauseBlock} (nd : (labels (slots bs)).Nodup) :
    layoutCheck (Batch.fullBoard (menus bs)) (blocksFor (Batch.fullBoard (menus bs))) = true :=
  recognition_of_chord_limit (menus_edges_nodup bs) (menus_chord_limit nd)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph
