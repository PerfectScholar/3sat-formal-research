import ResidualChoiceBundleCompiledParityTables

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity

open ConflictTransversal ConflictTransversal.ClassRelaxation

private abbrev Row := List Nat × Nat

private def vertices (p : Row) : List Vertex := (List.range p.1.length).map (p.2,·)

private def entries (p : Row) : List Mark :=
  p.1.zipIdx.map (fun x => (p.2,((p.2,x.2),color x.1)))

private def model (rs : List (List Nat)) (es : List (Vertex × Vertex)) : Input :=
  ((rs.zipIdx.map vertices,es),(rs.zipIdx.flatMap entries).map Prod.snd)

private theorem labels_look (p : Row) (x : OptionLabel) (here : x ∈ (entries p).map Prod.snd) :
    x.1 ∈ vertices p ∧ x.1.1 = p.2 := by
  simp only [entries,List.map_map,Function.comp_def,List.mem_map] at here
  obtain ⟨t,ht,rfl⟩ := here
  have bound := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ht)).1
  exact ⟨List.mem_map_of_mem (List.mem_range.mpr bound),rfl⟩

private theorem first_of_vertex (p : Row) (v : Vertex) (here : v ∈ vertices p) :
    v.1 = p.2 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp here
  rfl

private theorem filtered_group {α β : Type} (key : α → Nat) (g : α → List β) (xs : List α)
    (nodup : (xs.map key).Nodup) {p : α} (here : p ∈ xs) :
    xs.flatMap (fun q => if key q = key p then g q else []) = g p := by
  induction xs with
  | nil => simp at here
  | cons a rest ih =>
    have distinct := List.nodup_cons.mp (show (key a :: rest.map key).Nodup from nodup)
    rcases List.mem_cons.mp here with rfl | later
    · have other : rest.flatMap (fun q => if key q = key p then g q else []) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro q hq
        have off : key q ≠ key p := fun hit => distinct.1 (hit ▸ List.mem_map_of_mem hq)
        simp [off]
      simp [other]
    · have off : key a ≠ key p := fun eq => distinct.1 (eq.symm ▸ List.mem_map_of_mem later)
      simp [off,ih distinct.2 later]

private theorem menu_model (rs : List (List Nat)) (es : List (Vertex × Vertex))
    (loopless : ∀ e ∈ es, e.1 ≠ e.2) {p : Row} (hp : p ∈ rs.zipIdx) :
    Deficit.menu (model rs es) (vertices p) = (entries p).map Prod.snd := by
  have noLoop (v : Vertex) : blocked (model rs es) v v = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    rcases blocked_exact.mp yes with h | h <;> exact loopless _ h rfl
  unfold Deficit.menu
  simp only [noLoop,Bool.not_false,Bool.and_true]
  change ((rs.zipIdx.flatMap entries).map Prod.snd).filter (fun x => (vertices p).contains x.1) = _
  rw [List.map_flatMap,List.filter_flatMap]
  have once : (rs.zipIdx.map Prod.snd).Nodup := List.nodup_zipIdx_map_snd rs
  calc
    _ = rs.zipIdx.flatMap (fun q => if q.2 = p.2 then (entries q).map Prod.snd else []) := by
      apply List.flatMap_congr
      intro q hq
      by_cases same : q.2 = p.2
      · have equal := List.inj_on_of_nodup_map once hq hp same
        subst q
        simp only [ite_true]
        exact List.filter_eq_self.mpr (fun x hx => List.contains_iff_mem.mpr (labels_look p x hx).1)
      · rw [ite_eq_right same]
        apply List.filter_eq_nil_iff.mpr
        intro x hx yes
        have row := first_of_vertex _ _ (List.contains_iff_mem.mp yes)
        exact same ((labels_look q x hx).2.symm.trans row)
    _ = (entries p).map Prod.snd := filtered_group Prod.snd (fun q => (entries q).map Prod.snd) _ once hp

private theorem indexed_vertices (rs : List (List Nat)) :
    (rs.zipIdx.map vertices).zipIdx = rs.zipIdx.map (fun p => (vertices p,p.2)) := by
  apply List.ext_getElem (by simp)
  intro i hl hr
  simp only [List.getElem_zipIdx,List.getElem_map,Nat.zero_add]

private theorem marks_model (rs : List (List Nat)) (es : List (Vertex × Vertex))
    (loopless : ∀ e ∈ es, e.1 ≠ e.2) :
    marked (model rs es) = rs.zipIdx.flatMap entries := by
  unfold marked
  change ((rs.zipIdx.map vertices).zipIdx).flatMap _ = _
  rw [indexed_vertices,List.flatMap_map]
  apply List.flatMap_congr
  intro p hp
  change (Deficit.menu (model rs es) (vertices p)).map (p.2,·) = entries p
  rw [menu_model rs es loopless hp]
  unfold entries
  simp only [List.map_map,Function.comp_def]

theorem marks_exact : marked frozen = marksTable := by
  have loopless : boardEdges.all (fun e => e.1 != e.2) = true := by decide +kernel
  exact marks_model colorRows boardEdges (fun e he => bne_iff_ne.mp (List.all_eq_true.mp loopless e he))

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity
