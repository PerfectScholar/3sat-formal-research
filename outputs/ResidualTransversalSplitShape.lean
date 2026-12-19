import ResidualTransversalSplitGroups

/-! Every new group crosses three distinct fresh or original square components. -/
namespace CanonicalResidual.ConflictTransversal.Squares

open CanonicalResidual.ConflictTransversal

private theorem emit_vertices (u v w : V) (i : Nat) : (emitGroup ([u,v,w],i)).flatten.Perm
    ([Sum.inl u,Sum.inl v,Sum.inl w] ++ (List.range 12).map (fresh i)) := by
  rw [emitGroup_map,← List.map_flatten]
  have perm := threePort_partition.map (portMap u v w i)
  rw [List.map_append] at perm
  have inner : (List.range 12).map (portMap u v w i) = (List.range 12).map (fresh i) :=
    List.map_congr_left (fun n used => portMap_inner u v w i (List.mem_range.mp used))
  rw [inner] at perm
  exact perm

private theorem flatMap_append_perm (xs : List A) (old new : A → List B) :
    (xs.flatMap fun a => old a ++ new a).Perm (xs.flatMap old ++ xs.flatMap new) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    apply (List.Perm.append_left (old x ++ new x) ih).trans
    simpa only [List.append_assoc] using List.Perm.append_left (old x)
      (List.perm_append_comm_assoc (new x) (xs.flatMap old) (xs.flatMap new))

private def innerVertices (g : Instance V) : List (Added V Nat) :=
  g.1.zipIdx.flatMap fun p => (List.range 12).map (fresh p.2)

private theorem inner_cells (g : Instance V) : (privateCells g).flatMap nodes = innerVertices g := by
  rw [privateCells,List.flatMap_assoc,innerVertices]
  apply List.flatMap_congr
  intro p _
  rw [map_allNodes,threePort_nodes]

private theorem all_vertices (g : Instance V) (triples : ∀ B ∈ g.1, B.length = 3) :
    (splitGroups g).1.flatten.Perm (g.1.flatten.map Sum.inl ++ innerVertices g) := by
  let old (p : List V × Nat) : List (Added V Nat) := p.1.map Sum.inl
  let added (p : List V × Nat) := (List.range 12).map (fresh (V := V) p.2)
  have allRows : (splitGroups g).1.flatten = g.1.zipIdx.flatMap (fun p => (emitGroup p).flatten) := by
    change (g.1.zipIdx.flatMap emitGroup).flatten = _
    rw [← List.flatMap_id (L := g.1.zipIdx.flatMap emitGroup),List.flatMap_assoc]
    exact List.flatMap_congr (fun _ _ => List.flatMap_id)
  rw [allRows]
  have layout := List.Perm.flatMap_left g.1.zipIdx (f := fun p => (emitGroup p).flatten)
    (g := fun p => old p ++ added p) (by
      rintro ⟨row,i⟩ used
      have input := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp used)
      obtain ⟨u,v,w,rfl⟩ := triple_of_length (triples row input)
      exact emit_vertices u v w i)
  have sameOld : g.1.zipIdx.flatMap old = g.1.flatten.map Sum.inl := by
    unfold old
    rw [← List.map_flatMap]
    change (g.1.zipIdx.map Prod.fst).flatten.map Sum.inl = _
    rw [List.zipIdx_map_fst]
  refine layout.trans ((flatMap_append_perm _ _ _).trans ?_)
  rw [sameOld]
  rfl

private theorem inner_form {g : Instance V} {v : Added V Nat} (inside : v ∈ innerVertices g) :
    ∃ key tag, v = fresh key tag := by
  unfold innerVertices at inside
  obtain ⟨p,_,inP⟩ := List.mem_flatMap.mp inside
  obtain ⟨j,_,same⟩ := List.mem_map.mp inP
  exact ⟨p.2,j,same.symm⟩

private theorem inner_unique (g : Instance V) : (innerVertices g).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    exact (List.nodup_range).map (fresh_injective p.2)
  · have ips : (g.1.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' _
    apply (List.pairwise_map.mp ips).imp
    intro p q different
    change List.Disjoint ((List.range 12).map (fresh (V := V) p.2)) ((List.range 12).map (fresh q.2))
    rw [List.disjoint_left]
    intro z left right
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
    obtain ⟨j,_,same⟩ := List.mem_map.mp right
    exact different (congrArg Prod.fst (Sum.inr.inj same)).symm

private theorem add_unique {g : Instance V} {old : List V} (unique : old.Nodup) :
    (old.map Sum.inl ++ innerVertices g).Nodup := by
  refine List.nodup_append.mpr ⟨unique.map Sum.inl_injective,inner_unique g,?_⟩
  intro u left v right same
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp left
  obtain ⟨k,j,rfl⟩ := inner_form right
  cases same

private theorem width_input {g : Instance V} (triples : ∀ B ∈ g.1, B.length = 3)
    {B : List (Added V Nat)} (inside : B ∈ (splitGroups g).1) :
    ∃ u v w : V, ∃ i, ∃ R ∈ threePortRows, R.map (portMap u v w i) = B := by
  obtain ⟨⟨row,i⟩,used,emitted⟩ := List.mem_flatMap.mp inside
  have input := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp used)
  obtain ⟨u,v,w,rfl⟩ := triple_of_length (triples row input)
  rw [emitGroup_map] at emitted
  obtain ⟨R,present,rfl⟩ := List.mem_map.mp emitted
  exact ⟨u,v,w,i,R,present,rfl⟩

private theorem inl_large {a b c x : V} {i n : Nat} (eq : portMap a b c i n = .inl x) : 12 ≤ n := by
  by_contra small
  rw [portMap_inner _ _ _ _ (by omega)] at eq
  cases eq

private theorem fresh_small {a b c : V} {i n key tag : Nat} {R : List Nat} (known : R ∈ threePortRows)
    (used : n ∈ R) (eq : portMap a b c i n = fresh key tag) : n < 12 := by
  have valid : ∀ R ∈ threePortRows, ∀ n ∈ R, n < 15 := by decide
  have top := valid R known n used
  by_contra bound
  have small : n = 12 ∨ n = 13 ∨ n = 14 := by omega
  rcases small with rfl | rfl | rfl <;> cases eq

private theorem separates {g : Instance V} {cs : List (Cell V)} (triples : ∀ B ∈ g.1, B.length = 3) :
    Separated (splitGroups g) (cs.map (mapCell Sum.inl) ++ privateCells g) := by
  intro B inside C found u uB v vB uCell vCell
  obtain ⟨a,b,c,i,R,known,rfl⟩ := width_input triples inside
  obtain ⟨m,mR,rfl⟩ := List.mem_map.mp uB
  obtain ⟨n,nR,rfl⟩ := List.mem_map.mp vB
  suffices m = n by rw [this]
  by_contra different
  have distinct := threePort_distinct R known m mR n nR different
  rcases List.mem_append.mp found with prior | extra
  · obtain ⟨D,_,rfl⟩ := List.mem_map.mp prior
    rw [map_nodes] at uCell vCell
    obtain ⟨x,_,eqM⟩ := List.mem_map.mp uCell
    obtain ⟨y,_,eqN⟩ := List.mem_map.mp vCell
    exact distinct.2 ⟨inl_large eqM.symm,inl_large eqN.symm⟩
  · obtain ⟨p,_,present⟩ := List.mem_flatMap.mp extra
    obtain ⟨D,knownD,rfl⟩ := List.mem_map.mp present
    rw [map_nodes] at uCell vCell
    obtain ⟨x,inD,eqM⟩ := List.mem_map.mp uCell
    obtain ⟨y,inD',eqN⟩ := List.mem_map.mp vCell
    have mSmall := fresh_small known mR eqM.symm
    have nSmall := fresh_small known nR eqN.symm
    rw [portMap_inner _ _ _ _ mSmall] at eqM
    rw [portMap_inner _ _ _ _ nSmall] at eqN
    have sameM : x = m := congrArg Prod.snd (Sum.inr.inj eqM)
    have sameN : y = n := congrArg Prod.snd (Sum.inr.inj eqN)
    have division : ∀ D ∈ threePortCells, ∀ x ∈ nodes D, ∀ y ∈ nodes D, x / 4 = y / 4 := by decide
    exact distinct.1 ⟨mSmall,nSmall⟩ (sameM ▸ sameN ▸ division D knownD x inD y inD')

theorem splitGroups_shape (g : Instance V) (regular : Regular g) : TernarySquares (splitGroups g) := by
  obtain ⟨triples,partition,cs,tiling⟩ := regular
  have vertices := all_vertices g triples
  refine ⟨?_,vertices.nodup_iff.mpr (add_unique partition),cs.map (mapCell Sum.inl) ++ privateCells g,?_,separates triples⟩
  · intro B inside
    obtain ⟨u,v,w,i,R,known,rfl⟩ := width_input triples inside
    simpa using threePort_width R known
  · constructor
    · rw [List.flatMap_append,map_allNodes,inner_cells]
      exact add_unique tiling.unique
    · intro C found
      rcases List.mem_append.mp found with prior | extra
      · obtain ⟨D,used,rfl⟩ := List.mem_map.mp prior
        simpa [mapCell] using tiling.width D used
      · obtain ⟨p,_,inP⟩ := List.mem_flatMap.mp extra
        obtain ⟨D,used,rfl⟩ := List.mem_map.mp inP
        have width : ∀ D ∈ threePortCells, D.1.length = 2 ∧ D.2.length = 2 := by decide
        simpa [mapCell] using width D used
    · rw [edges_append,map_edges,← tiling.conflicts]
      rfl
    · intro v
      rw [vertices.mem_iff,List.flatMap_append,map_allNodes,inner_cells]
      simp only [List.mem_append,List.mem_map,tiling.cover]

end CanonicalResidual.ConflictTransversal.Squares

#print axioms CanonicalResidual.ConflictTransversal.Squares.splitGroups_shape
