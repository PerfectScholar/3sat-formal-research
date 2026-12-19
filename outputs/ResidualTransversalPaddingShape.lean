import ResidualTransversalPadding

/-! The padding preserves the degree bound and confines all new conflicts to private components. -/
namespace CanonicalResidual.ConflictTransversal.Padding

open CanonicalResidual.ConflictTransversal

private theorem label_injective (k : Key) : Function.Injective (label (V := V) k) :=
  fun _ _ eq => congrArg Prod.snd (Sum.inr.inj eq)

private theorem keys_nodup (g : Instance V) : (keys g).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    have h : (missing p.1).Nodup := by
      unfold missing
      split <;> split <;> decide
    exact h.map (fun _ _ eq => congrArg Prod.snd eq)
  · have indices : (g.1.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' _
    apply (List.pairwise_map.mp indices).imp
    intro p q different
    change List.Disjoint (missingKeys p) (missingKeys q)
    rw [List.disjoint_left]
    intro k left right
    obtain ⟨b,_,fromP⟩ := List.mem_map.mp left
    obtain ⟨c,_,fromQ⟩ := List.mem_map.mp right
    exact different ((congrArg Prod.fst fromP).trans (congrArg Prod.fst fromQ).symm)

private theorem flatMap_split (xs : List α) (left right : α → List β) :
    (xs.flatMap fun x => left x ++ right x).Perm (xs.flatMap left ++ xs.flatMap right) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    apply (List.Perm.append_left (left x ++ right x) ih).trans
    simpa only [List.append_assoc] using List.Perm.append_left (left x)
      (List.perm_append_comm_assoc (right x) (xs.flatMap left) (xs.flatMap right))

private def gadgetNodes (k : Key) : List (Lift V) := label k 12 :: fourBlocks.flatten.map (label k)

private theorem all_vertices (g : Instance V) : (pad g).1.flatten.Perm
    (g.1.flatten.map Sum.inl ++ (keys g).flatMap gadgetNodes) := by
  let old : List V × Nat → List (Lift V) := fun p => p.1.map Sum.inl
  let extra : List V × Nat → List (Lift V) := fun p => (missingKeys p).map (fun k => label k 12)
  have ordered := flatMap_split g.1.zipIdx old extra
  have originals : g.1.zipIdx.flatMap old = g.1.flatten.map Sum.inl := by
    unfold old
    rw [← List.map_flatMap]
    change ((g.1.zipIdx.map Prod.fst).flatten.map Sum.inl) = _
    rw [List.zipIdx_map_fst]
  have added : g.1.zipIdx.flatMap extra = (keys g).map (fun k => label k 12) := by
    unfold extra keys
    rw [List.map_flatMap]
  rw [originals,added] at ordered
  have gadgetBodies : ((keys g).flatMap (gadgetBlocks (V := V))).flatten =
      (keys g).flatMap (fun k => fourBlocks.flatten.map (label k)) := by
    rw [← List.flatMap_id (L := (keys g).flatMap (gadgetBlocks (V := V))),List.flatMap_assoc]
    apply List.flatMap_congr
    intro k _
    rw [List.flatMap_id]
    exact List.map_flatten.symm
  have collect : ((keys g).map (fun k => label (V := V) k 12) ++
      (keys g).flatMap (fun k => fourBlocks.flatten.map (label k))).Perm ((keys g).flatMap gadgetNodes) := by
    have h := (flatMap_split (keys g) (fun k => [label (V := V) k 12])
      (fun k => fourBlocks.flatten.map (label k))).symm
    have singles (ks : List Key) : (ks.flatMap (fun k => [label (V := V) k 12])) = ks.map (fun k => label k 12) := by
      induction ks with
      | nil => rfl
      | cons k ks ih => simp [ih]
    rw [singles] at h
    exact h
  rw [pad,padWith,List.flatten_append,gadgetBodies]
  have joined := List.Perm.append_left (g.1.flatten.map Sum.inl) collect
  exact (ordered.append_right _).trans (by simpa only [List.append_assoc] using joined)

private theorem gadget_nodes_form {v : Lift V} {k : Key} (used : v ∈ gadgetNodes k) :
    ∃ n, v = label k n := by
  rcases List.mem_cons.mp used with rfl | body
  · exact ⟨12,rfl⟩
  · obtain ⟨u,_,same⟩ := List.mem_map.mp body
    exact ⟨u,same.symm⟩

theorem padding_keys_nodup (g : Instance V) : (keys g).Nodup := keys_nodup g

theorem pad_partition (g : Instance V) (partition : g.1.flatten.Nodup) : (pad g).1.flatten.Nodup := by
  apply (all_vertices g).nodup_iff.mpr
  apply List.nodup_append.mpr
  refine ⟨partition.map Sum.inl_injective,?_,?_⟩
  · apply List.nodup_flatMap.mpr
    constructor
    · intro k _
      apply List.nodup_cons.mpr
      refine ⟨?_, component_nodes.map (label_injective k)⟩
      intro repeated
      obtain ⟨u,used,same⟩ := List.mem_map.mp repeated
      have beneath : ∀ n ∈ fourBlocks.flatten, n < 12 := by decide
      have low := beneath u used
      have atPort := label_injective k same
      omega
    · apply (keys_nodup g).imp
      intro k j notSame
      change List.Disjoint (gadgetNodes (V := V) k) (gadgetNodes j)
      rw [List.disjoint_left]
      intro v first second
      obtain ⟨n,rfl⟩ := gadget_nodes_form first
      obtain ⟨m,same⟩ := gadget_nodes_form second
      exact notSame (congrArg Prod.fst (Sum.inr.inj same))
  · intro v used w more same
    obtain ⟨src,_,rfl⟩ := List.mem_map.mp used
    obtain ⟨k,_,inGadget⟩ := List.mem_flatMap.mp more
    obtain ⟨n,rfl⟩ := gadget_nodes_form inGadget
    cases same

private theorem old_vertex {g : Instance V} {x : V} (used : x ∈ g.1.flatten) :
    Sum.inl x ∈ (pad g).1.flatten := by
  obtain ⟨row,inG,listed⟩ := List.mem_flatten.mp used
  obtain ⟨i,location⟩ := List.mem_iff_getElem?.mp inG
  have indexed : (row,i) ∈ g.1.zipIdx := List.mem_zipIdx_iff_getElem?.mpr location
  have tagged := pad_original_block (g := g) indexed
  exact List.mem_flatten.mpr ⟨_,tagged,List.mem_append_left _ (List.mem_map_of_mem listed)⟩

private theorem gadget_vertex {g : Instance V} {k : Key} (active : k ∈ keys g) {n : Nat}
    (used : n = 12 ∨ n ∈ fourBlocks.flatten) : label k n ∈ (pad g).1.flatten := by
  rcases used with rfl | original
  · obtain ⟨p,seen,inRow⟩ := List.mem_flatMap.mp active
    exact List.mem_flatten.mpr ⟨_,pad_original_block seen,
      List.mem_append_right _ (List.mem_map_of_mem inRow)⟩
  · obtain ⟨B,seen,inside⟩ := List.mem_flatten.mp original
    exact List.mem_flatten.mpr ⟨_,pad_gadget_block active seen,List.mem_map_of_mem inside⟩

theorem padWith_endpoints (g : Instance V) (edges : Edges)
    (endpoints : ∀ e ∈ g.2, e.1 ∈ g.1.flatten ∧ e.2 ∈ g.1.flatten)
    (covered : ∀ e ∈ edges, (e.1 = 12 ∨ e.1 ∈ fourBlocks.flatten) ∧ (e.2 = 12 ∨ e.2 ∈ fourBlocks.flatten)) :
    ∀ e ∈ (padWith edges g).2, e.1 ∈ (padWith edges g).1.flatten ∧ e.2 ∈ (padWith edges g).1.flatten := by
  intro e used
  rcases padWith_edge.mp used with ⟨src,seen,rfl⟩ | ⟨k,active,inner,seen,rfl⟩
  · exact ⟨old_vertex (endpoints _ seen).1,old_vertex (endpoints _ seen).2⟩
  · exact ⟨gadget_vertex active (covered _ seen).1,gadget_vertex active (covered _ seen).2⟩

theorem pad_endpoints (g : Instance V) (endpoints : ∀ e ∈ g.2, e.1 ∈ g.1.flatten ∧ e.2 ∈ g.1.flatten) :
    ∀ e ∈ (pad g).2, e.1 ∈ (pad g).1.flatten ∧ e.2 ∈ (pad g).1.flatten :=
  padWith_endpoints g links endpoints link_covered

theorem padWith_loopless (g : Instance V) (edges : Edges) (loopless : ∀ v, (v,v) ∉ g.2)
    (auxLoopless : ∀ e ∈ edges, e.1 ≠ e.2) : ∀ v, (v,v) ∉ (padWith edges g).2 := by
  intro v used
  rcases padWith_edge.mp used with ⟨src,seen,eq⟩ | ⟨k,_,src,seen,eq⟩
  · have same := Sum.inl.inj ((congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm)
    have loop : src = (src.1,src.1) := Prod.ext rfl same.symm
    exact loopless src.1 (loop ▸ seen)
  · exact auxLoopless _ seen (label_injective k ((congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm))

theorem pad_loopless (g : Instance V) (loopless : ∀ v, (v,v) ∉ g.2) : ∀ v, (v,v) ∉ (pad g).2 :=
  padWith_loopless g links loopless link_loopless

private theorem left_adjacent {g : Instance V} {edges : Edges} {v : V} {w : Lift V}
    (a : Adjacent (padWith edges g).2 (.inl v) w) :
    ∃ u, w = .inl u ∧ Adjacent g.2 v u := by
  rcases a with head | tail
  · rcases padWith_edge.mp head with ⟨⟨x,y⟩,used,same⟩ | ⟨k,_,e,_,same⟩
    · have eq : x = v := Sum.inl.inj (congrArg Prod.fst same)
      subst x
      exact ⟨y,(congrArg Prod.snd same).symm,Or.inl used⟩
    · have impossible := congrArg Prod.fst same
      cases impossible
  · rcases padWith_edge.mp tail with ⟨⟨x,y⟩,used,same⟩ | ⟨k,_,e,_,same⟩
    · have eq : y = v := Sum.inl.inj (congrArg Prod.snd same)
      subst y
      exact ⟨x,(congrArg Prod.fst same).symm,Or.inr used⟩
    · have impossible := congrArg Prod.snd same
      cases impossible

private theorem right_adjacent {g : Instance V} {edges : Edges} {k : Key} {v : Nat} {w : Lift V}
    (a : Adjacent (padWith edges g).2 (label k v) w) : ∃ u, w = label k u ∧ Adjacent edges v u := by
  rcases a with head | tail
  · rcases padWith_edge.mp head with ⟨src,_,same⟩ | ⟨j,_,⟨x,y⟩,used,same⟩
    · have impossible := congrArg Prod.fst same
      cases impossible
    · have eq : (j,x) = (k,v) := Sum.inr.inj (congrArg Prod.fst same)
      cases eq
      exact ⟨y,(congrArg Prod.snd same).symm,Or.inl used⟩
  · rcases padWith_edge.mp tail with ⟨src,_,same⟩ | ⟨j,_,⟨x,y⟩,used,same⟩
    · have impossible := congrArg Prod.snd same
      cases impossible
    · have eq : (j,y) = (k,v) := Sum.inr.inj (congrArg Prod.snd same)
      cases eq
      exact ⟨x,(congrArg Prod.fst same).symm,Or.inr used⟩

theorem padWith_degree (g : Instance V) (edges : Edges) (degree : TwoNeighbors g)
    (auxDegree : TwoNeighbors (fourBlocks,edges)) : TwoNeighbors (padWith edges g) := by
  intro v
  rcases v with v | ⟨k,v⟩
  · obtain ⟨ns,count,cover⟩ := degree v
    refine ⟨ns.map Sum.inl,by simpa only [List.length_map] using count,fun w edge => ?_⟩
    obtain ⟨y,rfl,adjacent⟩ := left_adjacent edge
    exact List.mem_map_of_mem (cover _ adjacent)
  · obtain ⟨ns,count,cover⟩ := auxDegree v
    refine ⟨ns.map (label k),by simpa only [List.length_map] using count,fun w edge => ?_⟩
    obtain ⟨y,rfl,adjacent⟩ := right_adjacent edge
    exact List.mem_map_of_mem (cover _ adjacent)

theorem pad_degree (g : Instance V) (degree : TwoNeighbors g) : TwoNeighbors (pad g) :=
  padWith_degree g links degree link_degree

def ComponentsAtMost (g : Instance V) (size : Nat) : Prop := ∀ v, ∃ group : List V,
  v ∈ group ∧ group.length ≤ size ∧ ∀ x ∈ group, ∀ y, Adjacent g.2 x y → y ∈ group

theorem padWith_components (g : Instance V) (edges : Edges) (size : Nat) (bound : 3 ≤ size)
    (small : SmallComponents g) (auxSmall : ComponentsAtMost (fourBlocks,edges) size) :
    ComponentsAtMost (padWith edges g) size := by
  intro v
  rcases v with v | ⟨k,v⟩
  · obtain ⟨group,self,count,closed⟩ := small v
    refine ⟨group.map Sum.inl,List.mem_map_of_mem self,by simpa only [List.length_map] using count.trans bound,?_⟩
    intro w used y adj
    obtain ⟨src,inGroup,rfl⟩ := List.mem_map.mp used
    obtain ⟨other,rfl,seen⟩ := left_adjacent adj
    exact List.mem_map_of_mem (closed _ inGroup _ seen)
  · obtain ⟨group,self,count,closed⟩ := auxSmall v
    refine ⟨group.map (label k),List.mem_map_of_mem self,by simpa only [List.length_map] using count,?_⟩
    intro w used y adj
    obtain ⟨src,inGroup,rfl⟩ := List.mem_map.mp used
    obtain ⟨other,rfl,seen⟩ := right_adjacent adj
    exact List.mem_map_of_mem (closed _ inGroup _ seen)

theorem pad_components (g : Instance V) (small : SmallComponents g) : ComponentsAtMost (pad g) 5 :=
  padWith_components g links 5 (by decide) small link_components

private theorem length_flatMap_const (xs : List α) (f : α → List β) (n : Nat)
    (size : ∀ x, (f x).length = n) : (xs.flatMap f).length = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [size,ih,Nat.mul_succ,Nat.add_comm]

theorem padWith_size (g : Instance V) (edges : Edges) :
    (padWith edges g).1.length = g.1.length + 4 * (keys g).length ∧
    (padWith edges g).2.length = g.2.length + edges.length * (keys g).length := by
  simp only [padWith,List.length_append,List.length_map,List.length_zipIdx]
  rw [length_flatMap_const (keys g) _ 4 (fun k => by simp [gadgetBlocks,fourBlocks]),
    length_flatMap_const (keys g) _ edges.length (fun k => by simp [gadgetEdgesWith])]
  exact ⟨rfl,rfl⟩

theorem pad_size (g : Instance V) : (pad g).1.length = g.1.length + 4 * (keys g).length ∧
    (pad g).2.length = g.2.length + 12 * (keys g).length := padWith_size g links

theorem pad_vertices (g : Instance V) :
    (pad g).1.flatten.length = g.1.flatten.length + 13 * (keys g).length := by
  rw [(all_vertices g).length_eq,List.length_append,List.length_map]
  rw [length_flatMap_const (keys g) _ 13 (fun k => by simp [gadgetNodes,fourBlocks])]

end CanonicalResidual.ConflictTransversal.Padding

#print axioms CanonicalResidual.ConflictTransversal.Padding.pad_partition
#print axioms CanonicalResidual.ConflictTransversal.Padding.pad_degree
#print axioms CanonicalResidual.ConflictTransversal.Padding.pad_components
#print axioms CanonicalResidual.ConflictTransversal.Padding.pad_size
#print axioms CanonicalResidual.ConflictTransversal.Padding.pad_vertices
