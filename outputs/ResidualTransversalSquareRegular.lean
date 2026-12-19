import ResidualTransversalSquareNative

/-! Turn each isolated option into a square with a satisfiable private triple. -/
namespace CanonicalResidual.ConflictTransversal.Squares

open CanonicalResidual.ConflictTransversal

structure Tiling (g : Instance V) (cells : List (Cell V)) : Prop where
  unique : (cells.flatMap nodes).Nodup
  width : ∀ c ∈ cells, c.1.length = 2 ∧ c.2.length = 2
  conflicts : g.2 = edges cells
  cover : ∀ v, v ∈ g.1.flatten ↔ v ∈ cells.flatMap nodes

def Regular (g : Instance V) : Prop :=
  (∀ B ∈ g.1, B.length = 3) ∧ g.1.flatten.Nodup ∧ ∃ cells, Tiling g cells

def Separated (g : Instance V) (cells : List (Cell V)) : Prop :=
  ∀ B ∈ g.1, ∀ c ∈ cells, ∀ u ∈ B, ∀ v ∈ B, u ∈ nodes c → v ∈ nodes c → u = v

def TernarySquares (g : Instance V) : Prop :=
  (∀ B ∈ g.1, B.length = 3) ∧ g.1.flatten.Nodup ∧ ∃ cells, Tiling g cells ∧ Separated g cells

abbrev Added (V : Type) (I : Type) := V ⊕ (I × Nat)

theorem edges_append (left right : List (Cell V)) : edges (left ++ right) = edges left ++ edges right :=
  List.flatMap_append

def fresh (key : I) (j : Nat) : Added V I := .inr (key,j)

theorem fresh_injective (key : I) : Function.Injective (fresh (V := V) key) :=
  fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)

def hasEdge [DecidableEq V] (es : List (V × V)) (v : V) : Bool :=
  es.any (fun e => (e.1 == v) || (e.2 == v))

theorem hasEdge_exact [DecidableEq V] {es : List (V × V)} {v : V} :
    hasEdge es v = true ↔ ∃ w, Adjacent es v w := by
  simp only [hasEdge,List.any_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨x,y⟩,used,eq | eq⟩
    · exact ⟨y,Or.inl (eq ▸ used)⟩
    · exact ⟨x,Or.inr (eq ▸ used)⟩
  · rintro ⟨w,edge | edge⟩
    · exact ⟨(v,w),edge,Or.inl rfl⟩
    · exact ⟨(w,v),edge,Or.inr rfl⟩

def singletons [DecidableEq V] (g : Instance V) : List V := g.1.flatten.filter fun v => !hasEdge g.2 v

def singleCell (v : V) : Cell (Added V V) := ([.inl v,fresh v 0],[fresh v 1,fresh v 2])

def singleRow (v : V) : List (Added V V) := [fresh v 0,fresh v 1,fresh v 2]

def regularize [DecidableEq V] (g : Instance V) : Instance (Added V V) :=
  (g.1.map (List.map Sum.inl) ++ (singletons g).map singleRow,
    g.2.map (Padding.mapEdge Sum.inl) ++ edges ((singletons g).map singleCell))

theorem regularize_exact [DecidableEq V] (g : Instance V) : HasTransversal (regularize g) ↔ HasTransversal g := by
  constructor
  · rintro ⟨pick,hits,independent⟩
    refine ⟨pick ∘ Sum.inl,?_,?_⟩
    · intro B used
      have H : B.map (Sum.inl : V → Added V V) ∈ (regularize g).1 :=
        List.mem_append_left _ (List.mem_map_of_mem used)
      obtain ⟨w,inRow,selected⟩ := hits _ H
      obtain ⟨v,inB,rfl⟩ := List.mem_map.mp inRow
      exact ⟨v,inB,selected⟩
    · intro e used selected
      exact independent (Padding.mapEdge Sum.inl e) (List.mem_append_left _ (List.mem_map_of_mem used)) selected
  · rintro ⟨old,hits,independent⟩
    let pick : Added V V → Bool := fun v => v.elim old (fun p => p.2 == 0)
    refine ⟨pick,?_,?_⟩
    · intro B used
      rcases List.mem_append.mp used with original | added
      · obtain ⟨R,inG,rfl⟩ := List.mem_map.mp original
        obtain ⟨v,inR,on⟩ := hits R inG
        exact ⟨.inl v,List.mem_map_of_mem inR,on⟩
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp added
        exact ⟨fresh v 0,by simp [singleRow],rfl⟩
    · rintro ⟨u,v⟩ used selected
      rcases List.mem_append.mp used with prior | added
      · obtain ⟨⟨a,b⟩,inG,equal⟩ := List.mem_map.mp prior
        cases equal
        exact independent (a,b) inG selected
      · obtain ⟨c,inCells,_,right⟩ := edge_mem.mp added
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp inCells
        simp only [singleCell,List.mem_cons,List.not_mem_nil,or_false] at right
        rcases right with rfl | rfl <;> rfl

private theorem cell_used [DecidableEq V] {cells : List (Cell V)}
    (width : ∀ c ∈ cells, c.1.length = 2 ∧ c.2.length = 2) {v : V} :
    hasEdge (edges cells) v = true ↔ v ∈ cells.flatMap nodes := by
  rw [hasEdge_exact]
  constructor
  · rintro ⟨w,adjacent⟩
    by_contra absent
    exact nodes_isolate absent w adjacent
  · intro used
    obtain ⟨c,inCells,inside⟩ := List.mem_flatMap.mp used
    obtain ⟨l,r⟩ := width c inCells
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil c.1 (fun eq => by simp [eq] at l)
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil c.2 (fun eq => by simp [eq] at r)
    rcases List.mem_append.mp inside with left | right
    · exact ⟨y,Or.inl (edge_mem.mpr ⟨c,inCells,left,hy⟩)⟩
    · exact ⟨x,Or.inr (edge_mem.mpr ⟨c,inCells,hx,right⟩)⟩

private theorem singleRows_nodes [DecidableEq V] {g : Instance V} {v : Added V V} :
    v ∈ ((singletons g).map singleRow).flatten ↔ ∃ k ∈ singletons g, v ∈ singleRow k := by
  simp only [List.mem_flatten,List.mem_map]
  exact ⟨fun ⟨_,⟨k,h,rfl⟩,q⟩ => ⟨k,h,q⟩,fun ⟨k,h,q⟩ => ⟨_,⟨k,h,rfl⟩,q⟩⟩

private theorem single_contains {v : Added V V} {k : V} : v ∈ nodes (singleCell k) ↔ v = Sum.inl k ∨ v ∈ singleRow k := by
  simp [nodes,singleCell,singleRow]

private theorem singleRow_key {k : V} {v : Added V V} (inside : v ∈ singleRow k) : ∃ i, v = fresh k i := by
  simp only [singleRow,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl <;> exact ⟨_,rfl⟩

theorem regularize_shape [DecidableEq V] (g : Instance V) (shape : ExactSquares g) : Regular (regularize g) := by
  obtain ⟨triples,partition,endpoints,cells,unique,width,conflicts⟩ := shape
  have spare {v : V} : v ∈ singletons g ↔ v ∈ g.1.flatten ∧ v ∉ cells.flatMap nodes := by
    rw [singletons,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,conflicts,cell_used width]
  have singlesUnique := partition.filter (fun v => !hasEdge g.2 v)
  have singleNodes : ((singletons g).flatMap (nodes ∘ singleCell)).Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro v _
      simp [nodes,singleCell,fresh]
    · apply singlesUnique.imp
      intro k j different
      change List.Disjoint (nodes (singleCell k)) (nodes (singleCell j))
      rw [List.disjoint_left]
      intro v kIn jIn
      rcases single_contains.mp kIn with rfl | left <;> rcases single_contains.mp jIn with eq | right
      · exact different (Sum.inl.inj eq)
      · obtain ⟨i,impossible⟩ := singleRow_key right
        cases impossible
      · obtain ⟨i,e⟩ := singleRow_key left
        rw [e] at eq
        cases eq
      · obtain ⟨i,rfl⟩ := singleRow_key left
        obtain ⟨h,eq⟩ := singleRow_key right
        exact different (congrArg Prod.fst (Sum.inr.inj eq))
  have coveredOld {v : V} (inside : v ∈ cells.flatMap nodes) : v ∈ g.1.flatten := by
    obtain ⟨w,edge⟩ := hasEdge_exact.mp (by rw [conflicts]; exact (cell_used width).mpr inside : hasEdge g.2 v = true)
    exact edge.elim (fun h => (endpoints _ h).1) (fun h => (endpoints _ h).2)
  refine ⟨?_,?_,cells.map (mapCell Sum.inl) ++ (singletons g).map singleCell,?_⟩
  · intro B used
    rcases List.mem_append.mp used with prior | extra
    · obtain ⟨R,inG,rfl⟩ := List.mem_map.mp prior
      simpa using triples R inG
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp extra
      rfl
  · simp only [regularize,List.flatten_append,← List.map_flatten (f := Sum.inl)]
    apply List.nodup_append.mpr
    refine ⟨partition.map Sum.inl_injective,?_,?_⟩
    · change ((singletons g).flatMap singleRow).Nodup
      exact (List.Sublist.flatMap_right (singletons g) (fun v _ => List.sublist_cons_self (Sum.inl v) (singleRow v))).nodup singleNodes
    · intro u uOld v vNew eq
      subst v
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp uOld
      obtain ⟨k,_,row⟩ := singleRows_nodes.mp vNew
      obtain ⟨i,impossible⟩ := singleRow_key row
      cases impossible
  · constructor
    · rw [List.flatMap_append,map_allNodes,List.flatMap_map]
      refine List.nodup_append.mpr ⟨unique.map Sum.inl_injective,singleNodes,?_⟩
      intro u uOld v vNew same
      subst v
      obtain ⟨a,inOld,rfl⟩ := List.mem_map.mp uOld
      obtain ⟨k,isSpare,inside⟩ := List.mem_flatMap.mp vNew
      rcases single_contains.mp inside with eq | row
      · have equal := Sum.inl.inj eq
        subst k
        exact (spare.mp isSpare).2 inOld
      · obtain ⟨i,impossible⟩ := singleRow_key row
        cases impossible
    · intro c used
      rcases List.mem_append.mp used with prior | extra
      · obtain ⟨d,inG,rfl⟩ := List.mem_map.mp prior
        simpa [mapCell] using width d inG
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp extra
        exact ⟨rfl,rfl⟩
    · rw [edges_append,map_edges,← conflicts]
      rfl
    · intro v
      rw [List.flatMap_append,map_allNodes,List.flatMap_map]
      simp only [regularize,List.flatten_append,← List.map_flatten (f := Sum.inl),
        List.mem_append,List.mem_map,singleRows_nodes,List.mem_flatMap,single_contains]
      constructor
      · rintro (⟨u,inG,rfl⟩ | ⟨k,hk,inRow⟩)
        · by_cases inCell : u ∈ cells.flatMap nodes
          · exact Or.inl ⟨u,List.mem_flatMap.mp inCell,rfl⟩
          · exact Or.inr ⟨u,spare.mpr ⟨inG,inCell⟩,Or.inl rfl⟩
        · exact Or.inr ⟨k,hk,Or.inr inRow⟩
      · rintro (⟨u,inCell,rfl⟩ | ⟨k,hk,rfl | inRow⟩)
        · exact Or.inl ⟨u,coveredOld (List.mem_flatMap.mpr inCell),rfl⟩
        · exact Or.inl ⟨k,(spare.mp hk).1,rfl⟩
        · exact Or.inr ⟨k,hk,inRow⟩

end CanonicalResidual.ConflictTransversal.Squares

#print axioms CanonicalResidual.ConflictTransversal.Squares.regularize_exact
#print axioms CanonicalResidual.ConflictTransversal.Squares.regularize_shape
