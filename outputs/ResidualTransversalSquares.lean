import ResidualTransversalFourComponents

/-! A complete bipartite conflict component contributes one orientation bit. -/
namespace CanonicalResidual.ConflictTransversal.Squares

open CanonicalResidual.ConflictTransversal

abbrev Cell (V : Type) := List V × List V

def nodes (c : Cell V) : List V := c.1 ++ c.2

def localEdges (c : Cell V) : List (V × V) := c.1.flatMap (fun u => c.2.map (fun v => (u,v)))

def edges (cells : List (Cell V)) : List (V × V) := cells.flatMap localEdges

def SquareComponents (g : Instance V) : Prop := ∃ cells : List (Cell V),
  (cells.flatMap nodes).Nodup ∧ (∀ c ∈ cells, c.1.length = 2 ∧ c.2.length = 2) ∧ g.2 = edges cells

theorem edge_mem {cells : List (Cell V)} {u v : V} : (u,v) ∈ edges cells ↔
    ∃ c ∈ cells, u ∈ c.1 ∧ v ∈ c.2 := by
  constructor
  · intro used
    obtain ⟨c,inCells,inside⟩ := List.mem_flatMap.mp used
    obtain ⟨x,left,fromX⟩ := List.mem_flatMap.mp inside
    obtain ⟨y,right,same⟩ := List.mem_map.mp fromX
    cases same
    exact ⟨c,inCells,left,right⟩
  · rintro ⟨c,inCells,left,right⟩
    exact List.mem_flatMap.mpr ⟨c,inCells,List.mem_flatMap.mpr ⟨u,left,List.mem_map_of_mem right⟩⟩

def allowed (cells : List (Cell V)) (chooseSide : Cell V → Bool) (v : V) : Prop :=
  ∀ c ∈ cells, (v ∈ c.1 → chooseSide c = true) ∧ (v ∈ c.2 → chooseSide c = false)

theorem sides_exact (groups : List (List V)) (cells : List (Cell V)) :
    HasTransversal (groups,edges cells) ↔
      ∃ chooseSide : Cell V → Bool, ∀ B ∈ groups, ∃ v ∈ B, allowed cells chooseSide v := by
  classical
  constructor
  · rintro ⟨pick,hits,independent⟩
    let chooseSide (c : Cell V) := decide (∃ u ∈ c.1, pick u = true)
    refine ⟨chooseSide,?_⟩
    intro B used
    obtain ⟨v,inB,picked⟩ := hits B used
    refine ⟨v,inB,fun c inCells => ⟨fun left => decide_eq_true ⟨v,left,picked⟩,?_⟩⟩
    intro right
    apply Bool.eq_false_iff.mpr
    intro leftExists
    obtain ⟨u,left,chosen⟩ := of_decide_eq_true leftExists
    have forbidden := independent (u,v) (edge_mem.mpr ⟨c,inCells,left,right⟩) chosen
    simp [picked] at forbidden
  · rintro ⟨chooseSide,hits⟩
    let pick (v : V) := decide (allowed cells chooseSide v)
    refine ⟨pick,?_,?_⟩
    · intro B used
      obtain ⟨v,inB,ok⟩ := hits B used
      exact ⟨v,inB,decide_eq_true ok⟩
    · rintro ⟨u,v⟩ used on
      apply Bool.eq_false_iff.mpr
      intro both
      obtain ⟨c,inCells,left,right⟩ := edge_mem.mp used
      have first := (of_decide_eq_true on : allowed cells chooseSide u) c inCells
      have second := (of_decide_eq_true both : allowed cells chooseSide v) c inCells
      have impossible := second.2 right
      simp [first.1 left] at impossible

def mapCell (f : V → W) (c : Cell V) : Cell W := (c.1.map f,c.2.map f)

theorem map_nodes (f : V → W) (c : Cell V) : nodes (mapCell f c) = (nodes c).map f := by
  simp [nodes,mapCell]

theorem map_allNodes (f : V → W) (cells : List (Cell V)) :
    (cells.map (mapCell f)).flatMap nodes = (cells.flatMap nodes).map f := by
  simp only [List.flatMap_map,List.map_flatMap,map_nodes]

theorem map_localEdges (f : V → W) (c : Cell V) : localEdges (mapCell f c) =
    (localEdges c).map (Padding.mapEdge f) := by
  simp only [localEdges,mapCell,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,Padding.mapEdge]

theorem map_edges (f : V → W) (cells : List (Cell V)) : edges (cells.map (mapCell f)) =
    (edges cells).map (Padding.mapEdge f) := by
  simp only [edges,List.flatMap_map,List.map_flatMap,map_localEdges]

theorem nodes_isolate {cells : List (Cell V)} {v : V} (absent : v ∉ cells.flatMap nodes) :
    ∀ w, ¬ Adjacent (edges cells) v w := by
  intro w adj
  apply absent
  rcases adj with left | right
  · obtain ⟨c,seen,member,_⟩ := edge_mem.mp left
    exact List.mem_flatMap.mpr ⟨c,seen,List.mem_append_left _ member⟩
  · obtain ⟨c,seen,_,member⟩ := edge_mem.mp right
    exact List.mem_flatMap.mpr ⟨c,seen,List.mem_append_right _ member⟩

end CanonicalResidual.ConflictTransversal.Squares

#print axioms CanonicalResidual.ConflictTransversal.Squares.sides_exact
