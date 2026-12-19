import ResidualTransversalSquareShape

/-! Each private padding gadget introduces three additional square cells. -/
namespace CanonicalResidual.ConflictTransversal.Squares

open CanonicalResidual.ConflictTransversal

private def paddingCells : List (Cell Nat) := [([12,1],[2,3]),([4,5],[6,7]),([8,9],[10,11])]

private theorem paddingCells_edges : edges paddingCells = Padding.movedEdges := by decide

private theorem paddingCells_nodes : (paddingCells.flatMap nodes).Nodup := by decide

private theorem paddingCells_width : ∀ c ∈ paddingCells, c.1.length = 2 ∧ c.2.length = 2 := by decide

private theorem paddingCells_covered : ∀ e ∈ Padding.movedEdges,
    (e.1 = 12 ∨ e.1 ∈ fourBlocks.flatten) ∧
    (e.2 = 12 ∨ e.2 ∈ fourBlocks.flatten) := by decide

private def installed (g : Instance V) : List (Cell (Padding.Lift V)) :=
  (Padding.keys g).flatMap (fun key => paddingCells.map (mapCell (Padding.label key)))

private theorem installed_nodes (g : Instance V) : (installed g).flatMap nodes =
    (Padding.keys g).flatMap (fun key => (paddingCells.flatMap nodes).map (Padding.label key)) := by
  rw [installed,List.flatMap_assoc]
  exact List.flatMap_congr (fun key _ => map_allNodes _ _)

private theorem installed_edges (g : Instance V) : edges (installed g) =
    (Padding.keys g).flatMap (Padding.gadgetEdgesWith Padding.movedEdges) := by
  rw [edges,installed,List.flatMap_assoc]
  apply List.flatMap_congr
  intro k _
  change edges (paddingCells.map (mapCell (Padding.label k))) = _
  rw [map_edges,paddingCells_edges]
  rfl

theorem pad_squares (g : Instance V) (square : SquareComponents g) : SquareComponents (Padding.padWith Padding.movedEdges g) := by
  obtain ⟨old,unique,width,conflicts⟩ := square
  refine ⟨old.map (mapCell Sum.inl) ++ installed g,?_,?_,?_⟩
  · rw [List.flatMap_append,map_allNodes,installed_nodes]
    apply List.nodup_append.mpr
    refine ⟨unique.map Sum.inl_injective,?_,?_⟩
    · apply List.nodup_flatMap.mpr
      constructor
      · intro k _
        exact paddingCells_nodes.map (fun _ _ same => congrArg Prod.snd (Sum.inr.inj same))
      · apply (Padding.padding_keys_nodup g).imp
        intro k j different
        change List.Disjoint ((paddingCells.flatMap nodes).map (Padding.label (V := V) k))
          ((paddingCells.flatMap nodes).map (Padding.label j))
        rw [List.disjoint_left]
        intro v left right
        obtain ⟨n,_,rfl⟩ := List.mem_map.mp left
        obtain ⟨m,_,eq⟩ := List.mem_map.mp right
        exact different (congrArg Prod.fst (Sum.inr.inj eq)).symm
    · intro v before w added same
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp before
      obtain ⟨k,_,inK⟩ := List.mem_flatMap.mp added
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp inK
      cases same
  · intro c used
    rcases List.mem_append.mp used with prev | extra
    · obtain ⟨p,inOld,rfl⟩ := List.mem_map.mp prev
      simpa [mapCell] using width p inOld
    · obtain ⟨key,_,inK⟩ := List.mem_flatMap.mp extra
      obtain ⟨p,inPadding,rfl⟩ := List.mem_map.mp inK
      simpa [mapCell] using paddingCells_width p inPadding
  · have joined : edges (old.map (mapCell (Sum.inl : V → Padding.Lift V)) ++ installed g) =
        edges (old.map (mapCell Sum.inl)) ++ edges (installed g) := List.flatMap_append
    rw [joined,map_edges,installed_edges,← conflicts]
    rfl

def ExactSquares (g : Instance V) : Prop :=
  (∀ B ∈ g.1, B.length = 3) ∧ g.1.flatten.Nodup ∧
    (∀ e ∈ g.2, e.1 ∈ g.1.flatten ∧ e.2 ∈ g.1.flatten) ∧ SquareComponents g

theorem pad_exactSquares (g : Instance V) (width : ∀ B ∈ g.1, 0 < B.length ∧ B.length ≤ 3)
    (partition : g.1.flatten.Nodup)
    (endpoints : ∀ e ∈ g.2, e.1 ∈ g.1.flatten ∧ e.2 ∈ g.1.flatten) (square : SquareComponents g) :
    ExactSquares (Padding.padWith Padding.movedEdges g) :=
  ⟨Padding.pad_width g (fun B h => (width B h).1) (fun B h => (width B h).2),
    Padding.pad_partition g partition,Padding.padWith_endpoints g _ endpoints paddingCells_covered,pad_squares g square⟩

end CanonicalResidual.ConflictTransversal.Squares

#print axioms CanonicalResidual.ConflictTransversal.Squares.pad_exactSquares
