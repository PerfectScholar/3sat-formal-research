import ResidualNAEBoundaryObstructions

/-! Expansion forces every indispensable patch of a small boundary to be large. -/
namespace CanonicalResidual.NAE

theorem patch_large_at_small_boundary {edges : Hypergraph} {limit : Nat}
    (size : ThreeUniform edges) (expand : LargeUnions edges limit) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a)
    {boundary side : Finset Nat} {anchor : Nat} (on : anchor ∈ boundary) (small : boundary.card ≤ 3)
    (listed : side ∈ cutBlocks edges boundary) : limit < (patch edges side).card := by
  by_contra tooSmall
  obtain ⟨bits,_,refused,_⟩ := exists_private_boundary_phase bad minimal on listed
  apply refused
  have subset := patch_subset edges side
  have patchExpand : LargeUnions (patch edges side) (patch edges side).card := by
    intro sub contained live bound
    exact expand sub (contained.trans subset) live (bound.trans (Nat.le_of_not_gt tooSmall))
  refine extend_coloring (patch edges side) boundary _ (fun e he => size e (subset he)) patchExpand ?_ (.inl small)
  intro e he pinned
  obtain ⟨_,v,inEdge,inside⟩ := Finset.mem_filter.mp he
  exact False.elim (block_off listed inside (pinned inEdge))

theorem cutBlock_size_at_small_boundary {edges : Hypergraph} {limit : Nat}
    (size : ThreeUniform edges) (expand : LargeUnions edges limit) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) (positive : 0 < limit)
    {boundary side : Finset Nat} {anchor : Nat} (on : anchor ∈ boundary) (small : boundary.card ≤ 3)
    (listed : side ∈ cutBlocks edges boundary) : 2*limit+1 ≤ boundary.card+side.card := by
  have large := patch_large_at_small_boundary size expand bad minimal on small listed
  obtain ⟨sample,inside,count⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt large)
  have vertices : sample.biUnion id ⊆ boundary ∪ side := by
    intro v hv
    obtain ⟨e,he,inEdge⟩ := Finset.mem_biUnion.mp hv
    exact patch_scope listed (inside he) inEdge
  have sampleSize := expand sample (inside.trans (patch_subset edges side))
    (Finset.card_pos.mp (count.symm ▸ positive)) count.le
  rw [count] at sampleSize
  exact sampleSize.trans ((Finset.card_le_card vertices).trans (Finset.card_union_le _ _))

theorem no_balanced_small_boundary_below_expansion_size {edges : Hypergraph} {limit : Nat}
    (size : ThreeUniform edges) (expand : LargeUnions edges limit) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) (positive : 0 < limit)
    {boundary : Finset Nat} {anchor : Nat} (on : anchor ∈ boundary) (small : boundary.card ≤ 3)
    (active : boundary ⊆ CanonicalResidual.vars (colourKey edges))
    (large : 2*boundary.card < (CanonicalResidual.vars (colourKey edges)).card)
    (below : (CanonicalResidual.vars (colourKey edges)).card + boundary.card < 4*limit+2) :
    ¬ BatchSeparators.Balanced (colourKey edges) boundary := by
  intro balanced
  let shadow := BatchSeparators.shadow (colourKey edges) boundary
  have union := Components.blocks_union shadow
  change (cutBlocks edges boundary).biUnion id = CanonicalResidual.vars shadow at union
  have reduced : CanonicalResidual.vars shadow = CanonicalResidual.vars (colourKey edges) \ boundary :=
    BatchSeparators.vars_shadow _ _
  have many : 1 < (cutBlocks edges boundary).card := by
    by_contra atMost
    obtain ⟨v,used,off⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show boundary.card < (CanonicalResidual.vars (colourKey edges)).card by omega)
    have live : v ∈ CanonicalResidual.vars shadow := reduced.symm ▸ Finset.mem_sdiff.mpr ⟨used,off⟩
    have listed : Separator.component shadow ∅ v ∈ cutBlocks edges boundary :=
      Finset.mem_image.mpr ⟨v,live,rfl⟩
    have positive := Finset.card_pos.mpr (show (cutBlocks edges boundary).Nonempty from ⟨_,listed⟩)
    obtain ⟨side,only⟩ := Finset.card_eq_one.mp (show (cutBlocks edges boundary).card = 1 by omega)
    have chosen : side ∈ cutBlocks edges boundary := only.symm ▸ Finset.mem_singleton_self side
    have half := balanced side chosen
    rw [only,reduced] at union
    have same : side = CanonicalResidual.vars (colourKey edges) \ boundary := by simpa using union
    rw [same,Finset.card_sdiff_of_subset active] at half
    omega
  obtain ⟨first,left,second,right,different⟩ := Finset.one_lt_card.mp many
  have separate : Disjoint first second := Components.blocks_disjoint shadow left right different
  have parts : first ∪ second ⊆ CanonicalResidual.vars shadow :=
    Finset.union_subset (Components.block_within left) (Components.block_within right)
  have total := Finset.card_le_card parts
  rw [Finset.card_union_of_disjoint separate,reduced,Finset.card_sdiff_of_subset active] at total
  have firstSize := cutBlock_size_at_small_boundary size expand bad minimal positive on small left
  have secondSize := cutBlock_size_at_small_boundary size expand bad minimal positive on small right
  omega

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.patch_large_at_small_boundary
#print axioms CanonicalResidual.NAE.cutBlock_size_at_small_boundary
#print axioms CanonicalResidual.NAE.no_balanced_small_boundary_below_expansion_size
