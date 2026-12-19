import ResidualNAEInterfaceEntry

/-! Exact gluing on the components of the support projection of a NAE encoding. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

noncomputable abbrev colourKey (edges : Hypergraph) : CanonicalResidual.Key :=
  CanonicalResidual.encode (encode edges)

noncomputable def cutBlocks (edges : Hypergraph) (boundary : Finset Nat) : Finset (Finset Nat) :=
  Components.blocks (BatchSeparators.shadow (colourKey edges) boundary)

def patch (edges : Hypergraph) (side : Finset Nat) : Hypergraph :=
  edges.filter fun e => ∃ v ∈ e, v ∈ side

def boundaryEdges (edges : Hypergraph) (boundary : Finset Nat) : Hypergraph :=
  edges.filter fun e => e ⊆ boundary

def BoundaryModel (edges : Hypergraph) (boundary : Finset Nat) (a : Nat → Bool) : Prop :=
  ∃ w, Agrees boundary a w ∧ Coloring edges w

theorem member_colourKey {edges : Hypergraph} {e : Finset Nat} (he : e ∈ edges) (sign : Bool) :
    (row e sign).toFinset ∈ colourKey edges := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨row e sign,List.mem_toFinset.mpr (mem_encode.mpr ⟨e,he,sign,rfl⟩),rfl⟩,?_⟩
  rintro ⟨⟨v,b⟩,first,other⟩
  have same := (mem_row.mp (List.mem_toFinset.mp first)).2
  have flip := (mem_row.mp (List.mem_toFinset.mp other)).2
  cases b <;> cases sign <;> contradiction

theorem vars_colourKey (edges : Hypergraph) : CanonicalResidual.vars (colourKey edges) = edges.biUnion id := by
  ext v
  constructor
  · intro h
    obtain ⟨key,seen,b,lit⟩ := CanonicalResidual.mem_vars.mp h
    obtain ⟨r,used,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp seen).1
    obtain ⟨e,he,sign,rfl⟩ := mem_encode.mp (List.mem_toFinset.mp used)
    exact Finset.mem_biUnion.mpr ⟨e,he,(mem_row.mp (List.mem_toFinset.mp lit)).1⟩
  · intro h
    obtain ⟨e,he,inEdge⟩ := Finset.mem_biUnion.mp h
    exact CanonicalResidual.mem_vars.mpr ⟨_,member_colourKey he true,true,
      List.mem_toFinset.mpr (mem_row.mpr ⟨inEdge,rfl⟩)⟩

theorem patch_subset (edges : Hypergraph) (side : Finset Nat) : patch edges side ⊆ edges :=
  Finset.filter_subset ..

theorem block_off {edges : Hypergraph} {boundary side : Finset Nat}
    (listed : side ∈ cutBlocks edges boundary) {v : Nat} (present : v ∈ side) :
    v ∉ boundary :=
  (Finset.mem_sdiff.mp (BatchSeparators.vars_shadow _ _ ▸ Components.block_within listed present)).2

theorem patch_scope {edges : Hypergraph} {boundary side : Finset Nat}
    (listed : side ∈ cutBlocks edges boundary) {e : Finset Nat} (he : e ∈ patch edges side) :
    e ⊆ boundary ∪ side := by
  obtain ⟨fromEdges,p,hp,inSide⟩ := Finset.mem_filter.mp he
  let reduced := (row e true).toFinset.filter fun l => l.1 ∉ boundary
  have inShadow : reduced ∈ BatchSeparators.shadow (colourKey edges) boundary :=
    Finset.mem_image.mpr ⟨_,member_colourKey fromEdges true,rfl⟩
  have pUsed : (p,true) ∈ reduced := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (mem_row.mpr ⟨hp,rfl⟩),block_off listed inSide⟩
  have attached : reduced ∈ Components.part (BatchSeparators.shadow (colourKey edges) boundary) side :=
    CanonicalResidual.mem_touched.mpr ⟨inShadow,(p,true),pUsed,inSide⟩
  intro v hv
  by_cases on : v ∈ boundary
  · exact Finset.mem_union_left _ on
  · apply Finset.mem_union_right
    rw [← Components.vars_part listed]
    exact CanonicalResidual.mem_vars.mpr ⟨reduced,attached,true,
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_row.mpr ⟨hv,rfl⟩),on⟩⟩

theorem patches_cover_of_not_subset {edges : Hypergraph} {boundary e : Finset Nat}
    (he : e ∈ edges) (outside : ¬ e ⊆ boundary) :
    ∃ side ∈ cutBlocks edges boundary, e ∈ patch edges side := by
  have escapes : ∃ v ∈ e, v ∉ boundary := by
    by_contra no
    exact outside (fun v hv => by by_contra h; exact no ⟨v,hv,h⟩)
  obtain ⟨v,heV,off⟩ := escapes
  have live : v ∈ CanonicalResidual.vars (colourKey edges) := by
    rw [vars_colourKey]
    exact Finset.mem_biUnion.mpr ⟨e,he,heV⟩
  have inShadow : v ∈ CanonicalResidual.vars (BatchSeparators.shadow (colourKey edges) boundary) := by
    rw [BatchSeparators.vars_shadow]
    exact Finset.mem_sdiff.mpr ⟨live,off⟩
  have inBlock : v ∈ (cutBlocks edges boundary).biUnion id := by
    unfold cutBlocks
    rw [Components.blocks_union]
    exact inShadow
  obtain ⟨side,listed,inside⟩ := Finset.mem_biUnion.mp inBlock
  exact ⟨side,listed,Finset.mem_filter.mpr ⟨he,v,heV,inside⟩⟩

theorem patches_cover {edges : Hypergraph} (size : ThreeUniform edges) {boundary : Finset Nat}
    (small : boundary.card ≤ 2) (e : Finset Nat) (he : e ∈ edges) :
    ∃ side ∈ cutBlocks edges boundary, e ∈ patch edges side := by
  apply patches_cover_of_not_subset he
  intro contained
  have bound := Finset.card_le_card contained
  rw [size e he] at bound
  omega

theorem patch_nonempty {edges : Hypergraph} {boundary side : Finset Nat}
    (listed : side ∈ cutBlocks edges boundary) : (patch edges side).Nonempty := by
  obtain ⟨v,hv⟩ := Components.block_nonempty listed
  have live := Components.block_within listed hv
  rw [BatchSeparators.vars_shadow,vars_colourKey] at live
  obtain ⟨e,he,within⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp live).1
  exact ⟨e,Finset.mem_filter.mpr ⟨he,v,within,hv⟩⟩

theorem patches_disjoint {edges : Hypergraph} {boundary first second : Finset Nat}
    (hFirst : first ∈ cutBlocks edges boundary) (hSecond : second ∈ cutBlocks edges boundary)
    (apart : first ≠ second) : Disjoint (patch edges first) (patch edges second) := by
  apply Finset.disjoint_left.mpr
  intro e onFirst onSecond
  obtain ⟨_,v,hv,inside⟩ := Finset.mem_filter.mp onFirst
  have scope := Finset.mem_union.mp (patch_scope hSecond onSecond hv)
  have also := scope.resolve_left (block_off hFirst inside)
  exact Finset.disjoint_left.mp
    (Components.blocks_disjoint (BatchSeparators.shadow (colourKey edges) boundary) hFirst hSecond apart)
    inside also

theorem patch_colourable {edges : Hypergraph} {boundary first second : Finset Nat}
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a)
    (left : first ∈ cutBlocks edges boundary) (right : second ∈ cutBlocks edges boundary)
    (apart : first ≠ second) : ∃ a, Coloring (patch edges first) a := by
  obtain ⟨missing,present⟩ := patch_nonempty right
  have missingFirst : missing ∉ patch edges first := fun h =>
    Finset.disjoint_left.mp (patches_disjoint left right apart) h present
  obtain ⟨a,model⟩ := minimal missing (patch_subset _ _ present)
  exact ⟨a,fun e he => model e (Finset.mem_erase.mpr
    ⟨fun eq => missingFirst (eq ▸ he),patch_subset _ _ he⟩)⟩

theorem complement_colouring {edges : Hypergraph} {a : Nat → Bool} (h : Coloring edges a) :
    Coloring edges (fun v => !a v) := by
  intro e he
  obtain ⟨x,hx,y,hy,pos,neg⟩ := h e he
  exact ⟨y,hy,x,hx,by simp [neg],by simp [pos]⟩

theorem boundary_glue_with_internal (edges : Hypergraph) (boundary : Finset Nat) (a : Nat → Bool) :
    BoundaryModel edges boundary a ↔
      Coloring (boundaryEdges edges boundary) a ∧
        ∀ side ∈ cutBlocks edges boundary, BoundaryModel (patch edges side) boundary a := by
  classical
  constructor
  · rintro ⟨w,agrees,model⟩
    refine ⟨?_,fun side _ => ⟨w,agrees,fun e he => model e (patch_subset _ _ he)⟩⟩
    intro e he
    obtain ⟨original,inside⟩ := Finset.mem_filter.mp he
    exact mixed_transfer (model e original) (fun v hv => (agrees v (inside hv)).symm)
  · rintro ⟨inside,models⟩
    let projected := BatchSeparators.shadow (colourKey edges) boundary
    let choose (s : Finset Nat) : Nat → Bool :=
      if h : s ∈ cutBlocks edges boundary then Classical.choose (models s h) else a
    have selected (s : Finset Nat) (h : s ∈ cutBlocks edges boundary) :
        Agrees boundary a (choose s) ∧ Coloring (patch edges s) (choose s) := by
      simpa only [choose,dite_eq_left h] using Classical.choose_spec (models s h)
    let w (v : Nat) := if v ∈ boundary then a v else choose (Separator.component projected ∅ v) v
    refine ⟨w,fun v hv => by simp [w,hv],?_⟩
    intro e he
    by_cases contained : e ⊆ boundary
    · exact mixed_transfer (inside e (Finset.mem_filter.mpr ⟨he,contained⟩))
        (fun v hv => by simp [w,contained hv])
    obtain ⟨s,listed,inPatch⟩ := patches_cover_of_not_subset he contained
    apply mixed_transfer ((selected s listed).2 e inPatch)
    intro v hv
    rcases Finset.mem_union.mp (patch_scope listed inPatch hv) with on | off
    · simp [w,on,(selected s listed).1 v on]
    · have other := block_off listed off
      obtain ⟨u,uLive,same⟩ := Finset.mem_image.mp listed
      have vLive := Components.block_within listed off
      have component : Separator.component projected ∅ v = s := by
        rw [← same]
        exact Components.component_eq vLive uLive (Separator.component_seed projected ∅ v) (same.symm ▸ off)
      simp [w,other,component]

theorem boundary_glue {edges : Hypergraph} (size : ThreeUniform edges) {boundary : Finset Nat}
    (small : boundary.card ≤ 2) (a : Nat → Bool) :
    BoundaryModel edges boundary a ↔
      ∀ side ∈ cutBlocks edges boundary, BoundaryModel (patch edges side) boundary a := by
  rw [boundary_glue_with_internal]
  have valid : Coloring (boundaryEdges edges boundary) a := by
    intro e he
    obtain ⟨present,contained⟩ := Finset.mem_filter.mp he
    have bound := Finset.card_le_card contained
    rw [size e present] at bound
    omega
  simp only [valid,true_and]

theorem residual_iff_boundary (edges : Hypergraph) (boundary bits : Finset Nat) :
    CanonicalResidual.Sat (BatchSeparators.residual (colourKey edges) boundary bits) ↔
      BoundaryModel edges boundary (fun v => decide (v ∈ bits)) := by
  let plan := BatchSeparators.plan boundary bits
  have consistent := BatchSeparators.plan_consistent boundary bits
  have hasPlan (v : Nat) (on : v ∈ boundary) : (v, decide (v ∈ bits)) ∈ plan :=
    Finset.mem_image.mpr ⟨v,on,rfl⟩
  constructor
  · rintro ⟨a,model⟩
    let w := Obligation.overwrite plan a
    have holds := (Phase.holds_restrictPlan (colourKey edges) plan a consistent).mp model
    exact ⟨w,fun v hv => Obligation.overwrite_lit consistent (hasPlan v hv) a,
      eval_encode.mp ((CanonicalResidual.holds_encode _ _).mp holds)⟩
  · rintro ⟨a,agree,model⟩
    have fixed : Obligation.overwrite plan a = a := by
      funext v
      by_cases on : v ∈ boundary
      · exact (Obligation.overwrite_lit consistent (hasPlan v on) a).trans (agree v on).symm
      · simp [Obligation.overwrite,plan,BatchSeparators.names_plan,on]
    have holds := (CanonicalResidual.holds_encode _ _).mpr (eval_encode.mpr model)
    exact ⟨a,(Phase.holds_restrictPlan (colourKey edges) plan a consistent).mpr (fixed.symm ▸ holds)⟩

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.patches_disjoint
#print axioms CanonicalResidual.NAE.boundary_glue
#print axioms CanonicalResidual.NAE.boundary_glue_with_internal
#print axioms CanonicalResidual.NAE.residual_iff_boundary
