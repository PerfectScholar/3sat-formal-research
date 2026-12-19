import ResidualNAESeparatorPhases
import ResidualBoundaryRows

/-! Minimality gives each shadow component a distinct private boundary assignment. -/
namespace CanonicalResidual.NAE

def legalPhases (edges : Hypergraph) (boundary : Finset Nat) (anchor : Nat) : Finset (Finset Nat) :=
  (anchored boundary anchor).filter fun bits =>
    ∀ e ∈ boundaryEdges edges boundary, (e ∩ bits).Nonempty ∧ (e \ bits).Nonempty

private theorem colourKey_origin {edges : Hypergraph} {r : CanonicalResidual.Row}
    (present : r ∈ colourKey edges) : ∃ e ∈ edges, ∃ sign, (row e sign).toFinset = r := by
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp present).1
  obtain ⟨e,he,sign,rfl⟩ := mem_encode.mp (List.mem_toFinset.mp hc)
  exact ⟨e,he,sign,rfl⟩

theorem boundaryRows_colourKey (edges : Hypergraph) (boundary : Finset Nat) :
    BatchSeparators.boundaryRows (colourKey edges) boundary = colourKey (boundaryEdges edges boundary) := by
  ext r
  constructor
  · intro present
    obtain ⟨original,inside⟩ := Finset.mem_filter.mp present
    obtain ⟨e,he,sign,rfl⟩ := colourKey_origin original
    exact member_colourKey (Finset.mem_filter.mpr ⟨he,fun v hv => inside (v,sign)
      (List.mem_toFinset.mpr (mem_row.mpr ⟨hv,rfl⟩))⟩) sign
  · intro present
    obtain ⟨e,he,sign,rfl⟩ := colourKey_origin present
    obtain ⟨original,inside⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨member_colourKey original sign,fun l hl =>
      inside ((mem_row.mp (List.mem_toFinset.mp hl)).1)⟩

theorem mem_legalPhases {edges : Hypergraph} {boundary bits : Finset Nat} {anchor : Nat} :
    bits ∈ legalPhases edges boundary anchor ↔ bits ∈ anchored boundary anchor ∧
      Coloring (boundaryEdges edges boundary) (fun v => decide (v ∈ bits)) := by
  rw [legalPhases,Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro valid e he
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := valid e he
    obtain ⟨xe,xb⟩ := Finset.mem_inter.mp hx
    obtain ⟨ye,yb⟩ := Finset.mem_sdiff.mp hy
    exact ⟨x,xe,y,ye,by simp [xb],by simp [yb]⟩
  · intro valid e he
    obtain ⟨x,xe,y,ye,xb,yb⟩ := valid e he
    exact ⟨⟨x,Finset.mem_inter.mpr ⟨xe,of_decide_eq_true xb⟩⟩,
      ⟨y,Finset.mem_sdiff.mpr ⟨ye,of_decide_eq_false yb⟩⟩⟩

theorem sat_iff_legalPhases (edges : Hypergraph) {boundary : Finset Nat} {anchor : Nat}
    (on : anchor ∈ boundary) : CanonicalResidual.Sat (colourKey edges) ↔
      ∃ bits ∈ legalPhases edges boundary anchor,
        CanonicalResidual.Sat (BatchSeparators.residual (colourKey edges) boundary bits) := by
  rw [sat_iff_anchored edges on]
  constructor
  · rintro ⟨bits,listed,sat⟩
    have model := (residual_iff_boundary edges boundary bits).mp sat
    have legal := ((boundary_glue_with_internal edges boundary _).mp model).1
    exact ⟨bits,mem_legalPhases.mpr ⟨listed,legal⟩,sat⟩
  · rintro ⟨bits,listed,sat⟩
    exact ⟨bits,(mem_legalPhases.mp listed).1,sat⟩

theorem mem_legalPhases_iff_no_empty {edges : Hypergraph} {boundary bits : Finset Nat} {anchor : Nat} :
    bits ∈ legalPhases edges boundary anchor ↔ bits ∈ anchored boundary anchor ∧
      (∅ : CanonicalResidual.Row) ∉ BatchSeparators.residual (colourKey edges) boundary bits := by
  rw [mem_legalPhases,BatchSeparators.no_empty_residual_iff,boundaryRows_colourKey]
  exact and_congr_right fun _ =>
    (CanonicalResidual.holds_encode _ _).trans eval_encode |>.symm

theorem exists_private_boundary_phase {edges : Hypergraph} (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a)
    {boundary side : Finset Nat} {anchor : Nat} (on : anchor ∈ boundary)
    (listed : side ∈ cutBlocks edges boundary) :
    ∃ bits ∈ legalPhases edges boundary anchor,
      (¬ BoundaryModel (patch edges side) boundary (fun v => decide (v ∈ bits))) ∧
        ∀ other ∈ cutBlocks edges boundary, other ≠ side →
          BoundaryModel (patch edges other) boundary (fun v => decide (v ∈ bits)) := by
  obtain ⟨e,inPatch⟩ := patch_nonempty listed
  obtain ⟨a,kept⟩ := minimal e (patch_subset _ _ inPatch)
  have normalized : ∃ w, w anchor = true ∧ Coloring (edges.erase e) w := by
    cases bit : a anchor
    · exact ⟨fun v => !a v,by simp [bit],complement_colouring kept⟩
    · exact ⟨a,bit,kept⟩
  obtain ⟨w,selected,model⟩ := normalized
  let bits := boundary.filter fun v => w v = true
  have agrees : Agrees boundary (fun v => decide (v ∈ bits)) w := by
    intro v hv
    cases bit : w v <;> simp [bits,hv,bit]
  have valid : Coloring (boundaryEdges edges boundary) (fun v => decide (v ∈ bits)) := by
    intro q hq
    obtain ⟨original,contained⟩ := Finset.mem_filter.mp hq
    have different : q ≠ e := by
      intro same
      subst q
      obtain ⟨_,v,inEdge,inside⟩ := Finset.mem_filter.mp inPatch
      exact block_off listed inside (contained inEdge)
    exact mixed_transfer (model q (Finset.mem_erase.mpr ⟨different,original⟩))
      (fun v hv => (agrees v (contained hv)).symm)
  have others (other : Finset Nat) (present : other ∈ cutBlocks edges boundary) (different : other ≠ side) :
      BoundaryModel (patch edges other) boundary (fun v => decide (v ∈ bits)) := by
    refine ⟨w,agrees,fun q hq => model q (Finset.mem_erase.mpr ⟨?_,patch_subset _ _ hq⟩)⟩
    intro same
    exact Finset.disjoint_left.mp (patches_disjoint present listed different) (same ▸ hq) inPatch
  refine ⟨bits,mem_legalPhases.mpr ⟨(mem_anchored on).mpr ⟨Finset.filter_subset _ _,?_⟩,valid⟩,?_,others⟩
  · exact Finset.mem_filter.mpr ⟨on,selected⟩
  · intro allowed
    apply bad
    have every (other : Finset Nat) (present : other ∈ cutBlocks edges boundary) :
        BoundaryModel (patch edges other) boundary (fun v => decide (v ∈ bits)) := by
      by_cases same : other = side
      · simpa only [same] using allowed
      · exact others other present same
    obtain ⟨global,_,colour⟩ := (boundary_glue_with_internal edges boundary _).mpr ⟨valid,every⟩
    exact ⟨global,colour⟩

theorem cutBlocks_card_le_legalPhases {edges : Hypergraph} (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a)
    {boundary : Finset Nat} {anchor : Nat} (on : anchor ∈ boundary) :
    (cutBlocks edges boundary).card ≤ (legalPhases edges boundary anchor).card := by
  classical
  choose phase good denied others using (fun side (hs : side ∈ cutBlocks edges boundary) =>
    exists_private_boundary_phase bad minimal on hs)
  let pick (side : Finset Nat) := if hs : side ∈ cutBlocks edges boundary then phase side hs else ∅
  have injective : Set.InjOn pick (↑(cutBlocks edges boundary) : Set (Finset Nat)) := by
    intro first hFirst second hSecond equal
    change first ∈ cutBlocks edges boundary at hFirst
    change second ∈ cutBlocks edges boundary at hSecond
    change (if hs : first ∈ cutBlocks edges boundary then phase first hs else ∅) =
      (if hs : second ∈ cutBlocks edges boundary then phase second hs else ∅) at equal
    simp only [dite_eq_left hFirst,dite_eq_left hSecond] at equal
    by_contra apart
    apply denied first hFirst
    rw [equal]
    exact others second hSecond first hFirst apart
  rw [← Finset.card_image_of_injOn injective]
  apply Finset.card_le_card
  intro bits hBits
  obtain ⟨side,listed,rfl⟩ := Finset.mem_image.mp hBits
  simpa only [pick,dite_eq_left listed] using good side listed

theorem legalPhases_card_le_power {edges : Hypergraph} {boundary : Finset Nat}
    {anchor : Nat} (on : anchor ∈ boundary) :
    (legalPhases edges boundary anchor).card ≤ 2^(boundary.card-1) := by
  rw [← anchored_card on]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem legalPhases_three_of_edge {edges : Hypergraph} (uniform : ThreeUniform edges)
    {boundary : Finset Nat} (size : boundary.card = 3) (present : boundary ∈ edges)
    {anchor : Nat} (on : anchor ∈ boundary) : (legalPhases edges boundary anchor).card = 3 := by
  have only : boundaryEdges edges boundary = {boundary} := by
    ext e
    simp only [boundaryEdges,Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun ⟨inEdges,sub⟩ => Finset.eq_of_subset_of_card_le sub (by rw [uniform e inEdges,size]),
      fun same => same.symm ▸ ⟨present,fun _ h => h⟩⟩
  have erase : legalPhases edges boundary anchor = (anchored boundary anchor).erase boundary := by
    ext bits
    rw [legalPhases,Finset.mem_filter,Finset.mem_erase,only,
      @and_comm (bits ≠ boundary) (bits ∈ anchored boundary anchor)]
    apply and_congr_right
    intro anchoredBits
    obtain ⟨subset,selected⟩ := (mem_anchored on).mp anchoredBits
    simp only [Finset.mem_singleton,forall_eq]
    constructor
    · rintro ⟨_,⟨v,hv⟩⟩ rfl
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hv).1
    · intro different
      refine ⟨⟨anchor,Finset.mem_inter.mpr ⟨on,selected⟩⟩,?_⟩
      by_contra empty
      apply different
      apply Finset.Subset.antisymm subset
      intro v hv
      by_contra off
      exact empty ⟨v,Finset.mem_sdiff.mpr ⟨hv,off⟩⟩
  have full : boundary ∈ anchored boundary anchor := (mem_anchored on).mpr ⟨fun _ h => h,on⟩
  rw [erase,Finset.card_erase_of_mem full,anchored_card on,size]
  decide

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.exists_private_boundary_phase
#print axioms CanonicalResidual.NAE.cutBlocks_card_le_legalPhases
#print axioms CanonicalResidual.NAE.legalPhases_three_of_edge
#print axioms CanonicalResidual.NAE.sat_iff_legalPhases
#print axioms CanonicalResidual.NAE.mem_legalPhases_iff_no_empty
