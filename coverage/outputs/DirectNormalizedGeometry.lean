
import DirectCoverageRunner

namespace CanonicalResidual.Coverage.DirectRecognition

open Cslib.Logic.PL ConflictTransversal ConflictTransversal.ClassRelaxation
open SemanticSupport ProjectionWidth

private def activeRows (f : CNF Nat) : CNF Nat :=
  let ctx := ChoiceLearning.context f
  PinnedChoices.trim ctx.1 [] ctx.2

theorem direct_partition (f : CNF Nat) : (directGraph f).1.flatten.Nodup :=
  blocks_partition (activeRows f)

theorem direct_endpoints (f : CNF Nat) :
    ∀ e ∈ (directGraph f).2, e.1 ∈ (directGraph f).1.flatten ∧ e.2 ∈ (directGraph f).1.flatten := by
  intro e edges
  let ctx := ChoiceLearning.context f
  have hit : (e.1,e.2) ∈ (graphWith ctx.1 (activeRows f)).2 := edges
  obtain ⟨l,m,hl,hm,_,_⟩ := graph_edge_iff.mp hit
  exact ⟨site_in_blocks (site_iff.mpr hl),site_in_blocks (site_iff.mpr hm)⟩

theorem direct_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ B ∈ (directGraph f).1, B.length ≤ 3 := by
  intro B h
  have listed : B ∈ blocks (activeRows f) := h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp listed
  have live : d.1 ∈ activeRows f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hd)
  change d.1 ∈ (ChoicePath.remaining f).map _ at live
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp live
  have len : d.1.length ≤ r.length := eq ▸ List.length_filter_le _ _
  have original : r ∈ f := (List.mem_filter.mp hr).1
  have total := len.trans (width r original)
  simpa [block] using total

theorem fixed_direct_shape {f : CNF Nat} (h : ChoiceLearning.Fixed 1 f) :
    (∃ ls : Labels, Shape (directGraph f,ls)) ↔
      TwoNeighbors (directGraph f) ∧ SmallComponents (directGraph f) := by
  rw [DirectShape.shape_iff]
  exact ⟨fun ⟨b,c⟩ => ⟨b.degree,c⟩,fun ⟨degree,small⟩ =>
    ⟨⟨direct_width h.1,direct_partition f,direct_endpoints f,degree⟩,small⟩⟩

/-- Row width, slot uniqueness and endpoint ownership are automatic on the
actual #366 output. Thus only the two conflict-geometry tests can reject it. -/
theorem normalized_direct_declines (f : CNF Nat) :
    let g := directGraph (ChoiceLearning.prepareThree 1 f)
    recognize g = none ↔ ¬ (TwoNeighbors g ∧ SmallComponents g) := by
  dsimp only
  rw [none_iff,fixed_direct_shape (ChoiceLearning.prepareThree_fixed 1 f)]

end CanonicalResidual.Coverage.DirectRecognition

#print axioms CanonicalResidual.Coverage.DirectRecognition.normalized_direct_declines

