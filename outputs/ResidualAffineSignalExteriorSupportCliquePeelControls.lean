import ResidualAffineSignalExteriorSupportCliquePeelEntry
import ResidualAffineSignalExteriorSupportColourFamily

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Controls

open Cslib Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)
open Triangle (Edges Positive)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (adjacent)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 11500
set_option maxHeartbeats 8300000

private def requests : Demands := [[0,1,2],[3,4,5]]
private def vertices : Names := requests.flatten.dedup
private def allowed (linked : Bool) (e : Edge) : Bool :=
  ((decide (e.1 < 3) : Bool) == decide (e.2 < 3)) || (linked && e == (0,3))

private def source (linked : Bool) : Source := (frame vertices (allowed linked),requests)
private def raw (linked : Bool) : CNF Nat := (source linked).1 ++ requests.map (List.map fun x => (x,true))

private theorem atMostOne (test : Edge → Bool) (u : Nat) :
    (frame vertices test).eval (fun x => x == u) = true := by
  apply (frame_exact vertices test _).mpr
  rintro ⟨x,y⟩ used _ ⟨hx,hy⟩
  exact (mem_pairs.mp used).2.2.ne ((beq_iff_eq.mp hx).trans (beq_iff_eq.mp hy).symm)

private theorem viable_source (linked : Bool) : viable (source linked) = vertices := by
  unfold viable
  change vertices.filter (fun x => ProjectedPins.viable (frame vertices (allowed linked)) [(x,true)]) = vertices
  have all (x : Nat) (_ : x ∈ vertices) : ProjectedPins.viable (frame vertices (allowed linked)) [(x,true)] = true :=
    (ProjectedPins.viable_exact (frame_width vertices (allowed linked)) _).mpr ⟨(· == x),atMostOne _ _,by simp⟩
  simpa only [List.filter_true] using List.filter_congr (q := fun _ => true) all

private theorem graph_source (linked : Bool) :
    edges ((source linked).1,vertices) = (pairs vertices).filter (allowed linked) := by
  unfold edges
  apply List.filter_congr
  rintro ⟨x,y⟩ used
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    have seen : (x,y) ∈ edges ((source linked).1,vertices) := List.mem_filter.mpr ⟨used,h⟩
    exact (edges_frame.mp seen).2.2.2
  · intro h
    obtain ⟨hx,hy,order⟩ := mem_pairs.mp used
    have seen : (x,y) ∈ edges ((source linked).1,vertices) := edges_frame.mpr ⟨hx,hy,order,h⟩
    exact (List.mem_filter.mp seen).2

private theorem source_answer (linked : Bool) : solve (source linked) = some linked := by
  have thin := frame_width vertices (allowed linked)
  have fit : fits (source linked).1 = true := List.all_eq_true.mpr fun r used => decide_eq_true (thin r used)
  have root : TwoSAT.solve (source linked).1 = true :=
    (TwoSAT.solve_eq_true_iff (source linked).1).mpr ⟨thin,⟨(· == 0),atMostOne _ _⟩⟩
  rw [solve,ite_eq_left fit,ite_eq_left root]
  change decideWith (source linked,viable (source linked)) = some linked
  rw [viable_source]
  change decideGraph ((edges ((source linked).1,vertices),requests),vertices) = some linked
  rw [graph_source]
  cases linked <;> decide +kernel

theorem each_local_row_realizable (linked : Bool) {row : Names} (used : row ∈ requests) :
    realizes ((source linked).1,[row]) := by
  simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact ⟨(· == 0),atMostOne _ _,fun ns seen => (List.mem_singleton.mp seen).symm ▸ ⟨0,by decide,by decide⟩⟩
  · exact ⟨(· == 3),atMostOne _ _,fun ns seen => (List.mem_singleton.mp seen).symm ▸ ⟨3,by decide,by decide⟩⟩

theorem opposite_joint_answers : Entry.solveCNF (raw false) = some false ∧ Entry.solveCNF (raw true) = some true := by
  change ((Entry.recognize (raw false)).bind solve = some false) ∧ ((Entry.recognize (raw true)).bind solve = some true)
  have first : Entry.recognize (raw false) = some (source false) := by decide +kernel
  have second : Entry.recognize (raw true) = some (source true) := by decide +kernel
  exact ⟨by rw [first,Option.bind_some,source_answer],by rw [second,Option.bind_some,source_answer]⟩

theorem cycle_uses_both_offers :
    options (([(0,1),(0,3),(1,2),(2,3)],[0,1,2,3]),0) = some [[0,3],[0,1]] := by decide +kernel

private def crossed : Graph :=
  ((pairs vertices).filter fun e => (decide (e.1 < 3) : Bool) != decide (e.2 < 3),requests)

theorem crossing_stalls : decideGraph (crossed,vertices) = none := by decide +kernel

theorem crossing_has_cover : CoverWithin crossed vertices := by
  refine ⟨[0,3],?_,by decide,?_,?_⟩
  · intro x used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> decide
  · intro x hx y hy ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    all_goals first | exact (ne rfl).elim | decide +kernel
  · intro row used
    simp only [crossed,requests,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨3,by decide,by decide⟩

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Controls
