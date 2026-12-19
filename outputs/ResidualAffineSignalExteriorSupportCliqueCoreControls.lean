import ResidualAffineSignalExteriorSupportCliqueCoreNative
import ResidualAffineSignalExteriorSupportCliqueCoreLower
import ResidualAffineSignalExteriorSupportColourFamily

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.Controls

open Cslib Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)
open Triangle (Edges)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 12500
set_option maxHeartbeats 9800000

private def requests : Demands := [[0,1,2],[3,4,5],[0,3,4],[0,3,5],[0,4,5],[1,2,3]]
private def ns : Names := requests.flatten.dedup
private def cross (e : Edge) : Bool := (decide (e.1 < 3) : Bool) != decide (e.2 < 3)
private def crossed : Edges := (pairs ns).filter cross
private def last : Names := [1,2,4]
private def demands (end_ : Bool) : Demands := if end_ then last :: requests else requests
private def source (end_ : Bool) : Source := (frame ns cross,demands end_)
private def raw (end_ : Bool) : CNF Nat :=
  let base := (source false).1 ++ requests.map (List.map fun x => (x,true))
  if end_ then (last.map fun x => (x,true)) :: base else base

theorem one_extra_row : raw true = [(1,true),(2,true),(4,true)] :: raw false := rfl

private theorem atMostOne (u : Nat) : (frame ns cross).eval (fun x => x == u) = true := by
  apply (frame_exact ns cross _).mpr
  rintro ⟨x,y⟩ used _ ⟨hx,hy⟩
  exact (mem_pairs.mp used).2.2.ne ((beq_iff_eq.mp hx).trans (beq_iff_eq.mp hy).symm)

private theorem frame_nodes (end_ : Bool) : viable (source end_) = ns := by
  have alphabet : (demands end_).flatten.dedup = ns := by cases end_ <;> decide +kernel
  unfold viable
  change (demands end_).flatten.dedup.filter (fun x => ProjectedPins.viable (frame ns cross) [(x,true)]) = ns
  rw [alphabet]
  have all (x : Nat) (_ : x ∈ ns) : ProjectedPins.viable (frame ns cross) [(x,true)] = true :=
    (ProjectedPins.viable_exact (frame_width ns cross) _).mpr ⟨(· == x),atMostOne _,by simp⟩
  simpa only [List.filter_true] using List.filter_congr (q := fun _ => true) all

private theorem frame_graph : edges (frame ns cross,ns) = crossed := by
  unfold edges crossed
  apply List.filter_congr
  rintro ⟨x,y⟩ used
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    have seen : (x,y) ∈ edges (frame ns cross,ns) := List.mem_filter.mpr ⟨used,h⟩
    exact (edges_frame.mp seen).2.2.2
  · intro h
    obtain ⟨hx,hy,order⟩ := mem_pairs.mp used
    have seen : (x,y) ∈ edges (frame ns cross,ns) := edges_frame.mpr ⟨hx,hy,order,h⟩
    exact (List.mem_filter.mp seen).2

private theorem ready (end_ : Bool) : fits (source end_).1 = true ∧ TwoSAT.solve (source end_).1 = true ∧ (demands end_).isEmpty = false := by
  have thin := frame_width ns cross
  refine ⟨List.all_eq_true.mpr (fun r used => decide_eq_true (thin r used)),
    (TwoSAT.solve_eq_true_iff (source end_).1).mpr ⟨thin,⟨(· == 0),atMostOne 0⟩⟩,?_⟩
  cases end_ <;> rfl

private theorem recognized (end_ : Bool) : Entry.recognize (raw end_) = some (source end_) := by
  cases end_ <;> decide +kernel

theorem both_old_stall (end_ : Bool) : Entry.solveCNF (raw end_) = none := by
  rw [Entry.solveCNF,recognized,Option.bind_some]
  obtain ⟨fit,root,nonempty⟩ := ready end_
  rw [CliquePeel.solve,ite_eq_left fit,ite_eq_left root]
  simp only [source,nonempty,Bool.false_eq_true,ite_false]
  change CliquePeel.decideGraph ((edges (frame ns cross,viable (source end_)),demands end_),viable (source end_)) = none
  rw [frame_nodes,frame_graph]
  cases end_ <;> decide +kernel

theorem both_core_answers (end_ : Bool) : solveCNF 2 (raw end_) = some (!end_) := by
  rw [solveCNF,recognized,Option.bind_some]
  obtain ⟨fit,root,nonempty⟩ := ready end_
  rw [solve,ite_eq_left fit,ite_eq_left root]
  simp only [source,nonempty,Bool.false_eq_true,ite_false]
  change decideGraph 2 ((edges (frame ns cross,viable (source end_)),demands end_), viable (source end_)) = some (!end_)
  rw [frame_nodes,frame_graph]
  cases end_ <;> decide +kernel

private def railsRequests : Demands := [[0,1],[2,3],[4,5],[6,7]]
private def rails : Graph × Names := ((Lower.links 4,railsRequests),Lower.ports 4)

theorem rails_core_stalls : decideGraph 2 rails = none := by decide +kernel

theorem rails_have_cover : CoverWithin rails.1 rails.2 := by
  refine ⟨[0,2,4,6],?_,by decide,?_,?_⟩
  · intro x used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> decide
  · exact (allClique_exact (Lower.links 4,[0,2,4,6])).mp (by decide +kernel)
  · exact (hitsCheck_exact (railsRequests,[0,2,4,6])).mp (by decide +kernel)

theorem small_witness_survives_large :
    large 2 (Lower.links 4,Lower.ports 4) = true ∧ small 2 ((Lower.links 4,[[0,1]]),Lower.ports 4) = some true := by
  decide +kernel

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.Controls
