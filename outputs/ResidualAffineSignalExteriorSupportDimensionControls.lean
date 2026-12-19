import ResidualAffineSignalExteriorSupportDimensionRun

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Dimension.Controls

open Cslib Cslib.Logic.PL PhaseJoin
open TwoTerminal (Names)
open Triangle (Edges ContainsTriangle)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 11000
set_option maxHeartbeats 7000000

def pentagon : Edges := [(0,1),(0,4),(1,2),(2,3),(3,4)]
def chord : Edges := [(0,1),(0,2),(0,4),(1,2),(2,3),(3,4)]
private def ns : Names := List.range 5
private def wiring (es : Edges) : Wires.Source := (frame ns es.contains,ns.map fun x => (x+5,x))

private theorem boundary_wiring (es : Edges) : Wires.boundary (wiring es) = ns := by
  simp [wiring,Wires.boundary,List.map_map,Function.comp_def,ns,List.dedup_eq_self,List.nodup_range]

private theorem ready_wiring (es : Edges) : Wires.Ready (wiring es) := by
  have locals_eq : Wires.locals (wiring es) = ns.map (·+5) := by simp [Wires.locals,wiring,List.map_map,Function.comp_def]
  rw [Wires.Ready,locals_eq,boundary_wiring]
  refine ⟨frame_width _ _,(show ns.Nodup from List.nodup_range).map (fun _ _ eq => by omega),by simp [ns],?_⟩
  intro x occurs
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp occurs
  have away : v + 5 ∉ ns := by simp [ns]
  exact ⟨fun included => away (frame_scope _ _ included),away⟩

private theorem frame_graph (es : Edges) : edges (frame ns es.contains,ns) = (pairs ns).filter es.contains := by
  unfold edges
  apply List.filter_congr
  rintro ⟨x,y⟩ used
  rw [Bool.eq_iff_iff]
  constructor
  · intro yes
    have seen : (x,y) ∈ edges (frame ns es.contains,ns) := List.mem_filter.mpr ⟨used,yes⟩
    exact (edges_frame.mp seen).2.2.2
  · intro yes
    obtain ⟨hx,hy,order⟩ := mem_pairs.mp used
    have seen : (x,y) ∈ edges (frame ns es.contains,ns) := edges_frame.mpr ⟨hx,hy,order,yes⟩
    exact (List.mem_filter.mp seen).2

theorem chord_graph : Triangle.Wired.graph (wiring chord) = chord := by
  rw [Triangle.Wired.graph,boundary_wiring]
  change edges (frame ns chord.contains,ns) = chord
  rw [frame_graph]
  decide +kernel

theorem pentagon_graph : Triangle.Wired.graph (wiring pentagon) = pentagon := by
  rw [Triangle.Wired.graph,boundary_wiring]
  change edges (frame ns pentagon.contains,ns) = pentagon
  rw [frame_graph]
  decide +kernel

private theorem chord_has_triangle : ContainsTriangle chord :=
  ⟨0,1,2,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem chord_minimum_three : (∃ tag : Nat → Bits 3,DetectsWith (frame ns chord.contains,ns) tag) ∧
    ∀ k (tag : Nat → Bits k),DetectsWith (frame ns chord.contains,ns) tag → 3 ≤ k := by
  have view := chord_graph
  rw [Triangle.Wired.graph,boundary_wiring] at view
  change edges (frame ns chord.contains,ns) = chord at view
  refine three_sharp_frame ?_ (view.symm ▸ chord_has_triangle)
  rw [view,← layout_iff]
  decide +kernel

private theorem wire_decide {es : Edges} (recognizes : (layout (Triangle.Wired.graph (wiring es))).isSome = true) :
    Run.run (Wires.input (wiring es)) = some true := by
  have good := ready_wiring es
  obtain ⟨b,answer⟩ := Option.isSome_iff_exists.mp ((Run.solve_iff _).mpr ⟨good,(layout_iff _).mp recognizes⟩)
  let a (v : Nat) := v == 0
  have model : (wiring es).1.eval a = true := (frame_exact ns es.contains a).mpr (by
    rintro ⟨x,y⟩ used _ ⟨hx,hy⟩
    exact (mem_pairs.mp used).2.2.ne ((beq_iff_eq.mp hx).trans (beq_iff_eq.mp hy).symm))
  have live : support (Wires.boundary (wiring es)) a ≠ [] := by
    rw [boundary_wiring]
    have present : 0 ∈ support ns a := mem_support.mpr ⟨by decide,by decide⟩
    exact fun no => List.not_mem_nil (no ▸ present)
  obtain ⟨w,_,ok⟩ := (Wires.input_projection good a).mpr ⟨model,live⟩
  have verdict := (Run.solve_exact answer).mpr ⟨w,ok⟩
  exact (Run.run_input good).trans (verdict ▸ answer)

theorem chord_recovers : Triangle.Wired.run (Wires.input (wiring chord)) = none ∧
    Run.run (Wires.input (wiring chord)) = some true := by
  constructor
  · rw [Triangle.Wired.run_input (ready_wiring chord)]
    cases result : Triangle.Wired.solve (wiring chord) with
    | none => rfl
    | some b =>
      have guard := ((Triangle.Wired.solve_iff (wiring chord)).mp (by simp [result])).2.1
      exact (guard (chord_graph.symm ▸ chord_has_triangle)).elim
  · exact wire_decide (by rw [chord_graph]; decide +kernel)

theorem pentagon_retained : Run.run (Wires.input (wiring pentagon)) = some true :=
  wire_decide (by rw [pentagon_graph]; decide +kernel)

theorem four_free_excludes_three : ¬ ∃ tag : Nat → Bits 3,DetectsWith (([] : CNF Nat),List.range 4) tag := by
  rintro ⟨tag,detects⟩
  let four := (List.range 4).toFinset
  have cube (s : Finset Nat) (inside : s ⊆ four) : Feasible (([] : CNF Nat),List.range 4) s := by
    refine ⟨fun x => decide (x ∈ s),rfl,?_⟩
    ext x
    rw [List.mem_toFinset,mem_support]
    exact ⟨fun info => of_decide_eq_true info.2,fun hx => ⟨List.mem_toFinset.mp (inside hx),decide_eq_true hx⟩⟩
  have bound : four.card ≤ 3 := cube_dimension cube detects
  exact (by decide : ¬ four.card ≤ 3) bound

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Dimension.Controls
