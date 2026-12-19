import ResidualAffineSignalExteriorSupportTriangleWires
import ResidualAffineSignalExteriorSupportColourFamily

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Triangle.Controls

open Cslib Cslib.Logic.PL Cslib.Complexity PhaseJoin
open TwoTerminal (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pivot (pivot)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (scaffold)

set_option maxRecDepth 12500
set_option maxHeartbeats 8000000

private def ns : Names := List.range 5
private def pentagon : Edges := [(0,1),(0,4),(1,2),(2,3),(3,4)]
private def chord : Edges := [(0,1),(0,2),(0,4),(1,2),(2,3),(3,4)]
private def base (es : Edges) : CNF Nat := frame ns (fun e => es.contains e)
private def wiring (es : Edges) : Wires.Source := (base es,ns.map fun v => (v+5,v))

private theorem wired_boundary (es : Edges) : Wires.boundary (wiring es) = ns := by
  simp [Wires.boundary,wiring,List.map_map,Function.comp_def,ns,List.dedup_eq_self,List.nodup_range]

private theorem wired_ready (es : Edges) : Wires.Ready (wiring es) := by
  have locals_eq : Wires.locals (wiring es) = ns.map (·+5) := by simp [Wires.locals,wiring,List.map_map,Function.comp_def]
  have boundary_eq := wired_boundary es
  unfold Wires.Ready
  rw [locals_eq,boundary_eq]
  refine ⟨frame_width _ _,(show ns.Nodup from List.nodup_range).map (fun _ _ eq => by omega),by simp [ns],?_⟩
  intro v used
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
  have away : x + 5 ∉ ns := by simp [ns]
  exact ⟨fun yes => away (frame_scope _ _ yes),away⟩

private theorem wired_graph (es : Edges) : Wired.graph (wiring es) = (pairs ns).filter es.contains := by
  have bd := wired_boundary es
  rw [Wired.graph,bd]
  change edges (frame ns es.contains,ns) = _
  unfold edges
  apply List.filter_congr
  rintro ⟨x,y⟩ used
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    have seen : (x,y) ∈ edges (frame ns es.contains,ns) := List.mem_filter.mpr ⟨used,yes⟩
    exact (edges_frame.mp seen).2.2.2
  · intro yes
    obtain ⟨hx,hy,order⟩ := mem_pairs.mp used
    have seen : (x,y) ∈ edges (frame ns es.contains,ns) := edges_frame.mpr ⟨hx,hy,order,yes⟩
    exact (List.mem_filter.mp seen).2

theorem pentagon_graph : Wired.graph (wiring pentagon) = pentagon := by
  rw [wired_graph]
  decide +kernel

theorem chord_graph : Wired.graph (wiring chord) = chord := by
  rw [wired_graph]
  decide +kernel

theorem pentagon_now_decided : Wires.solve (wiring pentagon) = none ∧ Wired.run (Wires.input (wiring pentagon)) = some true := by
  have good := wired_ready pentagon
  have old : partition ((wiring pentagon).1,Wires.boundary (wiring pentagon)) = none := by
    have stopped : TwoSAT.solve (Probe.SharedSeedConsequences.Search.PairCover.coloring pentagon) = false := by decide +kernel
    have view : edges ((wiring pentagon).1,Wires.boundary (wiring pentagon)) = pentagon := pentagon_graph
    simp [partition,view,stopped]
  have yes : (paint (Wired.graph (wiring pentagon))).isSome = true := by rw [pentagon_graph]; decide +kernel
  obtain ⟨guard,near⟩ := (paint_iff (Wired.graph (wiring pentagon))).mp yes
  obtain ⟨b,answer⟩ := Option.isSome_iff_exists.mp ((Wired.solve_iff _).mpr ⟨good,guard,near⟩)
  let a := fun v : Nat => v == 0
  have model : (wiring pentagon).1.eval a = true := by decide +kernel
  have nonzero : support (Wires.boundary (wiring pentagon)) a ≠ [] := by
    rw [wired_boundary]
    have used : 0 ∈ support ns a := mem_support.mpr ⟨by decide,by decide⟩
    exact fun empty => List.not_mem_nil (empty ▸ used)
  obtain ⟨u,_,live⟩ := (Wires.input_projection good a).mpr ⟨model,nonzero⟩
  have verdict := (Wired.solve_exact answer).mpr ⟨u,live⟩
  exact ⟨by simp [Wires.solve,Wires.compile,(Wires.ready_exact _).mpr good,old],
    (Wired.run_input good).trans (verdict ▸ answer)⟩

theorem chord_feasible_triple : Positive (base chord) [0,1,2] := by
  let a := fun x : Nat => decide (x < 3)
  refine ⟨a,by decide +kernel,?_⟩
  intro v used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> decide

theorem chord_only_stopped_by_triangle : (pivot (Wired.graph (wiring chord))).isSome = true ∧
    Wired.compile (wiring chord) = none := by
  have pick : (pivot chord).isSome = true := by decide +kernel
  have no : paint chord = none := by decide +kernel
  have good := (Wires.ready_exact _).mpr (wired_ready chord)
  exact ⟨chord_graph.symm ▸ pick,by simp [Wired.compile,chord_graph,good,no]⟩

theorem chord_rules_out_two_parity_bits : ¬ ∃ tag : Nat → Code,Detects (base chord,ns) tag := by
  apply triple_code_obstruction (x := 0) (y := 1) (z := 2)
  intro s used
  refine ⟨fun v => s.contains v,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Triangle.Controls
