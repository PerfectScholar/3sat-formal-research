import ResidualThreePortRelativeNative

namespace CanonicalResidual.ThreePortRelative.Examples

open Cslib.Logic.PL
open ThreePortEdges (Ports Phase)

private def left : Clause Nat := [(0,true),(1,true),(2,true)]

private def right (p : Bool) : Clause Nat := [(3,p),(4,p),(5,p)]

private def wires : CNF Nat := [[(0,false),(3,true)],[(1,false),(4,true)],[(2,false),(5,true)],
  [(0,true),(3,false)],[(1,true),(4,false)],[(2,true),(5,false)]]

private def matched : CNF Nat := left :: right true :: wires

def opposite : CNF Nat := left :: right false :: wires

theorem same_graph : ∀ v : Fin 6,
    (SingletonScope.neighbors matched v.val).toFinset = (SingletonScope.neighbors opposite v.val).toFinset := by
  decide +kernel

theorem borrow_adjacent_phase : summarize (3,4,5) [(false,false,false)] [(true,false,false)] =
    some [[(4,true),(5,true)]] := by decide +kernel

theorem matched_eliminates_without_summary : offer matched [0,1,2] = some ([0,1,2],[]) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem matched_recovers : ThreePortEdges.run matched = none ∧ run matched = some true := by
  exact ⟨by decide +kernel,by decide +kernel⟩

set_option maxHeartbeats 2000000 in
theorem opposite_stalls : ThreePortEdges.run opposite = none ∧ run opposite = none := by
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem opposite_satisfiable : opposite.Satisfiable :=
  ⟨fun v => v == 0 || v == 3,by decide +kernel⟩

theorem opposite_phase_tables :
    let known := ignored (TwoTerminal.outsideRows opposite [0,1,2]) (3,4,5)
    known = [(true,true,true)] ∧
      rejectedActive (TwoTerminal.localRows opposite [0,1,2]) (3,4,5) known = [(false,false,false)] := by
  decide +kernel

private def switchExterior : CNF Nat := ThreePortEdges.phases.filterMap fun s =>
  if s.1 then none else some [(3,false),(6,s.2.1),(7,s.2.2)]

theorem pin_first_strictly_strengthens :
    ProjectionWidth.RelativeBorder.live switchExterior ((3,4,5),[]) (true,false,false) = true ∧
      (true,false,false) ∈ ignored switchExterior (3,4,5) ∧
      (false,false,false) ∉ ignored switchExterior (3,4,5) := by decide +kernel

end CanonicalResidual.ThreePortRelative.Examples
