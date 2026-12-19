import ResidualThreePortNative

namespace CanonicalResidual.ThreePortEdges.Examples

open Cslib.Logic.PL
open GuardedCoreProjection (Projects)

private def middle : Clause Nat := [(0,true),(1,true),(2,true)]

private def other : Clause Nat := [(3,true),(4,true),(5,true)]

private def wires : CNF Nat := [[(0,false),(3,true)],[(1,false),(4,true)],[(2,false),(5,true)]]

private def weak : CNF Nat := middle :: other :: wires

private def equality : CNF Nat := weak ++ [[(0,true),(3,false)],[(1,true),(4,false)],[(2,true),(5,false)]]

private def impossible : CNF Nat := (phases.map (pins (0,1,2))) ++ other :: wires

private def equalityLocal : CNF Nat := TwoTerminal.localRows equality [0,1,2]

private def equalityPorts : Ports := (asPorts (boundary equalityLocal [0,1,2])).getD (0,0,0)

theorem same_graph : ∀ v : Fin 6,
    (SingletonScope.neighbors weak v.val).toFinset = (SingletonScope.neighbors equality v.val).toFinset := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem weak_recovered : LowDegreePair.run weak = none ∧ run weak = some true := by
  exact ⟨by decide +kernel,by decide +kernel⟩

set_option maxHeartbeats 1600000 in
theorem refutes_impossible : LowDegreePair.run impossible = none ∧ run impossible = some false := by
  exact ⟨by decide +kernel,by decide +kernel⟩

set_option maxHeartbeats 2000000 in
theorem equality_stalls : LowDegreePair.run equality = none ∧ run equality = none := by
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem equality_local_obstruction (g : CNF Nat) (width : ∀ r ∈ g, r.length ≤ 2) :
    ¬ ∀ a, Projects g (names equalityPorts) a ↔ Projects equalityLocal (names equalityPorts) a :=
  check_declines_no_binary (inside := [0,1,2]) (by decide +kernel) (by decide +kernel) (by decide +kernel) g width

end CanonicalResidual.ThreePortEdges.Examples
