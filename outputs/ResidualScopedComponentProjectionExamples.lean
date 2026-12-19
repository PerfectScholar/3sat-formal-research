import ResidualScopedComponentProjectionNative

namespace CanonicalResidual.ScopedComponentProjection.Examples

open Cslib.Logic.PL
open ScopedParallelProjection (Problem binaryScope)

private def gate (v : Nat) (b c : Bool) : CNF Nat :=
  [[(0,b),(1,c),(v,true)],[(0,b),(1,c),(v,false)]]

private def network : CNF Nat :=
  [[(0,true),(1,true)]] ++ gate 2 false true ++ gate 2 true false ++
    gate 3 true true ++ gate 3 false false

private def inputs : Problem := (network,binaryScope network)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 15000 in
theorem fewer_summaries :
    (ScopedParallelProjection.discover 1 inputs).length = 4 ∧
    (discover 1 inputs).length = 2 ∧ runAutomatic 1 network = some false := by
  decide +kernel

private def detached : CNF Nat := [[(0,true),(1,true)],[(2,false),(3,true),(4,true)]]

set_option maxHeartbeats 1000000 in
theorem pads_empty_boundary :
    boundary (detached,binaryScope detached) [2,3,4] = [] ∧ runAutomatic 3 detached = some true := by
  decide +kernel

private def wideBoundary : CNF Nat :=
  [[(0,true),(1,true)],[(0,false),(2,true)],[(0,true),(1,false),(3,true)],[(1,true),(2,false),(3,false)]]

set_option maxHeartbeats 1000000 in
theorem three_ports_decline :
    (boundary (wideBoundary,binaryScope wideBoundary) [3]).length = 3 ∧
      runAutomatic 1 wideBoundary = none := by
  decide +kernel

end CanonicalResidual.ScopedComponentProjection.Examples
