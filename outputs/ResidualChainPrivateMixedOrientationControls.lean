
import ResidualChainPrivateMixedOrientationSolver

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation.Controls

open Cslib.Logic.PL
open ConflictTransversal (Instance)
open ChainMatching.Layout (layout)

set_option maxHeartbeats 2100000
set_option maxRecDepth 16000

private def edges : List (Nat × Nat) := [(0,1),(0,2),(3,4),(3,5),(4,5)]

private def blockedMenus : Instance Nat := ([[1,3],[2,4],[0],[5]],edges)

private def repairedMenus : Instance Nat := ([[1,3],[2,4],[0,6],[5]],edges)

private def seat (board : Instance Nat) (i j : Nat) : Nat :=
  2*((board.1.getD i []).getD j 0)+1

private def raw (board : Instance Nat) : CNF Nat :=
  formula (board.1.map List.length) flag (seat board)
    (board.2.map fun e => [(2*e.1+1,false),(2*e.2+1,false)])

theorem recognise_without_global_partition :
    ConflictTransversal.Orientation.checked (graph (layout (raw blockedMenus))) = false ∧
    (prepare (graph (layout (raw blockedMenus)))).2.length = 1 ∧
    rewriteLit (prepare (graph (layout (raw blockedMenus)))) 1 = (6,false) ∧
    rewriteLit (prepare (graph (layout (raw blockedMenus)))) 3 = (6,true) ∧
    rewriteLit (prepare (graph (layout (raw blockedMenus)))) 5 = (6,true) ∧
    rewriteLit (prepare (graph (layout (raw blockedMenus)))) 7 = (15,true) := by
  decide +kernel

theorem raw_opposite_answers :
    Resource.solve (raw blockedMenus) = none ∧
    Resource.solve (raw repairedMenus) = none ∧
    attempt (raw blockedMenus) = some false ∧ attempt (raw repairedMenus) = some true := by
  decide +kernel

#print axioms recognise_without_global_partition
#print axioms raw_opposite_answers

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation.Controls
