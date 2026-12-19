
import ResidualChainResourceSolver

namespace CanonicalResidual.ChainMatching.Resource.Controls

open Cslib.Logic.PL
open ChainMatching.Layout (layout)

set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

private def carrier (i j : Nat) : Nat := 20*i+2*j
private def ticket (i j : Nat) : Nat := 20*i+2*j+1
private def blocked : CNF Nat :=
  formula [1,2] carrier ticket [[(1,false),(21,false)],[(1,false),(23,false)]]
private def openSlot : CNF Nat :=
  formula [1,2] carrier ticket [[(1,false),(21,false)]]

theorem positional_matching_misses_contention :
    ChainMatching.aligned (layout blocked) (ChainMatching.demands (layout blocked)) = true ∧
    ChainMatching.reject (layout blocked) = false ∧ solve blocked = some false := by
  decide +kernel

theorem displaced_ticket_supplies_model :
    ∃ a, report (layout openSlot) = some (some a) ∧ openSlot.eval a.contains = true ∧
        a.contains 1 = true ∧ a.contains 23 = true ∧ a.contains 21 = false := by
  refine ⟨[1,0,23,22,20],?_⟩
  decide +kernel

#print axioms positional_matching_misses_contention
#print axioms displaced_ticket_supplies_model

end CanonicalResidual.ChainMatching.Resource.Controls
