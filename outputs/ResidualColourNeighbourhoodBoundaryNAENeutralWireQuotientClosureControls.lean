import ResidualColourNeighbourhoodBoundaryNAENeutralWireQuotientClosureNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure

open Cslib.Logic.PL

set_option maxRecDepth 21000
set_option maxHeartbeats 5200000

private def exposed : Formula := wire 0 1 2 ++
  [[(1,true),(3,false),(4,true)],[(0,true),(3,false),(4,false)]]

theorem new_pair_after_first_round : edges exposed = [(0,1,false)] ∧
    (prepare exposed).length = 2 ∧ (edges (prepare exposed)).length = 1 ∧
    prepare (prepare exposed) = [] := by
  decide +kernel

theorem latent_pair_replay : close exposed = [] ∧ solve exposed = some true := by
  decide +kernel

#print axioms new_pair_after_first_round
#print axioms latent_pair_replay

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure
