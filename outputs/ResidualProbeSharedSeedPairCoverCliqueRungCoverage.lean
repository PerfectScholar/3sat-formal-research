import ResidualProbeSharedSeedPairCoverCliqueRungEntry
import ResidualProbeSharedSeedPairCoverCliqueRungBarrier
import ResidualProbeSharedSeedPairNeighborhood

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs.Examples

open TwinQuotient (WeightedQuery)
open Leaves.Closure.Joint

private def layout := taggedRungs 3

private def raw : Edges := layout ++ lane (left layout) ++ lane (right layout)

private def weights : Edges := [(0,10),(1,11),(2,4),(3,2),(4,1),(5,1)]

private def query (g : Edges) (budget : Nat) : WeightedQuery := ((g,weights),budget)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem omission_collision :
    mass [(10,11),(4,2),(1,1)] = 29 ∧
      values [(10,11),(4,2),(1,1)] = (10,11,15) := by decide +kernel

theorem neighborhood_refuses : Neighborhood.chooseWitness raw = none := by decide +kernel

theorem automatic_accepts : run (query raw 14) = some true := by decide +kernel

theorem automatic_rejects : run (query raw 13) = some false := by decide +kernel

theorem reversed_edges_accept : run (query (raw.map fun e => (e.2,e.1)) 14) = some true := by
  decide +kernel

theorem incomplete_overlap_refuses :
    decideWith (query (raw.filter fun e => e != (0,1)) 14) layout = none := by decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs.Examples
