import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderFixture

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples

open TwinQuotient (WeightedQuery)
open CoverEliminate.SharedDemand.Intersection
open CoverEliminate.SharedDemand.Intersection.Scheduled

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem pair_selected : Interface.schedule 2 3 scopes = some orderedPivots := by
  decide +kernel


end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples
