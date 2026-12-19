import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderFixture

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples

open TwinQuotient (WeightedQuery)
open CoverEliminate.SharedDemand.Intersection
open CoverEliminate.SharedDemand.Intersection.Scheduled

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem scopeMatches : Screen.plainScopes edges plan = scopes := by
  decide +kernel

theorem two_name_separator :
    (Blocks.groups scopes).length = 1 ∧
    ((Blocks.groups (Held.projected [0,2] scopes)).map List.length) = [6,6,6] := by
  decide +kernel


end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples
