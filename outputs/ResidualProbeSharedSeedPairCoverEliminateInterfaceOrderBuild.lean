import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderFixture

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples

open TwinQuotient (WeightedQuery)
open CoverEliminate.SharedDemand.Intersection
open CoverEliminate.SharedDemand.Intersection.Scheduled

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem build_query (limit : Nat) : CoverEliminate.SharedDemand.build 0 (query limit) = some plan := by
  let cut := (CoverEliminate.SharedDemand.fullCut 0 edges).dedup
  have sameCut : cut = plan.1.1 := by decide +kernel
  have closed : CoverSeparator.remaining (vertices edges) plan.1.1 = [] := by decide +kernel
  have sameEdges : CoverSeparator.retained edges (vertices edges) plan.1.1 = plan.1.2 := by
    decide +kernel
  change (CoverAdditive.compile 0 (query limit) (CoverSeparator.remaining (vertices edges) cut)).map
    (fun fs => ((cut,CoverSeparator.retained edges (vertices edges) cut),fs)) = some plan
  rw [sameCut,closed,sameEdges]
  rfl

theorem build_high : CoverEliminate.SharedDemand.build 0 (query 10) = some plan := build_query 10

theorem build_low : CoverEliminate.SharedDemand.build 0 (query 9) = some plan := build_query 9


end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples
