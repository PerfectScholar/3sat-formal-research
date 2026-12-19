import ResidualProbeSharedSeedPairCoverDemandIntersectionHeldPortfolio

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Held.Examples

open TwinQuotient (WeightedQuery)
open CoverEliminate.Scope (erase)

private def trap : Edges :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,3),(2,4),(3,5),(4,5)]

private def verticesInOrder : List Nat :=
  [5,0,1,2,3,4,15,10,11,12,13,14,20]

private def joined : Edges := trap ++ trap.map (fun e => (e.1+10,e.2+10)) ++ [(0,20),(10,20)]

private def weights : Edges := verticesInOrder.map (fun x => (x,1))

private def network (limit : Nat) : Network :=
  joined.map (CoverEliminate.edgeTable limit) ++
    verticesInOrder.map (CoverEliminate.vertexTable weights)

private def weightedEdges : Edges :=
  [(3,5),(14,15),(1,2),(11,15),(0,2),(10,12),(13,15),(1,5),(10,11),(4,5),(0,1),
    (0,4),(0,20),(2,3),(10,20),(2,4),(0,3),(12,14),(10,13),(10,14),(12,13),(11,12)]

private def query (limit : Nat) : WeightedQuery := ((weightedEdges,weights),limit)

set_option maxRecDepth 8192
set_option maxHeartbeats 8500000

theorem ordinary_stalls :
    let ss := erase (network 6)
    (Blocks.groups ss).length = 1 ∧ Blocks.repair 3 ss = none ∧ Blocks.blockSchedule 3 ss = none := by
  decide

theorem holding_the_connector :
    let ss := erase (network 6)
    ((Blocks.groups (projected [20] ss)).map List.length) = [6,6] ∧
      (atHub 3 ss 20).map List.getLast? = some (some 20) ∧
      (schedule 3 ss).map List.length = some 13 := by
  decide

theorem joined_accepts : solve 6 3 (network 6) = some true := by decide

theorem joined_rejects : solve 5 3 (network 5) = some false := by decide

private def dense : Scope.Scopes :=
  [[0,1],[0,2],[0,3],[0,4],[1,2],[1,3],[1,4],[2,3],[2,4],[3,4]]

theorem dense_refuses : schedule 3 dense = none := by decide

theorem cached_replay :
    SharedDemand.Intersection.Scheduled.BlockPortfolio.run 0 3 (query 6) = none ∧
    SharedDemand.Intersection.Scheduled.HeldPortfolio.run 0 3 (query 6) = some true ∧
    SharedDemand.Intersection.Scheduled.HeldPortfolio.run 0 3 (query 5) = some false := by
  decide

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Held.Examples
