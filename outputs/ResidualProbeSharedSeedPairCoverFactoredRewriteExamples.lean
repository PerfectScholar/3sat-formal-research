import ResidualProbeSharedSeedPairCoverFactoredRewriteEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Examples

open TwinQuotient (WeightedQuery weightedWithin)
open DemandUnions (Names)

private def matching : WeightedQuery := (([(1,10),(2,11),(3,12)],[(1,1),(2,1),(3,1)]),3)
private def matchingKeys : Names := [1,2,3]

set_option maxRecDepth 10000
set_option maxHeartbeats 360000

theorem matching_flat_fails : ProfitDemand.prepare matching matchingKeys = none := by decide +kernel

theorem matching_local_rows :
    (compile matching matchingKeys).map (fun fs => (fs.length,(allRows fs).length)) = some (3,3) := by
  decide +kernel

theorem matching_does_not_shrink : offer matching matchingKeys = none := by decide +kernel

private def sharedGraph : Edges :=
  [(1,2),(3,4),(5,6),(10,1),(11,1),(10,3),(12,3),(10,5),(13,5)]

private def weights : Edges :=
  [(1,2),(2,1),(3,2),(4,1),(5,2),(6,1),(10,2),(11,2),(12,2),(13,2)]

private def query (b : Nat) : WeightedQuery := ((sharedGraph,weights),b)
private def region : Names := [1,2,3,4,5,6]

theorem coupling_merges_components :
    (CoverAdditive.parts sharedGraph region).length = 3 ∧
      (CoverAdditive.parts ((1,3)::sharedGraph) region).length = 2 := by decide +kernel

theorem shared_flat_demand_masks :
    (DemandUnions.full region (DemandUnions.neighborhood sharedGraph region)).length = 8 := by decide +kernel

theorem shared_flat_profitable :
    (RookNestedCut.compile (CoverPlateau.inner sharedGraph region)).map (fun plan =>
      (ProfitDemand.result region (DemandUnions.neighborhood sharedGraph region)
        (ProfitDemand.value (query 6) plan)
        (ProfitDemand.value (query 6) plan (CoverPlateau.allNeed sharedGraph region))).length) = some 7 ∧
      ProfitDemand.prepare (query 6) region = none := by decide +kernel

theorem shared_strict_offer :
    ((offer (query 6) region).map (fun next => ((vertices next.1.1).length,next.2))) = some (7,3) := by
  decide +kernel

theorem shared_boundary_found : ∃ next, discover 4 (query 6) = some next := by
  let b : Names := [10,11,12,13]
  have allowed : b ∈ CoverPlateau.regions 4 (vertices sharedGraph) := by decide +kernel
  have tried : ((atBoundary (query 6) b).map (fun next => ((vertices next.1.1).length,next.2))) =
      some (7,3) := by decide +kernel
  cases h : discover 4 (query 6) with
  | some next => exact ⟨next,rfl⟩
  | none =>
    have missing := List.findSome?_eq_none_iff.mp h b allowed
    rw [missing] at tried
    contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Examples
