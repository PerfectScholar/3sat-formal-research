import ResidualProbeSharedSeedPairCoverFactoredPartial

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Examples

open TwinQuotient (WeightedQuery weightedWithin)
open DemandUnions (Names)

private def protectedEdges : Edges :=
  [(1,2),(1,3),(1,4),(10,1),(11,2),(12,3),(13,4)]

private def links : Edges := [(10,5),(14,5)]
private def graph : Edges := protectedEdges ++ (5,6)::links
private def weights : Edges :=
  [(1,1),(2,1),(3,1),(4,1),(5,2),(6,1),(10,2),(11,2),(12,2),(13,2),(14,2)]

private def input (b : Nat) : WeightedQuery := ((graph,weights),b)
private def protectedKeys : Names := [1,2,3,4]
private def region : Names := [1,2,3,4,5,6]

set_option maxRecDepth 12000
set_option maxHeartbeats 420000

theorem profitable_star_overflows :
    (RookNestedCut.compile (CoverPlateau.inner graph protectedKeys)).map (fun plan =>
      (ProfitDemand.result protectedKeys (DemandUnions.neighborhood graph protectedKeys)
        (ProfitDemand.value (input 6) plan)
        (ProfitDemand.value (input 6) plan (CoverPlateau.allNeed graph protectedKeys))).length) = some 15 ∧
      ProfitDemand.prepare (input 6) protectedKeys = none := by decide +kernel

theorem all_or_nothing_refuses : FactoredRewrite.offer (input 6) region = none := by decide +kernel

theorem selects_only_the_pair :
    (compile (input 6) region).1 = [5,6] ∧
      (FactoredRewrite.allRows (compile (input 6) region).2).length = 1 := by decide +kernel

theorem keeps_protected_edges :
    (offer (input 6) region).map (fun next =>
      (next.1.1.take protectedEdges.length,(vertices next.1.1).length,next.2)) =
      some (protectedEdges,10,5) ∧ (vertices graph).length = 11 := by decide +kernel

theorem boundary_and_positive_cover :
    ∃ next, discover 5 (input 6) = some next ∧ weightedWithin next := by
  let border : Names := [10,11,12,13,14]
  have allowed : border ∈ CoverPlateau.regions 5 (vertices graph) := by decide +kernel
  have available : (atBoundary (input 6) border).isSome = true := by decide +kernel
  let cover : Finset Nat := {1,2,3,4,5}
  have all : graph.all (fun e => decide (e.1 ∈ cover ∨ e.2 ∈ cover)) = true := by decide +kernel
  have old : weightedWithin (input 6) := by
    exact ⟨cover,fun e he => of_decide_eq_true (List.all_eq_true.mp all e he),by decide +kernel⟩
  cases found : discover 5 (input 6) with
  | some next => exact ⟨next,rfl,(discover_refines found).1.mp old⟩
  | none =>
    have impossible := List.findSome?_eq_none_iff.mp found border allowed
    rw [impossible] at available
    contradiction

theorem budget_underflow_is_false :
    offer (input 0) region = some WeightedTwins.rejected ∧ ¬ weightedWithin (input 0) := by
  have emits : offer (input 0) region = some WeightedTwins.rejected := by decide +kernel
  exact ⟨emits, fun old => WeightedTwins.rejected_false ((offer_refines emits).1.mp old)⟩

private def tied : WeightedQuery := ((protectedEdges ++ links,weights),6)

theorem tied_component_is_retained :
    (ProfitDemand.prepare tied [5]).map (fun price => price.2.length) = some 1 ∧
      selectPart tied [5] = none ∧ offer tied [1,2,3,4,5] = none := by decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Examples
