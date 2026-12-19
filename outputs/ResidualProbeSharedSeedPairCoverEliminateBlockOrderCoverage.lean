import ResidualProbeSharedSeedPairCoverDemandIntersectionBlockPortfolio

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks

theorem blockSchedule_ready (width : Nat) (ss : Scope.Scopes) :
    (blockSchedule width ss).isSome = true ↔
      ∀ b ∈ blocks ss, (repair width b).isSome = true := by
  have passes : (((blocks ss).map (repair width)).all Option.isSome) = true ↔
      ∀ b ∈ blocks ss, (repair width b).isSome = true := by
    simp [List.all_eq_true]
  rw [← passes]
  unfold blockSchedule combine
  cases flag : ((blocks ss).map (repair width)).all Option.isSome <;> simp

theorem repair_none {width : Nat} {ss : Scope.Scopes} :
    repair width ss = none ↔ Order.schedule width ss = none ∧
      ∀ v ∈ Scope.names ss, (Scope.boundary ss v).length ≤ width →
        Order.schedule width (trim ss v) = none := by
  cases direct : Order.schedule width ss with
  | some _ => simp [repair,direct]
  | none =>
    simp only [repair,direct,Option.orElse_none,List.findSome?_eq_none_iff,true_and]
    constructor
    · intro all v hv fits
      exact Option.map_eq_none_iff.mp (by simpa only [tryFirst,fits,ite_true] using all v hv)
    · intro all v hv
      by_cases fits : (Scope.boundary ss v).length ≤ width
      · simp only [tryFirst,fits,ite_true,all v hv fits,Option.map_none]
      · simp only [tryFirst,fits,ite_false]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.Examples

open TwinQuotient (WeightedQuery)

private def firstGraph : Edges :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,3),(2,4),(3,5),(4,5)]

private def bothGraphs : Edges := firstGraph ++ firstGraph.map (fun e => (e.1+10,e.2+10))

private def verticesInOrder : List Nat :=
  [5,0,1,2,3,4,15,10,11,12,13,14]

private def weights : Edges := verticesInOrder.map (fun x => (x,1))

private def weightsNetwork (limit : Nat) : Network :=
  bothGraphs.map (CoverEliminate.edgeTable limit) ++
    verticesInOrder.map (CoverEliminate.vertexTable weights)

private def query (limit : Nat) : WeightedQuery := ((bothGraphs,weights),limit)

set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

theorem one_global_repair_stalls :
    let scopes := Scope.erase (weightsNetwork 6)
    Scope.select 3 scopes = some 5 ∧ Order.schedule 3 scopes = none ∧ repair 3 scopes = none := by decide

theorem two_blocks_finish :
    let scopes := Scope.erase (weightsNetwork 6)
    ((blocks scopes).map (fun b => (Scope.names b).length)) = [6,6] ∧
      (blockSchedule 3 scopes).map List.length = some 12 ∧ solve 6 3 (weightsNetwork 6) = some true := by decide

theorem two_blocks_reject : solve 5 3 (weightsNetwork 5) = some false := by decide

theorem cached_replay :
    SharedDemand.Intersection.Scheduled.BlockPortfolio.run 0 3 (query 6) = some true ∧
    SharedDemand.Intersection.Scheduled.BlockPortfolio.run 0 3 (query 5) = some false := by decide

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.Examples
