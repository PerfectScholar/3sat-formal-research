import ResidualProbeSharedSeedPairCoverConstantProfile

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ConstantProfile.Examples

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (inner allNeed LocalMin score)
open CoverFrontier (PricedChoices)
open DemandUnions (Names)

private def region : Names := [2,3,4,1,5]
private def border : Names := [10,11,12,13,14,15,16,17]
private def internal : Edges := [(1,2),(1,3),(1,4),(1,5)]
private def graph (moved : Bool) : Edges :=
  internal ++ [(10,if moved then 5 else 2),(11,3),(12,4),(13,2),(14,3),(15,4),(16,2),(17,3)]
private def freeWeights : Edges := (1,2) :: border.map (·,2)
private def paidWeights : Edges := (5,3) :: freeWeights
private def freeQuery (b : Nat) : WeightedQuery := ((graph false,freeWeights),b)
private def query (moved : Bool) (b : Nat) : WeightedQuery := ((graph moved,paidWeights),b)

set_option maxRecDepth 10000
set_option maxHeartbeats 650000

theorem both_demand_counts_overflow :
    (DemandUnions.full region (DemandUnions.neighborhood (graph false) region)).length = 8 ∧
    (DemandUnions.full region (DemandUnions.neighborhood (graph true) region)).length = 16 ∧
    DemandUnions.collect region (DemandUnions.neighborhood (graph false) region) = none ∧
    DemandUnions.collect region (DemandUnions.neighborhood (graph true) region) = none := by decide +kernel

theorem zero_prepares (b : Nat) : prepare (freeQuery b) region = some (0,[]) := by
  have check : zeroTest (freeQuery 0) region = true := by decide +kernel
  have pass : zeroTest (freeQuery b) region = true := check
  simp [prepare,pass]

private theorem inside (moved : Bool) : inner (graph moved) region = internal := by
  cases moved <;> decide +kernel

private theorem hit_star {s : Finset Nat}
    (check : internal.all (fun e => decide (e.1 ∈ s ∨ e.2 ∈ s)) = true) (moved : Bool) :
    edgeCover (inner (graph moved) region) s := by
  rw [inside]
  exact fun e h => of_decide_eq_true (List.all_eq_true.mp check e h)

private theorem price_eq {g weights : Edges} {xs : Names} {pins : Finset Nat} {a b : Nat}
    (left : LocalMin g weights xs pins a) (right : LocalMin g weights xs pins b) : a = b :=
  Nat.le_antisymm (CoverPlateau.localMin_mono left right Finset.Subset.rfl)
    (CoverPlateau.localMin_mono right left Finset.Subset.rfl)

private theorem minimum_empty (moved : Bool) : LocalMin (graph moved) paidWeights region ∅ 2 := by
  let center : Finset Nat := {1}
  have charge : score paidWeights center = 2 := by decide +kernel
  have other : score paidWeights ({5} : Finset Nat) = 3 := by decide +kernel
  refine ⟨⟨center,⟨by decide +kernel,Finset.empty_subset _,hit_star (by decide +kernel) moved⟩,charge⟩,?_⟩
  intro s covered
  have yes := covered.2.2 (1,5) (by rw [inside]; simp [internal])
  have cost {x : Nat} (hx : x ∈ s) :
      score paidWeights ({x} : Finset Nat) ≤ score paidWeights s :=
    Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hx)
  exact yes.elim (fun h => charge ▸ cost h) (fun h => (by decide : 2 ≤ 3).trans (other ▸ cost h))

private theorem minimum_joint (moved : Bool) :
    LocalMin (graph moved) paidWeights region (allNeed (graph moved) region).toFinset
      (if moved then 3 else 2) := by
  cases moved with
  | false =>
    let pick : Finset Nat := {1,2,3,4}
    refine ⟨⟨pick,⟨by decide +kernel,by decide +kernel,hit_star (by decide +kernel) false⟩,
      by decide +kernel⟩,?_⟩
    intro s h
    exact (minimum_empty false).lower s (CoverPlateau.localCover_shrink h (Finset.empty_subset _))
  | true =>
    let pick : Finset Nat := {2,3,4,5}
    refine ⟨⟨pick,⟨by decide +kernel,by decide +kernel,hit_star (by decide +kernel) true⟩,
      by decide +kernel⟩,?_⟩
    intro s h
    have pinned : 5 ∈ (allNeed (graph true) region).toFinset := by decide +kernel
    have charge : score paidWeights ({5} : Finset Nat) = 3 := by decide +kernel
    exact charge ▸ Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr (h.2.1 pinned))

attribute [local irreducible] RookRecovery.recover RookNestedCut.replay

private theorem compiles (moved : Bool) : ∃ plan, RookNestedCut.compile (inner (graph moved) region) = some plan := by
  rw [inside]
  have group : Components.split internal = [internal] := by decide +kernel
  have cut : [1] ∈ RookCliqueCut.cuts internal := by
    have h : 1 ∈ vertices internal := by decide +kernel
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h))
  have works : RookNestedCut.offer internal [1] = some (internal,[1],[]) := by
    have empty : Pivot.drop internal [1] = [] := by decide +kernel
    have all : RookCliqueCut.clique internal [1] = true := by decide +kernel
    have ready : RookCliqueCut.prepare [] = some [] := by decide +kernel
    simp [RookNestedCut.offer,all,empty,ready]
  cases built : RookNestedCut.compileOne internal with
  | none =>
    have no := List.findSome?_eq_none_iff.mp built [1] cut
    rw [works] at no
    contradiction
  | some p => exact ⟨[p],by simp [RookNestedCut.compile,group,built,RookNestedCut.pack]⟩

private theorem checks_endpoints (moved : Bool) (budget : Nat) :
    ∃ plan, RookNestedCut.compile (inner (query moved budget).1.1 region) = some plan ∧
      endpoints (query moved budget) region plan = (2,if moved then 3 else 2) := by
  obtain ⟨plan,built⟩ := compiles moved
  obtain ⟨low,high⟩ := endpoints_exact (q := query moved budget) built
  exact ⟨plan,built,Prod.ext (price_eq low (minimum_empty moved)) (price_eq high (minimum_joint moved))⟩

theorem paid_prepares (b : Nat) : prepare (query false b) region = some (2,[]) := by
  obtain ⟨plan,built,price⟩ := checks_endpoints false b
  have before : zeroTest (query false 0) region = false := by decide +kernel
  have test : zeroTest (query false b) region = false := before
  simp [prepare,test,built,useEndpoints,price]

theorem moved_attachment_refuses (b : Nat) : prepare (query true b) region = none := by
  obtain ⟨plan,built,price⟩ := checks_endpoints true b
  have before : zeroTest (query true 0) region = false := by decide +kernel
  have test : zeroTest (query true b) region = false := before
  rw [prepare_nonconstant test built (by rw [price]; decide)]
  have large := both_demand_counts_overflow.2.2.2
  change (DemandUnions.collect region (DemandUnions.neighborhood (graph true) region)).bind _ = _
  rw [large]
  rfl

private theorem emit_region {q : WeightedQuery} {cost : Nat}
    (active : CoverFrontier.contained region (vertices q.1.1) = true)
    (empty : prepare q region = some (cost,[])) :
    offer q region = some (if cost ≤ q.2 then ((Pivot.drop q.1.1 region,q.1.2),q.2-cost)
      else WeightedTwins.rejected) := by
  have ordered : region.dedup = region := by decide +kernel
  have nonempty : 0 < region.length := by decide +kernel
  simp only [offer,ordered,active,ite_true,empty,Option.bind_some,CoverFrontier.emit,List.length_nil,nonempty]
  simp [CoverFrontier.label,CoverFrontier.sumGains,CoverFrontier.rewrite,CoverFrontier.gadget,
    CoverFrontier.clique,CoverFrontier.names,CoverFrontier.links,CoverFrontier.retable]

private theorem empty_exterior : Pivot.drop (graph false) region = [] := by decide +kernel

theorem zero_region_removed (b : Nat) : offer (freeQuery b) region = some (([],freeWeights),b) := by
  have scope : CoverFrontier.contained region (vertices (graph false)) = true := by decide +kernel
  have sent := emit_region scope (zero_prepares b)
  simpa [freeQuery,empty_exterior] using sent

theorem positive_region_removes_or_rejects :
    offer (query false 2) region = some (([],paidWeights),0) ∧
      offer (query false 1) region = some WeightedTwins.rejected := by
  have scope : CoverFrontier.contained region (vertices (graph false)) = true := by decide +kernel
  exact ⟨emit_region scope (paid_prepares 2),emit_region scope (paid_prepares 1)⟩

theorem exact_budget_boundary : weightedWithin (query false 2) ∧ ¬ weightedWithin (query false 1) := by
  have accept := (offer_refines positive_region_removes_or_rejects.1).1
  have reject := (offer_refines positive_region_removes_or_rejects.2).1
  have empty : weightedWithin ((([],paidWeights),0) : WeightedQuery) := by
    exact ⟨∅,by simp [edgeCover],by simp⟩
  exact ⟨accept.mpr empty,fun h => WeightedTwins.rejected_false (reject.mp h)⟩

theorem raw_zero_discovery (b : Nat) : (discover 8 (freeQuery b)).isSome = true := by
  have borderOK : CoverFrontier.contained border (vertices (graph false)) = true := by decide +kernel
  have active : border ⊆ vertices (graph false) := fun _ h => List.mem_toFinset.mp
    ((CoverFrontier.contained_iff.mp borderOK) (List.mem_toFinset.mpr h))
  have member : region ∈ DemandUnions.candidates (graph false) border := by decide +kernel
  exact discover_available active (by decide +kernel) member (zero_region_removed b)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ConstantProfile.Examples
