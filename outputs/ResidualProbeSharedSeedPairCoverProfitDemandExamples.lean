import ResidualProbeSharedSeedPairCoverProfitDemandEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ProfitDemand.Examples

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (LocalMin inner allNeed score)
open DemandUnions (Names)

private def region : Names := [2,1,5]
private def weighted : Edges := [(2,1),(1,2),(5,3)] ++ [10,11,12,13,14,15,16,17].map (·,2)
private def graph : Edges := [(1,2),(1,5),(10,5),(13,2),(16,2)]
private def input (budget : Nat) : WeightedQuery := ((graph,weighted),budget)
private def untrimmed (budget : Nat) : WeightedQuery :=
  (([(1,2),(1,3),(1,4),(1,5),(10,5),(11,3),(12,4),(13,2),(14,3),(15,4),(16,2),(17,3)],weighted),budget)
private def rawRegion : Names := [2,3,4,1,5]
private def menu : CoverFrontier.PricedChoices := (4,[([10,13,16],2),([10],1)])
private def internal : Edges := [(1,2),(1,5)]

set_option maxRecDepth 12000
set_option maxHeartbeats 850000

private theorem split_inner : inner graph region = internal := by decide +kernel

private theorem saved_star (pins : Finset Nat) (fits : pins ⊆ ({2,5} : Finset Nat)) :
    LocalMin graph weighted region pins (min (2 + score weighted pins) 4) := by
  let leaves : Finset Nat := {2,5}
  have span : leaves ⊆ region.toFinset := by decide +kernel
  have selected : 1 ∈ region.toFinset := by decide +kernel
  have separate : 1 ∉ pins := fun h => (show 1 ∉ leaves by decide) (fits h)
  have together : score weighted (insert 1 pins) = 2 + score weighted pins := by
    have charge : readWeight weighted 1 = 2 := by decide +kernel
    simp [score,Finset.sum_insert,separate,charge]
  have allLeaves : score weighted leaves = 4 := by decide +kernel
  have coverLeft : edgeCover (inner graph region) (insert 1 pins) := by
    rw [split_inner]
    intro e he
    simp [internal] at he
    rcases he with rfl | rfl <;> exact .inl (Finset.mem_insert_self _ _)
  have coverRight : edgeCover (inner graph region) leaves := by
    rw [split_inner]
    intro e he
    simp [internal] at he
    rcases he with rfl | rfl <;> exact .inr (by decide)
  constructor
  · by_cases cheaper : 2 + score weighted pins ≤ 4
    · refine ⟨insert 1 pins,⟨Finset.insert_subset_iff.mpr ⟨selected,fits.trans span⟩,
        Finset.subset_insert _ _,coverLeft⟩,?_⟩
      rw [together,Nat.min_eq_left cheaper]
    · refine ⟨leaves,⟨span,fits,coverRight⟩,?_⟩
      rw [allLeaves,Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge cheaper))]
  · intro s hit
    by_cases center : 1 ∈ s
    · have sub := Finset.insert_subset_iff.mpr ⟨center,hit.2.1⟩
      have bounds : score weighted (insert 1 pins) ≤ score weighted s := Finset.sum_le_sum_of_subset sub
      rw [together] at bounds
      exact (Nat.min_le_left _ _).trans bounds
    · have l : (1,2) ∈ inner graph region := by decide +kernel
      have r : (1,5) ∈ inner graph region := by decide +kernel
      have lIn := (hit.2.2 _ l).resolve_left center
      have rIn := (hit.2.2 _ r).resolve_left center
      have sub : leaves ⊆ s := Finset.insert_subset_iff.mpr ⟨lIn,Finset.singleton_subset_iff.mpr rIn⟩
      have bounds : score weighted leaves ≤ score weighted s := Finset.sum_le_sum_of_subset sub
      rw [allLeaves] at bounds
      exact (Nat.min_le_right _ _).trans bounds

attribute [local irreducible] RookRecovery.recover RookNestedCut.replay

private theorem plan_exists : ∃ ps, RookNestedCut.compile (inner graph region) = some ps := by
  rw [split_inner]
  have parts : Components.split internal = [internal] := by decide +kernel
  have port : 1 ∈ vertices internal := by decide +kernel
  have inside : [1] ∈ RookCliqueCut.cuts internal :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem port))
  have cuts : Pivot.drop internal [1] = [] := by decide +kernel
  have clique : RookCliqueCut.clique internal [1] = true := by decide +kernel
  have empty : RookCliqueCut.prepare [] = some [] := by decide +kernel
  have candidate : RookNestedCut.offer internal [1] = some (internal,[1],[]) := by
    simp [RookNestedCut.offer,cuts,clique,empty]
  cases p : RookNestedCut.compileOne internal with
  | none =>
    have absent := List.findSome?_eq_none_iff.mp p [1] inside
    rw [candidate] at absent
    contradiction
  | some ps => exact ⟨[ps],by simp [RookNestedCut.compile,parts,p,RookNestedCut.pack]⟩

private theorem actual_price {ps : RookNestedCut.Plan} (built : RookNestedCut.compile (inner graph region) = some ps)
    (b : Nat) (pins : Names) (fits : pins.toFinset ⊆ ({2,5} : Finset Nat)) :
    value (input b) ps pins = min (2 + score weighted pins.toFinset) 4 := by
  have subset : pins ⊆ region := by
    have scope : ({2,5} : Finset Nat) ⊆ region.toFinset := by decide +kernel
    exact fun _ h => List.mem_toFinset.mp (scope (fits (List.mem_toFinset.mpr h)))
  have old := PendantCredit.local_price (weights := weighted) built subset
  have new := saved_star _ fits
  exact Nat.le_antisymm (CoverPlateau.localMin_mono old new Finset.Subset.rfl)
    (CoverPlateau.localMin_mono new old Finset.Subset.rfl)

theorem expensive_masks_pruned (b : Nat) {ps : RookNestedCut.Plan}
    (built : RookNestedCut.compile (inner graph region) = some ps) :
    collect region (DemandUnions.neighborhood graph region) (value (input b) ps)
      (value (input b) ps (allNeed graph region)) = some [([],2),([2],3)] := by
  let p := value (input b) ps
  have empty : p [] = 2 := by
    change value (input b) ps [] = 2
    rw [actual_price built b [] (by decide)]
    decide +kernel
  have left : p [2] = 3 := by
    change value (input b) ps [2] = 3
    rw [actual_price built b [2] (by decide)]
    decide +kernel
  have right : p [5] = 4 := by
    change value (input b) ps [5] = 4
    rw [actual_price built b [5] (by decide)]
    decide +kernel
  have both : p [2,5] = 4 := by
    change value (input b) ps [2,5] = 4
    rw [actual_price built b [2,5] (by decide)]
    decide +kernel
  have joint : allNeed graph region = [2,5] := by decide +kernel
  have rows : DemandUnions.neighborhood graph region = [[5],[2],[2]] := by decide +kernel
  have start : quote p 4 [[]] = [([],2)] := by simp [quote,empty]
  have expand1 : newMasks region [2] [([],2)] = [[2]] := by decide +kernel
  have expand2 : newMasks region [2] [([],2),([2],3)] = [] := by decide +kernel
  have expand3 : newMasks region [5] [([],2),([2],3)] = [[5],[2,5]] := by decide +kernel
  change collect region (DemandUnions.neighborhood graph region) p (p (allNeed graph region)) = _
  rw [joint,both,rows]
  change step region [5] p 4 (step region [2] p 4 (step region [2] p 4 (capped region (quote p 4 [[]])))) = _
  rw [start]
  have init : capped region [([],2)] = some [([],2)] := by decide +kernel
  have length : region.length = 3 := rfl
  have addLeft : step region [2] p 4 (some [([],2)]) = some [([],2),([2],3)] := by
    simp [step,extend,expand1,quote,left,capped,length]
  have same : step region [2] p 4 (some [([],2),([2],3)]) = some [([],2),([2],3)] := by
    simp [step,extend,expand2,quote,capped,length]
  have saturates : step region [5] p 4 (some [([],2),([2],3)]) = some [([],2),([2],3)] := by
    simp [step,extend,expand3,quote,right,both,capped,length]
  rw [init,addLeft,same,saturates]

theorem projected_foil_accepted (b : Nat) : prepare (input b) region = some menu := by
  obtain ⟨ps,built⟩ := plan_exists
  have high : value (input b) ps (allNeed graph region) = 4 := by
    have whole : allNeed graph region = [2,5] := by decide +kernel
    rw [whole,actual_price built b _ (by decide)]
    decide +kernel
  have collected := expensive_masks_pruned b built
  have ready : savings (input 0) region 4 [([],2),([2],3)] = menu := by decide +kernel
  have same : savings (input b) region 4 [([],2),([2],3)] = menu := ready
  change (RookNestedCut.compile (inner graph region)).bind
    (fun plan => withPlan (input b) region plan (value (input b) plan (allNeed graph region))) = _
  rw [built,Option.bind_some]
  change (collect region (DemandUnions.neighborhood graph region) (value (input b) ps)
    (value (input b) ps (allNeed graph region))).map _ = _
  rw [collected,Option.map_some,high,same]

theorem full_mask_view_refuses :
    DemandUnions.collect region (DemandUnions.neighborhood graph region) = none := by decide +kernel

private theorem active : CoverFrontier.contained region (vertices graph) = true := by decide +kernel

theorem raw_case_compacts : ∃ next, offer (untrimmed 4) rawRegion = some next ∧
    (vertices next.1.1).length < (vertices graph).length := by
  have cleaned : FreeProjection.project (untrimmed 4) rawRegion = (input 4,region) := by decide +kernel
  let next := (CoverFrontier.emit (input 4) region menu).getD WeightedTwins.rejected
  have emits : CoverFrontier.emit (input 4) region menu = some next := by decide +kernel
  have normalized : region.dedup = region := by decide +kernel
  refine ⟨next,?_,by decide +kernel⟩
  unfold offer
  rw [cleaned]
  change offerCore (input 4) region = _
  unfold offerCore
  rw [normalized]
  change (if CoverFrontier.contained region (vertices graph) then
    (prepare (input 4) region).bind (CoverFrontier.emit (input 4) region) else none) = _
  simp [active,projected_foil_accepted,emits]

theorem recovered_budget : weightedWithin (untrimmed 4) ∧ ¬ weightedWithin (untrimmed 3) := by
  have four : FreeProjection.strip (untrimmed 4) rawRegion = input 4 := by decide +kernel
  have three : FreeProjection.strip (untrimmed 3) rawRegion = input 3 := by decide +kernel
  have yes := FreeProjection.strip_exact (untrimmed 4) rawRegion
  have no := FreeProjection.strip_exact (untrimmed 3) rawRegion
  rw [four] at yes
  rw [three] at no
  constructor
  · apply yes.mp
    let s : Finset Nat := {2,5}
    have covers : graph.all (fun e => decide (e.1 ∈ s ∨ e.2 ∈ s)) = true := by decide +kernel
    exact ⟨s,fun e h => of_decide_eq_true (List.all_eq_true.mp covers e h),by decide +kernel⟩
  · intro answer
    obtain ⟨s,cover,limit⟩ := no.mpr answer
    change score weighted s ≤ 3 at limit
    change edgeCover graph s at cover
    have pair {x y : Nat} (first : x ∈ s) (second : y ∈ s) (cost : 4 ≤ score weighted ({x,y} : Finset Nat)) :
        4 ≤ score weighted s :=
      cost.trans (Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr
        ⟨first,Finset.singleton_subset_iff.mpr second⟩))
    have lower : 4 ≤ score weighted s := by
      by_cases five : 5 ∈ s
      · have sec := cover (13,2) (by decide +kernel)
        exact sec.elim (fun h => pair five h (by decide +kernel)) (fun h => pair five h (by decide +kernel))
      · have center := (cover (1,5) (by decide +kernel)).resolve_right five
        have outside := (cover (10,5) (by decide +kernel)).resolve_right five
        exact pair center outside (by decide +kernel)
    omega

private def matching : WeightedQuery := (([(1,10),(2,11),(3,12)],[(1,1),(2,1),(3,1)]),3)
private def matchingRegion : Names := [1,2,3]

theorem positive_masks_can_still_overflow :
    (result matchingRegion (DemandUnions.neighborhood matching.1.1 matchingRegion) (value matching []) 3).length = 7 ∧
      prepare matching matchingRegion = none := by decide +kernel

theorem equal_prices_can_diverge_on_extension :
    value matching [] [1] = value matching [] [2] ∧
      value matching [] (DemandUnions.merge matchingRegion [1] [1]) <
        value matching [] (DemandUnions.merge matchingRegion [1] [2]) := by decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ProfitDemand.Examples
