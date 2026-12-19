import ResidualProbeSharedSeedPairCoverDemandUnions

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DemandUnions.Examples

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (inner LocalMin score)
open CoverFrontier (PricedChoices)

private def region : Names := [2,3,4,1,5]
private def border : Names := [10,11,12,13,14,15,16,17]
private def internal : Edges := [(1,2),(1,3),(1,4),(1,5)]
private def common : Edges := internal ++ border.map (·,1)
private def independent : Edges := internal ++ [(10,2),(11,3),(12,4),(13,2),(14,3),(15,4),(16,2),(17,3)]
private def weights : Edges := (1,2) :: border.map (·,2)
private def input (budget : Nat) : WeightedQuery := ((common,weights),budget)
private def summary : PricedChoices := (2,[(border,2)])

set_option maxRecDepth 10000
set_option maxHeartbeats 650000

theorem same_interface_two_masks :
    (CoverPlateau.ports common region).length = 8 ∧
      collect region (neighborhood common region) = some [[],[1]] := by decide +kernel

theorem independent_interface_overflows :
    (CoverPlateau.ports independent region).length = 8 ∧
      (full region (neighborhood independent region)).length = 8 ∧
      collect region (neighborhood independent region) = none := by decide +kernel

theorem excessive_demands_decline (budget : Nat) :
    prepare ((independent,weights),budget) region = none := by
  change (collect region (neighborhood independent region)).bind _ = _
  rw [independent_interface_overflows.2.2]
  rfl

theorem independent_constant_profile (outside : Finset Nat) :
    LocalMin independent weights region (CoverPlateau.demand independent region outside) 0 := by
  let allLeaves : Finset Nat := {2,3,4,5}
  have inside : inner independent region = internal := by decide +kernel
  have eligible : allLeaves ⊆ region.toFinset := by decide +kernel
  have covers : internal.all (fun e => decide (e.1 ∈ allLeaves ∨ e.2 ∈ allLeaves)) = true := by
    decide +kernel
  have free : score weights allLeaves = 0 := by decide +kernel
  have allPins : (CoverPlateau.allNeed independent region).toFinset ⊆ allLeaves := by decide +kernel
  refine ⟨⟨allLeaves,⟨eligible,?_,?_⟩,free⟩,fun _ _ => Nat.zero_le _⟩
  · intro x hx
    obtain ⟨live,z,hz,_,near⟩ := CoverPlateau.mem_demand.mp hx
    exact allPins (List.mem_toFinset.mpr (CoverPlateau.mem_allNeed.mpr ⟨live,z,hz,near⟩))
  · rw [inside]
    exact fun e h => of_decide_eq_true (List.all_eq_true.mp covers e h)

private theorem two_prices :
    LocalMin common weights region ∅ 0 ∧ LocalMin common weights region {1} 2 := by
  let large : Finset Nat := {2,3,4,5}
  let small : Finset Nat := {1}
  have inside : inner common region = internal := by decide +kernel
  have light : score weights large = 0 := by decide +kernel
  have heavy : score weights small = 2 := by decide +kernel
  have covered (s : Finset Nat) (check : internal.all (fun e => decide (e.1 ∈ s ∨ e.2 ∈ s)) = true) :
      edgeCover (inner common region) s := by
    rw [inside]
    exact fun e h => of_decide_eq_true (List.all_eq_true.mp check e h)
  exact ⟨⟨⟨large,⟨by decide +kernel,Finset.empty_subset _,covered _ (by decide +kernel)⟩,light⟩,
      fun _ _ => Nat.zero_le _⟩,
    ⟨⟨small,⟨by decide +kernel,Finset.Subset.rfl,covered _ (by decide +kernel)⟩,heavy⟩,
      fun _ h => heavy ▸ Finset.sum_le_sum_of_subset h.2.1⟩⟩

private theorem cost_eq {g table : Edges} {xs : Names} {forced : Finset Nat} {c d : Nat}
    (low : LocalMin g table xs forced c) (high : LocalMin g table xs forced d) : c = d := by
  obtain ⟨a,ha,ea⟩ := low.exists_cover
  obtain ⟨b,hb,eb⟩ := high.exists_cover
  exact Nat.le_antisymm (eb ▸ low.lower b hb) (ea ▸ high.lower a ha)

attribute [local irreducible] RookRecovery.recover RookNestedCut.replay

private theorem compiles : ∃ plan, RookNestedCut.compile (inner common region) = some plan := by
  have inside : inner common region = internal := by decide +kernel
  rw [inside]
  have group : Components.split internal = [internal] := by decide +kernel
  have cut : [1] ∈ RookCliqueCut.cuts internal := by
    have h : 1 ∈ vertices internal := by decide +kernel
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h))
  have covered : RookNestedCut.offer internal [1] = some (internal,[1],[]) := by
    have empty : Pivot.drop internal [1] = [] := by decide +kernel
    have all : RookCliqueCut.clique internal [1] = true := by decide +kernel
    have ready : RookCliqueCut.prepare [] = some [] := by decide +kernel
    simp [RookNestedCut.offer,all,empty,ready]
  cases plan : RookNestedCut.compileOne internal with
  | none =>
    have impossible := List.findSome?_eq_none_iff.mp plan [1] cut
    rw [covered] at impossible
    contradiction
  | some p => exact ⟨[p],by simp [RookNestedCut.compile,group,plan,RookNestedCut.pack]⟩

theorem chosen_summary (budget : Nat) : prepare (input budget) region = some summary := by
  obtain ⟨plan,built⟩ := compiles
  have known := same_interface_two_masks.2
  have low : PendantCredit.conditionedPrice plan weights [] = 0 :=
    cost_eq (PendantCredit.local_price built (List.nil_subset _)) two_prices.1
  have center : CoverPlateau.allNeed common region = [1] := by decide +kernel
  have needed : [1] ⊆ region := by
    intro x hx
    simp [region,List.mem_singleton.mp hx]
  have measured := PendantCredit.local_price (weights := weights) built needed
  have high : PendantCredit.conditionedPrice plan weights [1] = 2 :=
    cost_eq (by simpa using measured) two_prices.2
  have cheaper : cheaperMasks (input budget) region [[],[1]] = [[]] := by
    change ([[],[1]] : States).filter (· != CoverPlateau.allNeed common region) = [[]]
    rw [center]
    decide +kernel
  have required : CoverFrontier.conflicts common region [] = border := by decide +kernel
  have stored : CoverFrontier.frontier [(border,2)] = [(border,2)] := by decide +kernel
  change ((collect region (neighborhood common region)).bind fun rows =>
    (RookNestedCut.compile (inner common region)).map (priced (input budget) region rows)) = _
  rw [known]
  simp only [Option.bind_some,built,Option.map_some,Option.some.injEq,priced,cheaper]
  change (PendantCredit.conditionedPrice plan weights (CoverPlateau.allNeed common region),
    CoverFrontier.frontier [(CoverFrontier.conflicts common region [],
      PendantCredit.conditionedPrice plan weights (CoverPlateau.allNeed common region) -
        PendantCredit.conditionedPrice plan weights [])]) = summary
  rw [center,high,low,required]
  simpa only [Nat.sub_zero,stored] using (show (2,[(border,2)]) = summary from rfl)

private def rewritten (budget : Nat) : WeightedQuery :=
  CoverFrontier.rewrite (input budget) region (CoverFrontier.label summary.2 (CoverFrontier.nextName common)) 2

theorem common_contracts (budget : Nat) : offer (input budget) region = some (rewritten budget) := by
  have uniq : region.dedup = region := by decide +kernel
  have active : CoverFrontier.contained region (vertices common) = true := by decide +kernel
  have compact : summary.2.length < region.length := by decide +kernel
  have charged : CoverFrontier.sumGains (CoverFrontier.label summary.2 (CoverFrontier.nextName common)) = 2 := by
    decide +kernel
  unfold offer
  rw [uniq]
  change (if CoverFrontier.contained region (vertices common) then
    (prepare (input budget) region).bind (CoverFrontier.emit (input budget) region) else none) = _
  simp only [active,ite_true,chosen_summary,Option.bind_some,CoverFrontier.emit,compact]
  change some (if summary.1 ≤ budget + CoverFrontier.sumGains
    (CoverFrontier.label summary.2 (CoverFrontier.nextName common)) then rewritten budget
    else WeightedTwins.rejected) = _
  rw [charged]
  simp [summary]

theorem raw_width_eight_available (budget : Nat) : (discover 8 (input budget)).isSome = true := by
  have live : border.toFinset ⊆ (vertices common).toFinset := by
    apply CoverFrontier.contained_iff.mp
    decide +kernel
  have components : region ∈ candidates common border := by decide +kernel
  exact discover_available (fun _ h => List.mem_toFinset.mp (live (List.mem_toFinset.mpr h)))
    (by decide +kernel) components (common_contracts budget)

theorem replacement_boundaries :
    weightedWithin (rewritten 2) ∧ ¬ weightedWithin (rewritten 1) := by
  have yes : weightedWithin (input 2) := by
    let s : Finset Nat := {1}
    have pass : common.all (fun e => decide (e.1 ∈ s ∨ e.2 ∈ s)) = true := by decide +kernel
    exact ⟨s,fun e he => of_decide_eq_true (List.all_eq_true.mp pass e he),by decide +kernel⟩
  have no : ¬ weightedWithin (input 1) := by
    rintro ⟨s,cover,cost⟩
    change edgeCover common s at cover
    change score weights s ≤ 1 at cost
    have atLeast (z : Nat) (h : z ∈ s) (charge : score weights ({z} : Finset Nat) = 2) :
        2 ≤ score weights s :=
      charge ▸ Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr h)
    have selected := cover (10,1) (by decide +kernel)
    have tooMuch := selected.elim (fun h => atLeast 10 h (by decide +kernel))
      (fun h => atLeast 1 h (by decide +kernel))
    omega
  exact ⟨(offer_exact (common_contracts 2)).mp yes,fun h => no ((offer_exact (common_contracts 1)).mpr h)⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DemandUnions.Examples
