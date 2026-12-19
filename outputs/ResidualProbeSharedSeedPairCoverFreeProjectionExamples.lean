import ResidualProbeSharedSeedPairCoverFreeProjectionEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FreeProjection.Examples

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (LocalMin inner allNeed score)
open CoverFrontier (PricedChoices)
open DemandUnions (Names)

private def region : Names := [2,3,4,1,5]
private def border : Names := [10,11,12,13,14,15,16,17]
private def original : Edges :=
  [(1,2),(1,3),(1,4),(1,5),(10,5),(11,3),(12,4),(13,2),(14,3),(15,4),(16,2),(17,3)]
private def weights (extra : Bool) : Edges :=
  [(2,if extra then 1 else 0),(1,2),(5,3)] ++ border.map (·,2)
private def input (extra : Bool) (b : Nat) : WeightedQuery := ((original,weights extra),b)
private def reducedEdges (extra : Bool) : Edges :=
  (if extra then [(1,2)] else []) ++ [(1,5),(10,5)] ++ (if extra then [(13,2),(16,2)] else [])
private def scope (extra : Bool) : Names := if extra then [2,1,5] else [1,5]
private def compact (extra : Bool) (b : Nat) : WeightedQuery := ((reducedEdges extra,weights extra),b)
private def jointCost (extra : Bool) : Nat := if extra then 4 else 3
private def output (b : Nat) : WeightedQuery := (([(11,10)],(11,1) :: weights false),b+1-3)

set_option maxRecDepth 12000
set_option maxHeartbeats 800000

private theorem project_budget (g w : Edges) (xs : Names) (b : Nat) :
    project ((g,w),b) xs = (((project ((g,w),0) xs).1.1,b),(project ((g,w),0) xs).2) := rfl

theorem transforms (extra : Bool) (b : Nat) : project (input extra b) region = (compact extra b,scope extra) := by
  have check : project (input extra 0) region = (compact extra 0,scope extra) := by
    cases extra <;> decide +kernel
  change project ((original,weights extra),b) region = _
  rw [project_budget]
  change (((project (input extra 0) region).1.1,b),(project (input extra 0) region).2) = _
  rw [check]
  rfl

theorem projected_counts :
    (DemandUnions.full region (DemandUnions.neighborhood original region)).length = 16 ∧
    DemandUnions.collect region (DemandUnions.neighborhood original region) = none ∧
    DemandUnions.collect (scope false) (DemandUnions.neighborhood (reducedEdges false) (scope false)) =
      some [[],[5]] ∧
    (DemandUnions.full (scope true) (DemandUnions.neighborhood (reducedEdges true) (scope true))).length = 4 ∧
    DemandUnions.collect (scope true) (DemandUnions.neighborhood (reducedEdges true) (scope true)) = none := by
  decide +kernel

private theorem minimum_empty (extra : Bool) :
    LocalMin (reducedEdges extra) (weights extra) (scope extra) ∅ 2 := by
  let choose : Finset Nat := {1}
  have fits : choose ⊆ (scope extra).toFinset := by cases extra <;> decide +kernel
  have cost : score (weights extra) choose = 2 := by cases extra <;> decide +kernel
  have leaf : score (weights extra) ({5} : Finset Nat) = 3 := by cases extra <;> decide +kernel
  have hit : (inner (reducedEdges extra) (scope extra)).all
      (fun e => decide (e.1 ∈ choose ∨ e.2 ∈ choose)) = true := by cases extra <;> decide +kernel
  have central : (1,5) ∈ inner (reducedEdges extra) (scope extra) := by cases extra <;> decide +kernel
  refine ⟨⟨choose,⟨fits,Finset.empty_subset _,fun e he => of_decide_eq_true
    (List.all_eq_true.mp hit e he)⟩,cost⟩,?_⟩
  intro s h
  have has := h.2.2 (1,5) central
  have lower {v : Nat} (vIn : v ∈ s) : score (weights extra) ({v} : Finset Nat) ≤ score (weights extra) s :=
    Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr vIn)
  exact has.elim (fun h => cost ▸ lower h) (fun h => (by decide : 2 ≤ 3).trans (leaf ▸ lower h))

private theorem minimum_joint (extra : Bool) :
    LocalMin (reducedEdges extra) (weights extra) (scope extra)
      (allNeed (reducedEdges extra) (scope extra)).toFinset (jointCost extra) := by
  let need := (allNeed (reducedEdges extra) (scope extra)).toFinset
  have fits : need ⊆ (scope extra).toFinset := by cases extra <;> decide +kernel
  have cost : score (weights extra) need = jointCost extra := by cases extra <;> decide +kernel
  have hit : (inner (reducedEdges extra) (scope extra)).all
      (fun e => decide (e.1 ∈ need ∨ e.2 ∈ need)) = true := by cases extra <;> decide +kernel
  exact ⟨⟨need,⟨fits,Finset.Subset.rfl,fun e he => of_decide_eq_true
    (List.all_eq_true.mp hit e he)⟩,cost⟩,fun _ hs => cost ▸ Finset.sum_le_sum_of_subset hs.2.1⟩

private theorem same_price {g w : Edges} {xs : Names} {pins : Finset Nat} {a b : Nat}
    (left : LocalMin g w xs pins a) (right : LocalMin g w xs pins b) : a = b :=
  Nat.le_antisymm (CoverPlateau.localMin_mono left right Finset.Subset.rfl)
    (CoverPlateau.localMin_mono right left Finset.Subset.rfl)

attribute [local irreducible] RookRecovery.recover RookNestedCut.replay

private theorem compiles (extra : Bool) : ∃ plan,
    RookNestedCut.compile (inner (reducedEdges extra) (scope extra)) = some plan := by
  let g := inner (reducedEdges extra) (scope extra)
  have piece : Components.split g = [g] := by cases extra <;> decide +kernel
  have node : 1 ∈ vertices g := by cases extra <;> decide +kernel
  have cut : [1] ∈ RookCliqueCut.cuts g :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem node))
  have empty : Pivot.drop g [1] = [] := by cases extra <;> decide +kernel
  have good : RookCliqueCut.clique g [1] = true := by cases extra <;> decide +kernel
  have trivialRest : RookCliqueCut.prepare [] = some [] := by decide +kernel
  have accepted : RookNestedCut.offer g [1] = some (g,[1],[]) := by
    simp [RookNestedCut.offer,good,empty,trivialRest]
  change ∃ plan, RookNestedCut.compile g = some plan
  cases made : RookNestedCut.compileOne g with
  | none =>
    have no := List.findSome?_eq_none_iff.mp made [1] cut
    rw [accepted] at no
    contradiction
  | some p => exact ⟨[p],by simp [RookNestedCut.compile,piece,made,RookNestedCut.pack]⟩

theorem endpoint_prices (extra : Bool) (budget : Nat) :
    ∃ plan, RookNestedCut.compile (inner (compact extra budget).1.1 (scope extra)) = some plan ∧
      ConstantProfile.endpoints (compact extra budget) (scope extra) plan = (2,jointCost extra) := by
  obtain ⟨plan,compiled⟩ := compiles extra
  obtain ⟨lo,hi⟩ := ConstantProfile.endpoints_exact (q := compact extra budget) compiled
  exact ⟨plan,compiled,Prod.ext (same_price lo (minimum_empty extra)) (same_price hi (minimum_joint extra))⟩

private theorem probe_zero (extra : Bool) (b : Nat) :
    ConstantProfile.zeroTest (compact extra b) (scope extra) = false := by
  have measured : ConstantProfile.zeroTest (compact extra 0) (scope extra) = false := by
    cases extra <;> decide +kernel
  exact measured

theorem one_paid_demand_compacts (b : Nat) :
    ConstantProfile.prepare (compact false b) (scope false) = some (3,[([10],1)]) := by
  obtain ⟨ps,compiled,values⟩ := endpoint_prices false b
  have masks := projected_counts.2.2.1
  have cheaper : DemandUnions.cheaperMasks (compact false 0) (scope false) [[],[5]] = [[]] := by
    decide +kernel
  have less : DemandUnions.cheaperMasks (compact false b) (scope false) [[],[5]] = [[]] := cheaper
  have needs : CoverFrontier.conflicts (reducedEdges false) (scope false) [] = [10] := by decide +kernel
  have frontier : CoverFrontier.frontier [([10],1)] = [([10],1)] := by decide +kernel
  have priceAny : ConstantProfile.priceCached (compact false b) (scope false) ps (2,3) [[],[5]] =
      (3,[([10],1)]) := by
    unfold ConstantProfile.priceCached
    rw [less,List.map_singleton]
    change (3,CoverFrontier.frontier [(CoverFrontier.conflicts (reducedEdges false) (scope false) [],1)]) = _
    rw [needs,frontier]
  change ConstantProfile.endpoints (compact false b) (scope false) ps = (2,3) at values
  simp only [ConstantProfile.prepare,probe_zero,compiled,Option.bind_some,values,ConstantProfile.useEndpoints]
  change (DemandUnions.collect (scope false) (DemandUnions.neighborhood (reducedEdges false) (scope false))).map
    (ConstantProfile.priceCached (compact false b) (scope false) ps (2,3)) = _
  rw [masks,Option.map_some,priceAny]

theorem two_paid_demands_keep_overflow (b : Nat) :
    ConstantProfile.prepare (compact true b) (scope true) = none := by
  obtain ⟨ps,compiled,values⟩ := endpoint_prices true b
  rw [ConstantProfile.prepare_nonconstant (probe_zero true b) compiled (by rw [values]; decide)]
  change (DemandUnions.collect (scope true) (DemandUnions.neighborhood (reducedEdges true) (scope true))).bind _ = _
  rw [projected_counts.2.2.2.2]
  rfl

private theorem one_offer (b : Nat) (enough : 2 ≤ b) :
    ConstantProfile.offer (compact false b) (scope false) = some (output b) := by
  have normalizeScope : (scope false).dedup = scope false := by decide +kernel
  have names : CoverFrontier.contained (scope false) (vertices (reducedEdges false)) = true := by decide +kernel
  have more := one_paid_demand_compacts b
  unfold ConstantProfile.offer
  rw [normalizeScope]
  change (if CoverFrontier.contained (scope false) (vertices (reducedEdges false)) then
    (ConstantProfile.prepare (compact false b) (scope false)).bind (CoverFrontier.emit (compact false b) (scope false))
    else none) = _
  simp only [names,ite_true,more,Option.bind_some]
  have shorter : ([([10],1)] : CoverFrontier.Choices).length < (scope false).length := by decide
  unfold CoverFrontier.emit
  rw [ite_eq_left shorter]
  have total : CoverFrontier.sumGains
      (CoverFrontier.label [([10],1)] (CoverFrontier.nextName (reducedEdges false))) = 1 := by decide +kernel
  change some (if 3 ≤ b+CoverFrontier.sumGains
      (CoverFrontier.label [([10],1)] (CoverFrontier.nextName (reducedEdges false)))
      then CoverFrontier.rewrite (compact false b) (scope false)
        (CoverFrontier.label [([10],1)] (CoverFrontier.nextName (reducedEdges false))) 3
      else WeightedTwins.rejected) = _
  rw [total,ite_eq_left (show 3 ≤ b+1 by omega)]
  rfl

theorem moved_attachment_recovered (b : Nat) (enough : 2 ≤ b) :
    offer (input false b) region = some (output b) := by
  unfold offer
  rw [transforms]
  simp [one_offer b enough]

theorem extra_paid_leaf_only_strips (b : Nat) : offer (input true b) region = some (compact true b) := by
  have unique : (scope true).dedup = scope true := by decide +kernel
  have shorter : (vertices (reducedEdges true)).length < (vertices original).length := by decide +kernel
  have noneHere : ConstantProfile.offer (compact true b) (scope true) = none := by
    simp [ConstantProfile.offer,unique,two_paid_demands_keep_overflow]
  have progress : (vertices (compact true b).1.1).length < (vertices (input true b).1.1).length := shorter
  unfold offer
  rw [transforms]
  simp [noneHere,progress]

theorem recovered_threshold : weightedWithin (input false 3) ∧ ¬ weightedWithin (input false 2) := by
  have yes : weightedWithin (output 3) := by
    let s : Finset Nat := {11}
    have cover : (output 3).1.1.all (fun e => decide (e.1 ∈ s ∨ e.2 ∈ s)) = true := by decide +kernel
    exact ⟨s,fun e h => of_decide_eq_true (List.all_eq_true.mp cover e h),by decide +kernel⟩
  have no : ¬ weightedWithin (output 2) := by
    rintro ⟨s,cover,limit⟩
    change score (output 2).1.2 s ≤ 0 at limit
    have chosen := cover (11,10) (by decide +kernel)
    have atLeast {v : Nat} (h : v ∈ s) (p : 1 ≤ score (output 2).1.2 ({v} : Finset Nat)) :
        1 ≤ score (output 2).1.2 s :=
      p.trans (Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr h))
    have high := chosen.elim (fun h => atLeast h (by decide +kernel)) (fun h => atLeast h (by decide +kernel))
    omega
  exact ⟨(offer_refines (moved_attachment_recovered 3 (by decide))).1.mpr yes,
    fun h => no ((offer_refines (moved_attachment_recovered 2 (by decide))).1.mp h)⟩

theorem raw_one_port_after_normalization (b : Nat) (enough : 2 ≤ b) :
    (ConstantProfile.discover 1 (normalize (input false b))).isSome = true := by
  have zero : normalize (input false 0) = compact false 0 := by decide +kernel
  have same : normalize (input false b) = compact false b :=
    congrArg (fun q : WeightedQuery => (q.1,b)) zero
  rw [same]
  have valid : [10] ⊆ vertices (reducedEdges false) := by
    intro x hx
    rw [List.mem_singleton.mp hx]
    decide +kernel
  have candidate : scope false ∈ DemandUnions.candidates (reducedEdges false) [10] := by decide +kernel
  exact ConstantProfile.discover_available valid (by decide) candidate (one_offer b enough)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FreeProjection.Examples
