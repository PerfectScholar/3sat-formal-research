import ResidualProbeSharedSeedPairCoverComponentBandHardBoundary

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard

open TwinQuotient (WeightedQuery weightedWithin readWeight)

def scale (cap width : Nat) : Nat := max cap width+2

def normalized (q : FixedPadding.Query) : Nat := min q.2 (vertices q.1).length

def hardQuery (cap width : Nat) (q : FixedPadding.Query) : WeightedQuery :=
  let m := scale cap width
  TriangleFreeHard.unitQuery (graph m q.1,normalized q+bankSize m)

theorem normalized_exact (q : FixedPadding.Query) :
    DoubleCover.Tie.FixedPoint.within (q.1,normalized q) ↔ DoubleCover.Tie.FixedPoint.within q := by
  constructor
  · rintro ⟨s,hit,cost⟩
    exact ⟨s,hit,cost.trans (min_le_left _ _)⟩
  · rintro ⟨s,hit,cost⟩
    let s' := s ∩ (vertices q.1).toFinset
    have subset : s' ⊆ s := Finset.inter_subset_left
    have active : s' ⊆ (vertices q.1).toFinset := Finset.inter_subset_right
    have cover : edgeCover q.1 s' := by
      intro e present
      exact (hit e present).imp
        (fun included => Finset.mem_inter.mpr ⟨included,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,present,.inl rfl⟩)⟩)
        (fun included => Finset.mem_inter.mpr ⟨included,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,present,.inr rfl⟩)⟩)
    have x := (Finset.card_le_card subset).trans cost
    have y := (Finset.card_le_card active).trans (List.toFinset_card_le _)
    exact ⟨s',cover,le_min x y⟩

private theorem drop_edges {m : Nat} {g : Edges} (positive : 0 < m) (e : Nat × Nat) :
    e ∈ Pivot.drop (graph m g) (List.range (bankSize m)) ↔
      e ∈ FixedPadding.shifted (paddingWidth m) g := by
  constructor
  · intro passed
    obtain ⟨edge,kept,_⟩ := Pivot.drop_iff.mp passed
    have left : bankSize m ≤ e.1 :=
      Nat.le_of_not_gt (fun small => kept (List.mem_range.mpr small))
    have old := other_edges_original edge ((hub_le_bank positive).trans left)
    rcases FixedPadding.mem_graph.mp old with shifted | ⟨i,hi,arm⟩ | ⟨z,hz,rfl⟩ | ⟨h,hh,x,_,rfl⟩
    · exact List.mem_map.mpr shifted
    · exact (Nat.not_lt_of_ge left (FixedPadding.arm_scope hi (RookInducedClaw.edge_names arm).1).2).elim
    · exact (Nat.not_lt_of_ge left hz).elim
    · rw [hub_count positive] at hh
      exact (Nat.not_lt_of_ge ((hub_le_bank positive).trans left) hh).elim
  · intro present
    obtain ⟨p,seen,rfl⟩ := List.mem_map.mp present
    have outside (x : Nat) : FixedPadding.lift (paddingWidth m) x ∉ List.range (bankSize m) := by
      intro included
      have bound := List.mem_range.mp included
      change 2*bankSize m+x < bankSize m at bound
      omega
    exact Pivot.drop_iff.mpr ⟨shifted_present seen positive,outside p.1,outside p.2⟩

theorem hard_exact (cap width : Nat) (q : FixedPadding.Query) :
    weightedWithin (hardQuery cap width q) ↔ DoubleCover.Tie.FixedPoint.within q := by
  let m := scale cap width
  have pos : 0 < m := by unfold m scale; omega
  change weightedWithin (TriangleFreeHard.unitQuery (graph m q.1,normalized q+bankSize m)) ↔
    DoubleCover.Tie.FixedPoint.within q
  rw [TriangleFreeHard.unit_exact,UnitGuardStall.reserve_exact (match_shape pos)]
  have same :
      DoubleCover.Tie.FixedPoint.within (Pivot.drop (graph m q.1) (List.range (bankSize m)),normalized q) ↔
        DoubleCover.Tie.FixedPoint.within (FixedPadding.shifted (paddingWidth m) q.1,normalized q) := by
    simp only [DoubleCover.Tie.FixedPoint.within,edgeCover,drop_edges pos]
  exact same.trans ((UnitGuardStall.shifted_exact (paddingWidth m) (q.1,normalized q)).trans (normalized_exact q))

theorem active_count {m : Nat} {g : Edges} (positive : 0 < m) :
    (vertices (graph m g)).length = 2*bankSize m+(vertices g).length := by
  let fixed := Finset.range (2*bankSize m)
  let moved := (vertices g).toFinset.image (FixedPadding.lift (paddingWidth m))
  have all : (vertices (graph m g)).toFinset = fixed ∪ moved := by
    ext x
    simp only [fixed,moved,List.mem_toFinset,Finset.mem_union,Finset.mem_range,Finset.mem_image]
    exact (active_iff positive).trans (or_congr Iff.rfl (by simp))
  have apart : Disjoint fixed moved := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    have h := Finset.mem_range.mp hx
    change 2*bankSize m+v < 2*bankSize m at h
    omega
  have injective : Set.InjOn (FixedPadding.lift (paddingWidth m)) (↑((vertices g).toFinset) : Set Nat) := by
    intro a _ b _ same
    exact Nat.add_left_cancel same
  have leftCount : (vertices (graph m g)).toFinset.card = (vertices (graph m g)).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  have rightCount : (vertices g).toFinset.card = (vertices g).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [← leftCount,all,Finset.card_union_of_disjoint apart]
  change (Finset.range (2*bankSize m)).card +
    ((vertices g).toFinset.image (FixedPadding.lift (paddingWidth m))).card = _
  rw [Finset.card_range,Finset.card_image_of_injOn injective,rightCount]

theorem hard_total (cap width : Nat) (q : FixedPadding.Query) :
    ComplementJoin.totalCost (hardQuery cap width q) =
      2*bankSize (scale cap width)+(vertices q.1).length := by
  let m := scale cap width
  let h := graph m q.1
  let weighted := hardQuery cap width q
  have pos : 0 < m := by unfold m scale; omega
  have price {x : Nat} (live : x ∈ vertices h) : readWeight weighted.1.2 x = 1 :=
    TriangleFreeHard.unit_weight live
  have cost : CoverPlateau.score weighted.1.2 (vertices h).toFinset = (vertices h).toFinset.card := by
    unfold CoverPlateau.score
    rw [Finset.sum_congr rfl (fun x hx => price (List.mem_toFinset.mp hx))]
    simp
  change CoverPlateau.listScore weighted.1.2 (vertices h) = _
  have unique : (vertices h).Nodup := List.nodup_dedup _
  rw [CoverPlateau.listScore_eq _ unique,cost,List.toFinset_card_of_nodup unique,
    active_count pos]

theorem hard_stalls (cap width : Nat) (q : FixedPadding.Query) :
    Combined.run cap width (hardQuery cap width q) =
        (some none,[(graph (scale cap width) q.1,(0,ComplementJoin.totalCost (hardQuery cap width q)))]) ∧
      Combined.portfolio cap width (hardQuery cap width q) = none := by
  let m := scale cap width
  let h := graph m q.1
  let b := normalized q+bankSize m
  let p := (hardQuery cap width q).1
  have capRoom : cap+1 < m := by unfold m scale; omega
  have widthRoom : width < m := by unfold m scale; omega
  have pos : 0 < m := by omega
  have nonempty : h ≠ [] := by
    have guard : (0,bankSize m) ∈ h := guard_present (x := 0) (by have := bank_large m; omega)
    intro empty
    exact List.not_mem_nil (empty ▸ guard)
  have active_wt : ∀ x ∈ vertices h, readWeight p.2 x = 1 := fun _ hx => TriangleFreeHard.unit_weight hx
  have price := hard_total cap width q
  have bank := bank_large m
  have enough : 3 ≤ b := by dsimp [b]; omega
  have large : 9 ≤ ComplementJoin.totalCost ((h,p.2),0) := by
    change 9 ≤ ComplementJoin.totalCost (hardQuery cap width q)
    rw [price]; change 9 ≤ 2*bankSize m+(vertices q.1).length
    omega
  have below : b < ComplementJoin.totalCost ((h,p.2),0) := by
    change b < ComplementJoin.totalCost (hardQuery cap width q)
    rw [price]
    have normalized_le : normalized q ≤ (vertices q.1).length := min_le_right _ _
    change normalized q+bankSize m < 2*bankSize m+(vertices q.1).length
    omega
  exact unit_structural_stall (reservoir capRoom) (graph_connected pos) nonempty (local_price_none pos)
    active_wt (fun t => no_boundary (budget := t) widthRoom) large enough below

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard
