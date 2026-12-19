import ResidualProbeSharedSeedPairCoverAvoidingTriangleNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingTriangle.Examples

open TwinQuotient (WeightedQuery weightedWithin readWeight)

private def almostFour : WeightedQuery :=
  (([(0,1),(0,2),(0,3),(1,2),(1,3)],[(0,1),(1,1),(2,1),(3,1)]),2)

private def four : WeightedQuery :=
  (((2,3)::almostFour.1.1,almostFour.1.2),almostFour.2)

theorem single_edges_stall_on_both :
    AvoidingEdge.excluded four = [] ∧ AvoidingEdge.excluded almostFour = [] := by
  decide +kernel

theorem triangle_bounds_separate :
    (excluded four).toFinset = {0,1,2,3} ∧
    (excluded almostFour).toFinset = {2,3} ∧
    (forced almostFour).toFinset = {0,1} ∧
    peel four = WeightedTwins.rejected ∧ (peel almostFour).1.1 = [] ∧ (peel almostFour).2 = 0 := by
  decide +kernel

theorem portfolio_separates :
    portfolio 0 four = some false ∧ portfolio 0 almostFour = some true := by
  constructor
  · exact portfolio_after_peel (by decide +kernel) (by decide +kernel)
  · exact portfolio_after_peel (by decide +kernel) (by decide +kernel)

private def five : WeightedQuery :=
  (((0,4)::(1,4)::(2,4)::(3,4)::four.1.1,(4,1)::four.1.2),3)

theorem triangle_bound_can_stall : excluded five = [] ∧ ¬ weightedWithin five := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨s,hit,budget⟩
  let all := Finset.range 5
  have ones (x : Nat) (hx : x ∈ all ∩ s) : readWeight five.1.2 x = 1 := by
    have small := Finset.mem_range.mp (Finset.mem_inter.mp hx).1
    interval_cases x <;> decide +kernel
  have cheap : (∑ x ∈ all ∩ s, readWeight five.1.2 x) ≤ 3 :=
    (Finset.sum_le_sum_of_subset Finset.inter_subset_right).trans budget
  rw [Finset.sum_congr rfl ones] at cheap
  have count : (all ∩ s).card ≤ 3 := by simpa using cheap
  have split := Finset.card_sdiff_add_card_inter all s
  have size : all.card = 5 := Finset.card_range 5
  obtain ⟨a,ha,b,hb,distinct⟩ := Finset.one_lt_card.mp (show 1 < (all \ s).card by omega)
  obtain ⟨haLive,haOut⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbLive,hbOut⟩ := Finset.mem_sdiff.mp hb
  have ar := Finset.mem_range.mp haLive
  have br := Finset.mem_range.mp hbLive
  have adj : (a,b) ∈ five.1.1 ∨ (b,a) ∈ five.1.1 := by
    interval_cases a <;> interval_cases b <;> first | contradiction | decide +kernel
  exact adj.elim (fun h => (hit _ h).elim haOut hbOut) (fun h => (hit _ h).elim hbOut haOut)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingTriangle.Examples
