import ResidualProbeSharedSeedPairCoverAvoidingEdgePadding

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingEdge.Examples

open TwinQuotient (WeightedQuery weightedWithin readWeight)

private def incoming : WeightedQuery :=
  (([(1,2),(2,4),(4,5),(1,3),(3,6)],[(1,10),(2,5),(3,8),(4,4),(5,3),(6,6)]),11)

theorem exchanging_the_maximum :
    (summarize incoming).1 = (1,3) ∧ top (summarize incoming) = 8 ∧
      avoiding (summarize incoming) 1 = 6 ∧ avoiding (summarize incoming) 3 = 5 ∧
      avoiding (summarize incoming) 2 = 8 := by decide +kernel

theorem repeated_endpoint :
    let state := observe (observe empty (4,4) 5) (1,2) 3
    state.1 = (4,4) ∧ avoiding state 4 = 3 ∧ avoiding state 1 = 5 := by decide +kernel

private def single (b : Nat) : FixedPadding.Query := ([(10,11)],b)

private def recovered (b : Nat) : WeightedQuery :=
  (([(38,39)],(ExactBudget.pad 1 (single b)).1.2),b)

private theorem removal (b : Nat) : peel (ExactBudget.pad 1 (single b)) = recovered b :=
  ExactBudget.peel_recovers 1 (single b)

theorem formerly_undecided :
    (vertices (ExactBudget.pad 1 (single 1)).1.1).length = 30 ∧
    Threshold.portfolio 1 (ExactBudget.pad 1 (single 1)) = none ∧
    Threshold.portfolio 1 (ExactBudget.pad 1 (single 0)) = none := by
  exact ⟨by decide +kernel,ExactBudget.joint_declines _ _,ExactBudget.joint_declines _ _⟩

theorem tightened_pair_decided :
    portfolio 1 (ExactBudget.pad 1 (single 1)) = some true ∧
    portfolio 1 (ExactBudget.pad 1 (single 0)) = some false := by
  have yes : Threshold.portfolio 1 (recovered 1) = some true := by decide +kernel
  have no : Threshold.portfolio 1 (recovered 0) = some false := by decide +kernel
  have pending (b : Nat) : forced (ExactBudget.pad 1 (single b)) ≠ [] := by
    have h : 0 ∈ forced (ExactBudget.pad 1 (single b)) := (ExactBudget.forced_members 1 (single b) 0).mpr (by decide)
    exact fun empty => List.not_mem_nil (empty ▸ h)
  exact ⟨portfolio_after_peel (pending 1) (by rw [removal]; exact yes),
    portfolio_after_peel (pending 0) (by rw [removal]; exact no)⟩

private def four : WeightedQuery :=
  (([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],[(0,1),(1,1),(2,1),(3,1)]),2)

theorem single_edge_bound_can_stall : excluded four = [] ∧ ¬ weightedWithin four := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨s,hit,budget⟩
  let vertices₀ := Finset.range 4
  let covered := vertices₀ ∩ s
  have ones (x : Nat) (hx : x ∈ covered) : readWeight four.1.2 x = 1 := by
    have small := Finset.mem_range.mp (Finset.mem_inter.mp hx).1
    interval_cases x <;> decide +kernel
  have cheap : (∑ x ∈ covered, readWeight four.1.2 x) ≤ 2 :=
    (Finset.sum_le_sum_of_subset Finset.inter_subset_right).trans budget
  rw [Finset.sum_congr rfl ones] at cheap
  have count : covered.card ≤ 2 := by simpa using cheap
  have remaining := Finset.card_sdiff_add_card_inter vertices₀ s
  have space : 1 < (vertices₀ \ s).card := by
    change (vertices₀ \ s).card+covered.card = (Finset.range 4).card at remaining
    rw [Finset.card_range] at remaining
    omega
  obtain ⟨a,ha,b,hb,distinct⟩ := Finset.one_lt_card.mp space
  obtain ⟨haLive,haOut⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbLive,hbOut⟩ := Finset.mem_sdiff.mp hb
  have ar := Finset.mem_range.mp haLive
  have br := Finset.mem_range.mp hbLive
  have adj : (a,b) ∈ four.1.1 ∨ (b,a) ∈ four.1.1 := by
    interval_cases a <;> interval_cases b <;> first | contradiction | decide +kernel
  exact adj.elim (fun h => (hit _ h).elim haOut hbOut) (fun h => (hit _ h).elim hbOut haOut)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingEdge.Examples
