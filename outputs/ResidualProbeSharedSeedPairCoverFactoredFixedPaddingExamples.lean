import ResidualProbeSharedSeedPairCoverFactoredFixedPaddingNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.FixedPadding.Examples

open TwinQuotient (weightedWithin)

private def base : Edges := [(10,11)]
private def edgeQuery (b : Nat) : Query := (base,b)

theorem same_structure_stalls :
    (pad 1 (edgeQuery 1)).1.1 = (pad 1 (edgeQuery 0)).1.1 ∧
    (vertices (pad 1 (edgeQuery 1)).1.1).length = 30 ∧
    solve 1 (pad 1 (edgeQuery 1)) = none ∧ solve 1 (pad 1 (edgeQuery 0)) = none := by
  exact ⟨rfl,by decide +kernel,solve_declines _ _,solve_declines _ _⟩

theorem opposite_answers :
    weightedWithin (pad 1 (edgeQuery 1)) ∧ ¬ weightedWithin (pad 1 (edgeQuery 0)) := by
  constructor
  · apply (pad_exact _ _).mpr
    refine ⟨{10},?_,by decide⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact .inl (Finset.mem_singleton_self _)
  · intro padded
    obtain ⟨s,hit,bound⟩ := (pad_exact _ _).mp padded
    have empty : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp bound)
    obtain chosen := hit (10,11) (by decide)
    simp [empty] at chosen

theorem threshold_recovers_edge :
    ((peel (pad 1 (edgeQuery 1))).1.1,(peel (pad 1 (edgeQuery 1))).2) = ([(38,39)],1) ∧
    ((peel (pad 1 (edgeQuery 0))).1.1,(peel (pad 1 (edgeQuery 0))).2) = ([(38,39)],0) := by
  constructor
  · rw [peel_recovers]
    rfl
  · rw [peel_recovers]
    rfl

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.FixedPadding.Examples
