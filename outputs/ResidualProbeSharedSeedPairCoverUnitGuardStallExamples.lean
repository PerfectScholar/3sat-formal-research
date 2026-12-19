import ResidualProbeSharedSeedPairCoverUnitGuardStallNative
import ResidualProbeSharedSeedPairCoverAvoidingEdgeExamples

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.UnitGuardStall

open TwinQuotient (weightedWithin)

private def single (b : Nat) : FixedPadding.Query := ([(10,11)],b)

theorem unit_controls :
    (vertices (pad 1 (single 1)).1.1).length = 30 ∧
    (pad 1 (single 0)).1.1 = (pad 1 (single 1)).1.1 ∧
    AvoidingTriangle.portfolio 1 (pad 1 (single 1)) = none ∧
    AvoidingTriangle.portfolio 1 (pad 1 (single 0)) = none ∧
    weightedWithin (pad 1 (single 1)) ∧ ¬ weightedWithin (pad 1 (single 0)) := by
  refine ⟨by decide +kernel,rfl,portfolio_declines 1 _,portfolio_declines 1 _,?_,?_⟩
  · apply (pad_exact 1 _).mpr
    refine ⟨{10},?_,by decide⟩
    intro e he
    have same : e = (10,11) := by simpa [single] using he
    exact same ▸ .inl (Finset.mem_singleton_self 10)
  · intro yes
    obtain ⟨s,hit,bound⟩ := (pad_exact 1 _).mp yes
    have covered := hit (10,11) (by decide)
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero bound)] at covered

theorem same_graph_different_weights (b : Nat) :
    (pad 1 (single b)).1.1 = (AvoidingEdge.ExactBudget.pad 1 (single b)).1.1 ∧
    (pad 1 (single b)).2 = (AvoidingEdge.ExactBudget.pad 1 (single b)).2 := ⟨rfl,rfl⟩

theorem budget_weight_controls :
    AvoidingTriangle.portfolio 1 (AvoidingEdge.ExactBudget.pad 1 (single 1)) = some true ∧
    AvoidingTriangle.portfolio 1 (AvoidingEdge.ExactBudget.pad 1 (single 0)) = some false := by
  obtain ⟨accept,reject⟩ := AvoidingEdge.Examples.tightened_pair_decided
  exact ⟨AvoidingTriangle.portfolio_preserves accept,AvoidingTriangle.portfolio_preserves reject⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.UnitGuardStall
