import ResidualProbeSharedSeedPairCoverTriangleFreeHardNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.TriangleFreeHard

open TwinQuotient (weightedWithin)

private def duplicateLoop (b : Nat) : FixedPadding.Query := ([(9,9),(9,9)],b)

theorem duplicate_loop_controls :
    (pad (duplicateLoop 1)).1.1.length = 10 ∧
    (pad (duplicateLoop 0)).1.1 = (pad (duplicateLoop 1)).1.1 ∧
    (pad (duplicateLoop 1)).2 = 5 ∧ (pad (duplicateLoop 0)).2 = 4 ∧
    FixedPoint (pad (duplicateLoop 1)) ∧ FixedPoint (pad (duplicateLoop 0)) ∧
    weightedWithin (pad (duplicateLoop 1)) ∧ ¬ weightedWithin (pad (duplicateLoop 0)) := by
  refine ⟨by decide +kernel,rfl,rfl,rfl,pad_fixed _,pad_fixed _,?_,?_⟩
  · apply (pad_exact _).mpr
    refine ⟨{9},?_,by decide⟩
    intro row mem
    have same : row = (9,9) := by simpa [duplicateLoop] using mem
    exact same ▸ .inl (Finset.mem_singleton_self 9)
  · intro yes
    obtain ⟨s,hit,bound⟩ := (pad_exact _).mp yes
    have chosen : 9 ∈ s := (hit (9,9) (by decide)).elim id id
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero bound)] at chosen

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.TriangleFreeHard
