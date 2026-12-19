import ResidualProbeSharedSeedPairCoverComponentBandHardNative
import ResidualProbeSharedSeedPairCoverIndependentJoinExamples

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard

open TwinQuotient (weightedWithin)

private def singleEdge : Edges := [(0,1)]

private theorem sourceYes : DoubleCover.Tie.FixedPoint.within (singleEdge,1) := by
  refine ⟨{0},?_,by simp⟩
  intro e present
  have edge : e = (0,1) := by simpa [singleEdge] using present
  simp [edge]

private theorem sourceNo : ¬DoubleCover.Tie.FixedPoint.within (singleEdge,0) := by
  rintro ⟨cover,hit,cost⟩
  have zero : cover.card = 0 := by omega
  have empty : cover = ∅ := Finset.card_eq_zero.mp zero
  have covered := hit (0,1) (by simp [singleEdge])
  simp [empty] at covered

theorem opposed_answers_same_stall (cap width : Nat) :
    (hardQuery cap width (singleEdge,0)).1 = (hardQuery cap width (singleEdge,1)).1 ∧
      ¬weightedWithin (hardQuery cap width (singleEdge,0)) ∧
      weightedWithin (hardQuery cap width (singleEdge,1)) ∧
      Combined.run cap width (hardQuery cap width (singleEdge,0)) =
        Combined.run cap width (hardQuery cap width (singleEdge,1)) ∧
      Combined.portfolio cap width (hardQuery cap width (singleEdge,0)) = none ∧
      Combined.portfolio cap width (hardQuery cap width (singleEdge,1)) = none := by
  have zero := hard_stalls cap width (singleEdge,0)
  have one := hard_stalls cap width (singleEdge,1)
  refine ⟨rfl,fun answer => sourceNo ((hard_exact cap width _).mp answer),
    (hard_exact cap width _).mpr sourceYes,?_,zero.2,one.2⟩
  rw [zero.1,one.1,hard_total,hard_total]

theorem old_padding_has_join_new_padding_declines (cap width : Nat) (q : FixedPadding.Query) :
    (IndependentJoin.discover (UnitGuardStall.pad (paddingWidth (scale cap width)) q).1.1).isSome ∧
      IndependentJoin.discover (hardQuery cap width q).1.1 = none := by
  obtain ⟨side,found,_⟩ := IndependentJoin.padded_discovery (paddingWidth (scale cap width)) q
  have capRoom : cap+1 < scale cap width := by unfold scale; omega
  have live : (0,bankSize (scale cap width)) ∈ graph (scale cap width) q.1 :=
    guard_present (x := 0) (by have := bank_large (scale cap width); omega)
  have nonempty : graph (scale cap width) q.1 ≠ [] :=
    fun empty => List.not_mem_nil (empty ▸ live)
  exact ⟨Option.isSome_iff_exists.mpr ⟨side,found⟩,
    no_independent_join (reservoir capRoom) nonempty⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard
