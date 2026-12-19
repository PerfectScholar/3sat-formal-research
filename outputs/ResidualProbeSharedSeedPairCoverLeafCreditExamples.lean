import ResidualProbeSharedSeedPairCoverLeafCreditRank
import ResidualProbeSharedSeedPairCoverAdditiveCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.LeafCredit.Examples

open RookDemandQuotient.Lower (arms)
open TwinQuotient (weightedWithin WeightedQuery)

private def cheaperHub : Edges := [(0,2),(1,3),(2,8),(3,4),(4,1)]
private def dearerHub : Edges := [(0,2),(1,3),(2,8),(3,4),(4,2^40)]

set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

theorem cheaper_hub : solve ((arms 2,cheaperHub),6) = some true ∧
    solve ((arms 2,cheaperHub),5) = some false := by decide +kernel

theorem dearer_hub : solve ((arms 2,dearerHub),12) = some true ∧
    solve ((arms 2,dearerHub),11) = some false := by decide +kernel

private def triangle : Edges := [(10,11),(11,12),(12,10)]
private def withTail : Edges := triangle ++ [(0,1),(1,10)]
private def costs : Edges := [(0,2),(1,3),(10,6),(11,2),(12,2)]
private def discounted : Edges := [(0,2),(1,1),(10,5),(11,2),(12,2)]

theorem tail_at_seven : reduce ((withTail,costs),7) = some ((triangle,discounted),4) := by decide +kernel

theorem tail_at_six : reduce ((withTail,costs),6) = some ((triangle,discounted),3) := by decide +kernel

theorem triangle_unchanged : reduce ((triangle,discounted),4) = some ((triangle,discounted),4) := by decide +kernel

private theorem triangle_price : RookDemandShared.minimum (triangle,discounted) = some 4 := by
  have cut : [10] ∈ RookCliqueCut.cuts triangle := by decide +kernel
  have clique : RookCliqueCut.clique triangle [10] = true := by decide +kernel
  have ready : (RookNestedCut.compile (Pivot.drop triangle [10])).isSome = true := by decide +kernel
  have accepts : CoverAdditive.whole 3 ((triangle,discounted),4) = some true := by decide +kernel
  have rejects : CoverAdditive.whole 3 ((triangle,discounted),3) = some false := by decide +kernel
  rw [RookDemandShared.minimum_eq]
  cases result : RookNestedCut.minimum (triangle,discounted) with
  | none =>
    have missing := (RookNestedCut.minimum_none (triangle,discounted)).mp result [10] cut clique
    have none := (RookNestedCut.compile_none (Pivot.drop triangle [10],discounted)).mpr missing
    simp [none] at ready
  | some c =>
    have hi := (RookNestedCut.minimum_exact result 4).mpr ((CoverAdditive.whole_exact accepts).mp rfl)
    have lo : ¬ c ≤ 3 := fun le => Bool.false_ne_true
      ((CoverAdditive.whole_exact rejects).mpr ((RookNestedCut.minimum_exact result 3).mp le))
    have eq : c = 4 := by omega
    exact congrArg some eq

theorem tail_accepts : solve ((withTail,costs),7) = some true := by
  have live : triangle.isEmpty = false := rfl
  simp only [solve,tail_at_seven,Option.elim_some,live,Bool.false_eq_true,ite_false,
    RookDemandShared.solve,triangle_price,Option.map_some]
  decide

theorem tail_rejects : solve ((withTail,costs),6) = some false := by
  have live : triangle.isEmpty = false := rfl
  simp only [solve,tail_at_six,Option.elim_some,live,Bool.false_eq_true,ite_false,
    RookDemandShared.solve,triangle_price,Option.map_some]
  decide

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.LeafCredit.Examples
