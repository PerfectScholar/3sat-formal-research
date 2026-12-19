import ResidualProbeSharedSeedPairCoverComplementJoinNative
import ResidualProbeSharedSeedPairCoverTriangleFreeHardNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementJoin

open TwinQuotient (WeightedQuery)
open FactoredRewrite.Partial.Closure

set_option maxHeartbeats 2000000

private def fourPath : Edges := [(0,1),(1,2),(2,3)]
private def otherPath : Edges := [(4,5),(5,6),(6,7)]

private def join (a b : Edges) : Edges :=
  a ++ b ++ (vertices a).flatMap (fun x => (vertices b).map (x,·))

private def twoPaths (b : Nat) : WeightedQuery :=
  TriangleFreeHard.unitQuery (join fourPath otherPath,b)

theorem two_priced_blocks :
    IndependentJoin.discover (twoPaths 6).1.1 = none ∧
    ((blocks (twoPaths 6).1.1).map List.toFinset).toFinset = {{0,1,2,3},{4,5,6,7}} ∧
    plan (twoPaths 6) = some [IndependentJoin.accepted,IndependentJoin.accepted] ∧
    plan (twoPaths 5) = some [] ∧
    portfolio 0 (twoPaths 6) = some true ∧ portfolio 0 (twoPaths 5) = some false := by
  have yes : plan (twoPaths 6) = some [IndependentJoin.accepted,IndependentJoin.accepted] := by decide +kernel
  have no : plan (twoPaths 5) = some [] := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,yes,no,
    by simp [portfolio,solve,yes,finish,IndependentJoin.accepted],
    by simp [portfolio,solve,no,finish]⟩

private def loopedPath : Edges := [(10,10),(10,11),(11,12),(12,12),(12,13)]

private def onePending : WeightedQuery :=
  TriangleFreeHard.unitQuery (join [(0,0)] loopedPath,1)

private def remainder : WeightedQuery := ((loopedPath,onePending.1.2),0)

theorem one_unpriced_block :
    IndependentJoin.discover onePending.1.1 = none ∧
    RookComponentPrice.minimum remainder.1 = none ∧
    plan onePending = some [remainder] ∧
    portfolio 0 onePending = some false := by
  have pending : plan onePending = some [remainder] := by decide +kernel
  have no : finish [remainder] = some false := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,pending,by simp [portfolio,solve,pending,no]⟩

theorem one_block_uses_fallback :
    plan (TriangleFreeHard.unitQuery ([(0,1),(1,2),(2,3),(3,4),(4,0)],3)) = none := by
  decide +kernel

theorem multiple_pending_remain_undecided {q first : WeightedQuery} {rest : List WeightedQuery}
    (nonempty : ∀ p ∈ q::first::rest, p.1.1 ≠ []) :
    finish (q::first::rest) = none := by
  have no : ((q::first::rest).any fun p => p.1.1.isEmpty) ≠ true := by
    intro yes
    obtain ⟨p,hp,empty⟩ := List.any_eq_true.mp yes
    exact nonempty p hp (List.isEmpty_iff.mp empty)
  simp [finish,no]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementJoin
