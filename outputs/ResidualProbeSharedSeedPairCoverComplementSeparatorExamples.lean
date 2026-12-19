import ResidualProbeSharedSeedPairCoverComplementSeparatorNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator

open TwinQuotient (WeightedQuery readWeight)

set_option maxHeartbeats 1300000

-- The complement is a triangle and a four-cycle meeting at 0.
private def joinedCycles : Edges :=
  [(0,4),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5)]

private def weights : Edges := [(0,5),(1,1),(2,1),(3,1),(4,1),(5,1)]

private def articulation (b : Nat) : WeightedQuery := ((joinedCycles,weights),b)

theorem finds_shared_articulation :
    (discover 1 joinedCycles).map (fun s => (s.1,(s.2.map List.toFinset).toFinset)) =
      some ([0],{{1,2},{3,4,5}}) := by
  decide +kernel

theorem overlap_remains_available :
    ComplementJoin.plan (articulation 3) = none ∧
    ComplementBridge.plan (articulation 3) = none ∧
    readWeight weights 0 > (articulation 3).2 ∧
    plan 1 (articulation 3) = some [IndependentJoin.accepted] ∧
    plan 1 (articulation 2) = some [] ∧
    portfolio 1 0 (articulation 3) = some true ∧
    portfolio 1 0 (articulation 2) = some false := by
  have yes : plan 1 (articulation 3) = some [IndependentJoin.accepted] := by decide +kernel
  have no : plan 1 (articulation 2) = some [] := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,yes,no,
    by simp [portfolio,solve,yes,ComplementJoin.finish,IndependentJoin.accepted],
    by simp [portfolio,solve,no,ComplementJoin.finish]⟩

private def extraCross : Edges := joinedCycles.filter fun e => e != (1,4)

private def twoCut (b : Nat) : WeightedQuery := ((extraCross,weights),b)

theorem additional_complement_edge_requires_a_larger_cut :
    discover 1 extraCross = none ∧ (discover 2 extraCross).isSome = true ∧
    plan 2 (twoCut 3) = some [IndependentJoin.accepted] ∧
    plan 2 (twoCut 2) = some [] ∧
    portfolio 2 0 (twoCut 3) = some true ∧ portfolio 2 0 (twoCut 2) = some false := by
  have yes : plan 2 (twoCut 3) = some [IndependentJoin.accepted] := by decide +kernel
  have no : plan 2 (twoCut 2) = some [] := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,yes,no,
    by simp [portfolio,solve,yes,ComplementJoin.finish,IndependentJoin.accepted],
    by simp [portfolio,solve,no,ComplementJoin.finish]⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator
