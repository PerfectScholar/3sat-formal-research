import ResidualProbeSharedSeedPairCoverComplementSeparatorClosureNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator.Repeated

open TwinQuotient (WeightedQuery)
open ComplementSeparator (input)

set_option maxHeartbeats 1700000

-- The complement has triangles (0,1,2), (2,3,4), and (4,5,6).
private def chain : Edges :=
  [(0,3),(0,4),(0,5),(0,6),(1,3),(1,4),(1,5),(1,6),(2,5),(2,6),(3,5),(3,6)]

private def weightedChain (b : Nat) : WeightedQuery :=
  ((chain,[(0,1),(1,1),(2,5),(3,8),(4,5),(5,1),(6,1)]),b)

private def leaves : Parts := [[4,6,5],[2,3,4],[2,1,0]]

theorem one_round_leaves_a_larger_block :
    (ComplementSeparator.discover 1 chain).map
      (fun p => (p.2.map (fun part => (p.1 ++ part).length)).toFinset) = some {3,5} := by
  decide +kernel

theorem overlapping_triangles_recovered : run 1 (input chain) = ([],leaves) := by
  decide +kernel

theorem repeated_entry_controls :
    plan 1 (weightedChain 4) = some [IndependentJoin.accepted] ∧
    plan 1 (weightedChain 3) = some [] ∧
    portfolio 1 0 (weightedChain 4) = some true ∧ portfolio 1 0 (weightedChain 3) = some false := by
  have yes : plan 1 (weightedChain 4) = some [IndependentJoin.accepted] := by
    unfold plan
    change ComplementJoin.planWith _ _ (run 1 (input chain)).2 = _
    rw [overlapping_triangles_recovered]
    decide +kernel
  have no : plan 1 (weightedChain 3) = some [] := by
    unfold plan
    change ComplementJoin.planWith _ _ (run 1 (input chain)).2 = _
    rw [overlapping_triangles_recovered]
    decide +kernel
  exact ⟨yes,no,by simp [portfolio,solve,yes,ComplementJoin.finish,IndependentJoin.accepted],
    by simp [portfolio,solve,no,ComplementJoin.finish]⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator.Repeated
