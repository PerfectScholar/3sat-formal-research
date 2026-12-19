import ResidualProbeSharedSeedPairCoverComplementBridgeNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementBridge

open TwinQuotient (WeightedQuery)
open ComplementJoin (complement)

set_option maxHeartbeats 1000000

private def weights : Edges := [(0,1),(1,9),(2,9),(3,1)]

private def pathComplement (b : Nat) : WeightedQuery :=
  (([(0,2),(0,3),(1,3)],weights),b)

private def cycleComplement (b : Nat) : WeightedQuery :=
  (([(0,2),(1,3)],weights),b)

theorem path_cycle_bridge_comparison :
    (bridges (complement (pathComplement 2).1.1)).toFinset = {(0,1),(1,2),(2,3)} ∧
    bridges (complement (cycleComplement 2).1.1) = [] ∧
    ComplementJoin.plan (pathComplement 2) = none ∧
    ComplementJoin.plan (cycleComplement 2) = none ∧
    plan (cycleComplement 2) = none := by
  decide +kernel

theorem best_bridge_decides :
    bestSaving (pathComplement 2) (bridges (complement (pathComplement 2).1.1)) = 18 ∧
    plan (pathComplement 2) = some [IndependentJoin.accepted] ∧
    plan (pathComplement 1) = some [] ∧
    portfolio 0 (pathComplement 2) = some true ∧ portfolio 0 (pathComplement 1) = some false := by
  have yes : plan (pathComplement 2) = some [IndependentJoin.accepted] := by decide +kernel
  have no : plan (pathComplement 1) = some [] := by decide +kernel
  exact ⟨by decide +kernel,yes,no,
    by simp [portfolio,solve,yes,ComplementJoin.finish,IndependentJoin.accepted],
    by simp [portfolio,solve,no,ComplementJoin.finish]⟩

private def loopedBridge (b : Nat) : WeightedQuery :=
  (([(0,3),(1,3),(2,2)],[(0,1),(1,1),(2,1),(3,1)]),b)

theorem loop_filters_bridge_but_retained_block_decides :
    bridges (complement (loopedBridge 2).1.1) = [(2,3)] ∧
    bestSaving (loopedBridge 2) (bridges (complement (loopedBridge 2).1.1)) = 0 ∧
    ComplementJoin.plan (loopedBridge 2) = none ∧
    plan (loopedBridge 2) = some [IndependentJoin.accepted] ∧
    plan (loopedBridge 1) = some [] ∧
    portfolio 0 (loopedBridge 2) = some true ∧ portfolio 0 (loopedBridge 1) = some false := by
  have yes : plan (loopedBridge 2) = some [IndependentJoin.accepted] := by decide +kernel
  have no : plan (loopedBridge 1) = some [] := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,yes,no,
    by simp [portfolio,solve,yes,ComplementJoin.finish,IndependentJoin.accepted],
    by simp [portfolio,solve,no,ComplementJoin.finish]⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementBridge
