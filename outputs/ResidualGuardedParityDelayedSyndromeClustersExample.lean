import ResidualGuardedParityDelayedSyndromeClusters
import ResidualGuardedParityDelayedSyndromeTargetExample

/-! Two additional factors suffice on the previous undecided four-clause example. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

private abbrev testBlock := encode twoBitContradiction

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1800000 in
theorem twoBitContradiction_pair_decided :
    Clusters.probe 2 testBlock.1 testBlock.2 = some false := by
  decide

theorem twoBitContradiction_pair_improves :
    Target.probe testBlock.1 (Target.close testBlock.1 testBlock.2) = none ∧
      Clusters.probe 2 testBlock.1 testBlock.2 = some false :=
  ⟨twoBitContradiction_target_undecided,twoBitContradiction_pair_decided⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.twoBitContradiction_pair_improves
