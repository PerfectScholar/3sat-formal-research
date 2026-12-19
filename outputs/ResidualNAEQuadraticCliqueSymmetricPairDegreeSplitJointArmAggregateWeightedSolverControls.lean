import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateWeightedSolverNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateFloorSolverControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

theorem binary_gap_cycle_weighted_decisions :
    aggregateWeightedDecide (-6,cliqueBankRows binaryGapCycleBank)=some false ∧
    aggregateWeightedDecide (-5,cliqueBankRows binaryGapCycleBank)=some false ∧
    aggregateWeightedDecide (-4,cliqueBankRows binaryGapCycleBank)=some true := by decide +kernel

theorem binary_gap_cycle_weighted_unified :
    weightedUnifiedDecide (-5,cliqueBankRows binaryGapCycleBank)=some false ∧
    weightedUnifiedDecide (-4,cliqueBankRows binaryGapCycleBank)=some true :=
  ⟨weighted_unified_accepts_new binary_gap_cycle_weighted_decisions.2.1,
    weighted_unified_accepts_new binary_gap_cycle_weighted_decisions.2.2⟩

theorem binary_gap_cycle_exact_threshold :
    ¬Iteration.Feasible (-5,cliqueBankRows binaryGapCycleBank) ∧
      Iteration.Feasible (-4,cliqueBankRows binaryGapCycleBank) := by
  have no := weighted_unified_decide_exact binary_gap_cycle_weighted_unified.1
  exact ⟨fun h=>Bool.false_ne_true (no.mpr h),
    (weighted_unified_decide_exact binary_gap_cycle_weighted_unified.2).mp rfl⟩

#print axioms binary_gap_cycle_weighted_decisions
#print axioms binary_gap_cycle_weighted_unified
#print axioms binary_gap_cycle_exact_threshold

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

