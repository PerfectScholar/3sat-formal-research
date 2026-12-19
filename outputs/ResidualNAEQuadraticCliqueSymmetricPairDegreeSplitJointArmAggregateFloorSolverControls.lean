import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateFloorSolverNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateWideBankControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

theorem wide_kfive_floor_decisions :
    aggregateFloorDecide wideKFiveEnergy=some true ∧
    aggregateFloorDecide (-31,cliqueBankRows wideKFiveBank)=some false ∧
    aggregateFloorDecide (-29,cliqueBankRows wideKFiveBank)=some true := by decide +kernel

theorem wide_kfive_floor_unified : floorUnifiedDecide wideKFiveEnergy=some true := by
  have hit : floorCombinedOracle wideKFiveEnergy=some true := by
    simp [floorCombinedOracle,wide_kfive_floor_decisions.1]
  have yes : aggregateOracleDecide floorCombinedOracle wideKFiveEnergy=some true :=
    aggregate_oracle_preserves_new hit
  simp [floorUnifiedDecide,yes]

def binaryGapCycleBank : CliqueBank := [([0,1],1),([1,2],2),([0,2],3)]

theorem binary_gap_cycle_floor :
    sharpAggregateDecide (-6,cliqueBankRows binaryGapCycleBank)=none ∧
    aggregateFloorDecide (-6,cliqueBankRows binaryGapCycleBank)=some false ∧
    aggregateFloorDecide (-4,cliqueBankRows binaryGapCycleBank)=none := by decide +kernel

theorem binary_gap_cycle_above_feasible : Iteration.Feasible (-4,cliqueBankRows binaryGapCycleBank) := by
  refine ⟨fun v=>v==2,?_⟩
  rw [← Iteration.evalInteger_exact]
  exact_mod_cast (show Iteration.evalInteger (cliqueBankRows binaryGapCycleBank) (fun v=>v==2)≤(-4:Int) by decide +kernel)

#print axioms wide_kfive_floor_decisions
#print axioms wide_kfive_floor_unified
#print axioms binary_gap_cycle_floor
#print axioms binary_gap_cycle_above_feasible

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

