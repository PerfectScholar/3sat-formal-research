import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateOracleEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

def oddSharedCycleBank : CliqueBank :=
  [([0,1,3],2),([1,2,4],3),([0,2,5],5)]

theorem odd_shared_cycle_strict_peel :
    cliquePeelRun oddSharedCycleBank=oddSharedCycleBank ∧
    cliquePeelRunWith cliqueSharpCanPeel oddSharedCycleBank=[] := by decide +kernel

theorem odd_shared_cycle_strict_raw :
    aggregatePeeledDecide (-10,cliqueBankRows oddSharedCycleBank)=none ∧
    sharpAggregateDecide (-10,cliqueBankRows oddSharedCycleBank)=some true ∧
    sharpAggregateDecide (-11,cliqueBankRows oddSharedCycleBank)=some false := by decide +kernel

theorem odd_shared_cycle_unified :
    sharpUnifiedDecide (-10,cliqueBankRows oddSharedCycleBank)=some true ∧
    sharpUnifiedDecide (-11,cliqueBankRows oddSharedCycleBank)=some false :=
  ⟨aggregate_oracle_preserves_new odd_shared_cycle_strict_raw.2.1,
   aggregate_oracle_preserves_new odd_shared_cycle_strict_raw.2.2⟩

#print axioms odd_shared_cycle_strict_peel
#print axioms odd_shared_cycle_strict_raw
#print axioms odd_shared_cycle_unified

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

