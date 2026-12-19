import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateRelationEntryNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregatePrivatePeelControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

theorem unified_cycle_decisions :
    aggregateUnifiedDecide (-12,cliqueBankRows cyclePairBank)=some true ∧
    aggregateUnifiedDecide (-13,cliqueBankRows cyclePairBank)=some false :=
  ⟨aggregate_unified_preserves_aggregate cycle_private_raw_repair.1,
   aggregate_unified_preserves_aggregate cycle_private_raw_repair.2⟩

theorem unified_cascade_decisions :
    aggregateUnifiedDecide (-28,cliqueBankRows cascadeBank)=some true ∧
    aggregateUnifiedDecide (-29,cliqueBankRows cascadeBank)=some false :=
  ⟨aggregate_unified_preserves_aggregate cascade_raw_decisions.1,
   aggregate_unified_preserves_aggregate cascade_raw_decisions.2⟩

#print axioms unified_cycle_decisions
#print axioms unified_cascade_decisions

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

