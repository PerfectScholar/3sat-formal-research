import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregatePrivatePeelNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateCliqueBankControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

theorem cycle_private_peel_repairs :
    cliquePeelRun cyclePairBank=[] ∧
    cliquePeeledDecision cyclePairBank (-12)=some true ∧
    cliquePeeledDecision cyclePairBank (-13)=some false := by decide +kernel

theorem cycle_private_raw_repair :
    aggregatePeeledDecide (-12,cliqueBankRows cyclePairBank)=some true ∧
    aggregatePeeledDecide (-13,cliqueBankRows cyclePairBank)=some false := by decide +kernel

def cascadeBank : CliqueBank :=
  [([0,1,2,3],2),([0,4,5,6],3),([1,7,8,9],4),([2,10,11,12],5)]

theorem cascade_center_initially_blocked :
    cliqueCanPeel ([0,1,2,3],2) (cascadeBank.erase ([0,1,2,3],2))=false ∧
    cliquePeelChoice cascadeBank=some ([0,4,5,6],3) := by decide +kernel

theorem cascade_center_then_peelable :
    cliqueCanPeel ([0,1,2,3],2) ((cliquePeelStep cascadeBank).erase ([0,1,2,3],2))=true ∧
    cliquePeelRun cascadeBank=[] := by decide +kernel

theorem cascade_raw_decisions :
    aggregatePeeledDecide (-28,cliqueBankRows cascadeBank)=some true ∧
    aggregatePeeledDecide (-29,cliqueBankRows cascadeBank)=some false := by decide +kernel

#print axioms cycle_private_peel_repairs
#print axioms cycle_private_raw_repair
#print axioms cascade_center_initially_blocked
#print axioms cascade_center_then_peelable
#print axioms cascade_raw_decisions

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

