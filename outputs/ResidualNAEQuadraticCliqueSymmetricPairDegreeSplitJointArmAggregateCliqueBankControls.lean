import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateCliqueBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

def overlappingBank : CliqueBank :=
  [([0,1,4,5],2),([2,3,6,7],3),([0,2,8,9],5),([1,3,10,11],7)]

def overlappingEnergy (t : Int) : Energy := (t,cliqueBankRows overlappingBank)

theorem overlapping_bank_floor : cliqueBankFloor overlappingBank= -34 := by decide +kernel

theorem overlapping_bank_raw_decisions :
    aggregateCliqueDecide (overlappingEnergy (-34))=some true ∧
    aggregateCliqueDecide (overlappingEnergy (-35))=some false := by decide +kernel

theorem overlapping_bank_reordered :
    aggregateCliqueDecide (-34,(cliqueBankRows overlappingBank).reverse)=some true := by decide +kernel

def cyclePairBank : CliqueBank :=
  [([0,1,3,4],1),([1,2,5,6],2),([0,2,7,8],3)]

def cycleRepairBank : CliqueBank :=
  [([0,3,1,4],1),([1,5,2,6],2),([0,7,2,8],3)]

theorem cycle_bank_pairing_obstruction :
    cliqueBankDecision cyclePairBank (-12)=none ∧ cliqueBankDecision cycleRepairBank (-12)=some true :=
  by decide +kernel

theorem cycle_bank_same_energy :
    cliqueBankCheck (-12,cliqueBankRows cyclePairBank) cycleRepairBank=true :=
  by decide +kernel

theorem cycle_bank_feasible : Feasible (-12,cliqueBankRows cyclePairBank) := by
  have yes := (clique_bank_decision_exact cycle_bank_pairing_obstruction.2).mp rfl
  exact (clique_bank_check_exact cycle_bank_same_energy).mp yes

#print axioms overlapping_bank_raw_decisions
#print axioms overlapping_bank_reordered
#print axioms cycle_bank_pairing_obstruction
#print axioms cycle_bank_same_energy
#print axioms cycle_bank_feasible

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

