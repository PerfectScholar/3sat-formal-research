import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateProjectedBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 5000000

def deficitProjectionBank : CliqueBank :=
  [([0,1,2,3],1),([0,4],2),([1,5],3),([2,6],4)]

theorem deficit_projection_shape :
    cliqueProjectBank deficitProjectionBank=[([0,1,2],1,1),([0],1,2),([1],1,3),([2],1,4)] :=
  by decide +kernel

theorem deficit_projection_cost :
    cliqueProjectionBankScore (cliqueProjectBank deficitProjectionBank) (fun _=>false)= -18 ∧
    cliqueProjectionBankScore (cliqueProjectBank deficitProjectionBank) (fun v=>v==0)= -22 :=
  by decide +kernel

theorem deficit_projection_original_feasible : Iteration.Feasible (-11,cliqueBankRows deficitProjectionBank) := by
  have valid : cliqueBankValid deficitProjectionBank=true := by decide +kernel
  apply (clique_bank_project_exact _ valid _).mpr
  exact ⟨fun v=>v==0,by rw [deficit_projection_cost.2]; decide⟩

#print axioms deficit_projection_shape
#print axioms deficit_projection_cost
#print axioms deficit_projection_original_feasible

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

