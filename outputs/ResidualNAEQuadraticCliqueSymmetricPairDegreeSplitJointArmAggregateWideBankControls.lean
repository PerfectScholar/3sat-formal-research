import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateWideBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

def wideKFiveBank : CliqueBank :=
  [([0,1,3,4,10],1),([0,2,5,6,11],2),([1,2,7,8,12],3),
    ([3,5,7,9,13],4),([4,6,8,9,14],5)]

def wideKFiveEnergy : Energy := (-30,cliqueBankRows wideKFiveBank)

theorem wide_kfive_reduction_control :
    sharpAggregateDecide wideKFiveEnergy=none ∧
    aggregateProjectedReduce wideKFiveEnergy=none ∧
    ((aggregateWideReduce wideKFiveEnergy).map (fun r=>r.2.length))=some 30 ∧
    wideKFiveEnergy.2.length=50 := by decide +kernel

theorem wide_kfive_helpers_control :
    (cliqueWideHelpers ([0,1,3,4,10],1) (wideKFiveBank.erase ([0,1,3,4,10],1)))=[10] :=
  by decide +kernel

theorem wide_kfive_feasible : Iteration.Feasible wideKFiveEnergy := by
  have valid : cliqueBankValid wideKFiveBank=true := by decide +kernel
  apply (clique_bank_project_exact _ valid (-30)).mpr
  refine ⟨fun v=>[0,2,7,9,4].contains v,?_⟩
  decide +kernel

#print axioms wide_kfive_reduction_control
#print axioms wide_kfive_helpers_control
#print axioms wide_kfive_feasible

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

