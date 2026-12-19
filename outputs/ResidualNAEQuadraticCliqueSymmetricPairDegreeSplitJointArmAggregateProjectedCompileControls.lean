import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateProjectedCompileNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

def tetraSharedBank : CliqueBank :=
  [([3,6,0,1],1),([0,2,4,7],2),([1,2,5,8],3),([3,4,5,9],4)]

def tetraSharedEnergy : Energy := (-20,cliqueBankRows tetraSharedBank)

theorem tetra_shared_projection_reduces :
    sharpAggregateDecide tetraSharedEnergy=none ∧
    (aggregateProjectedReduce tetraSharedEnergy).isSome=true ∧
    ((aggregateProjectedReduce tetraSharedEnergy).map (fun q=>q.2.length))=some 12 := by decide +kernel

theorem tetra_shared_projected_accepts :
    (aggregateProjectedReduce tetraSharedEnergy).bind sharpAggregateDecide=some true := by decide +kernel

theorem tetra_shared_projected_solved : projectedAggregateDecide tetraSharedEnergy=some true := by
  cases h : aggregateProjectedReduce tetraSharedEnergy with
  | none =>
    have bad := tetra_shared_projected_accepts
    simp [h] at bad
  | some r =>
    have hit : sharpAggregateDecide r=some true := by simpa [h] using tetra_shared_projected_accepts
    have new : sharpUnifiedDecide r=some true := aggregate_oracle_preserves_new hit
    simp [projectedAggregateDecide,h,new]

#print axioms tetra_shared_projection_reduces
#print axioms tetra_shared_projected_accepts
#print axioms tetra_shared_projected_solved

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

