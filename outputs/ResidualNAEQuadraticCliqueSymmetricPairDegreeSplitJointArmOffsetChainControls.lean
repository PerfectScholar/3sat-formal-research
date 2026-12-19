import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetChainNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def offsetControlModel : Model :=
  ([(10,20),(11,100)], [((10,1),-2),((10,2),-4),((10,3),35),
    ((11,1),-2),((11,2),-4),((11,3),35)])

def offsetBadModel : Model := ([(10,3),(11,100)],offsetControlModel.2)

theorem offset_joint_model_controls :
    (tryOffsetJoint ((offsetControlModel,0),10)).isSome=true ∧
    (autoOffsetJoint (offsetControlModel,0)).isSome=true ∧
    (tryOffsetJoint ((offsetBadModel,0),10)).isSome=false := by decide

#print axioms offset_joint_model_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
