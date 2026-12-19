import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAnchoredFeedbackRun

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

-- A cyclic implication bank models three compatible binary denials.
-- This control concerns the consequence combiner, independently of report discovery.
def implicationCycle : CNF Nat :=
  [[(0,false)],[(1,false),(2,true)],[(2,false),(3,true)],[(3,false),(1,true)]]

theorem implication_cycle_joint :
    TwoSAT.solve implicationCycle=true ∧ anchorPinOffer implicationCycle (1,3)=[((1,3),false)] := by
  decide +kernel

theorem implication_cycle_separate :
    anchorPinOffer [[(0,false)],[(1,false),(2,true)]] (1,3)=[] ∧
    anchorPinOffer [[(0,false)],[(2,false),(3,true)]] (1,3)=[] ∧
    anchorPinOffer [[(0,false)],[(3,false),(1,true)]] (1,3)=[] := by
  decide +kernel

#print axioms implication_cycle_joint
#print axioms implication_cycle_separate

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

