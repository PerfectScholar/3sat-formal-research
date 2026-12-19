import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThresholdScopeNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 500000
set_option maxRecDepth 16000

def thresholdPositiveControl : ThresholdModel :=
  (([(0,1),(1,1)],[((0,1),-3)]),0)

theorem threshold_positive_control_initial :
    scopeClosure thresholdPositiveControl.1=[] := by decide

theorem threshold_positive_control_seed :
    thresholdScopeSeed thresholdPositiveControl=[0,1] := by decide

theorem threshold_positive_control_full :
    thresholdScopeComplete thresholdPositiveControl=true := by decide

theorem threshold_positive_control_feasible :
    ∃ s : Nat→Int,Ternary s ∧ energy thresholdPositiveControl.1 s<thresholdPositiveControl.2 := by
  refine ⟨fun _=>1,by intro i; simp,?_⟩
  decide

#print axioms threshold_positive_control_initial
#print axioms threshold_positive_control_seed
#print axioms threshold_positive_control_full
#print axioms threshold_positive_control_feasible

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
