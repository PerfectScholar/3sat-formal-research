import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmIntegratedChain

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

def integratedJointCandidate (m : Model) (bs : Charges) : Bool :=
  let cs := groupMembers m bs
  decide (2≤cs.length) && integratedSampleCheck (groupRamps m cs) bs==some true

def tryIntegratedJoint (p : ThresholdModel×Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if integratedJointCandidate m bs then
    some (generalJointModel m bs cs,jointThreshold m cs p.1.2) else none

theorem try_integrated_joint_exact {p : ThresholdModel×Nat} {out : ThresholdModel}
    (hit : tryIntegratedJoint p=some out) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1.1 s<p.1.2)↔
      ∃ s : Nat→Int,Ternary s ∧ energy out.1 s<out.2 := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  have passed : integratedJointCandidate m bs=true := by
    cases h : integratedJointCandidate m bs
    · change (if integratedJointCandidate m bs then _ else none)=some out at hit
      simp [h] at hit
    · rfl
  have eq : (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out := by
    change (if integratedJointCandidate m bs then _ else none)=some out at hit
    simpa [passed] using hit
  have checked : integratedSampleCheck (groupRamps m cs) bs=some true := by
    simp only [integratedJointCandidate,Bool.and_eq_true] at passed
    exact beq_iff_eq.mp passed.2
  have fit := (integrated_sample_check_exact (primitive_base_labels_nodup m p.2) checked).mp rfl
  rw [← eq]
  exact general_joint_feasible (members_valid m bs (primitive_names m p.2)) fit p.1.2

def findIntegratedRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? (fun u=>integratedJointCandidate p.1 (primitiveBase p.1 u))

def autoIntegratedJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findIntegratedRoot p).bind fun u=>tryIntegratedJoint (p,u)

theorem auto_integrated_joint_exact {p out : ThresholdModel} (hit : autoIntegratedJoint p=some out) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2)↔
      ∃ s : Nat→Int,Ternary s ∧ energy out.1 s<out.2 := by
  cases h : findIntegratedRoot p with
  | none => simp [autoIntegratedJoint,h] at hit
  | some u =>
    exact try_integrated_joint_exact (by simpa [autoIntegratedJoint,h] using hit :
      tryIntegratedJoint (p,u)=some out)

theorem integrated_joint_candidate_from_offset (m : Model) (u : Nat)
    (old : offsetJointCandidate m (primitiveBase m u)=true) :
    integratedJointCandidate m (primitiveBase m u)=true := by
  let bs := primitiveBase m u
  let cs := groupMembers m bs
  simp only [offsetJointCandidate,Bool.and_eq_true] at old
  have passed := integrated_sample_from_offset (primitive_base_labels_nodup m u) old.2
  simpa [integratedJointCandidate,bs,cs,passed] using old.1

theorem integrated_joint_controls :
    integratedSampleCheck [(20,1)] [(1,-2),(2,-4),(3,35)] = some true ∧
    integratedSampleCheck [(4,1)] [(0,2),(1,3)] = some false := by decide

#print axioms try_integrated_joint_exact
#print axioms auto_integrated_joint_exact
#print axioms integrated_joint_candidate_from_offset
#print axioms integrated_joint_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
