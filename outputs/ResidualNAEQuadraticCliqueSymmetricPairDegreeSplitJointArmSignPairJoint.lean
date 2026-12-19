import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairSample
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHybridJoint

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

def signPairJointCandidate (m : Model) (bs : Charges) : Bool :=
  let cs := groupMembers m bs
  decide (0<cs.length) && signPairSampleCheck (groupRamps m cs) bs

theorem sign_pair_joint_candidate_exact (m : Model) (u : Nat) :
    signPairJointCandidate m (primitiveBase m u)=true↔
      0<(groupMembers m (primitiveBase m u)).length ∧
        SampleFits (groupRamps m (groupMembers m (primitiveBase m u))) (primitiveBase m u) := by
  unfold signPairJointCandidate
  rw [Bool.and_eq_true,decide_eq_true_eq,sign_pair_sample_exact (primitive_base_labels_nodup m u)]

def trySignPairJoint (p : ThresholdModel×Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if signPairJointCandidate m bs then some (generalJointModel m bs cs,jointThreshold m cs p.1.2)
  else none

theorem try_sign_pair_joint_output {p : ThresholdModel×Nat} {out : ThresholdModel}
    (hit : trySignPairJoint p=some out) :
    let m := p.1.1
    let bs := primitiveBase m p.2
    let cs := groupMembers m bs
    0<cs.length ∧ SampleFits (groupRamps m cs) bs ∧ out=(generalJointModel m bs cs,jointThreshold m cs p.1.2) := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  by_cases passed : signPairJointCandidate m bs=true
  · have h := (sign_pair_joint_candidate_exact m p.2).mp passed
    have eq : (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out := by
      simpa [trySignPairJoint,m,bs,cs,passed] using hit
    exact ⟨h.1,h.2,eq.symm⟩
  · simp [trySignPairJoint,m,bs,passed] at hit

theorem try_sign_pair_joint_exact {p : ThresholdModel×Nat} {out : ThresholdModel}
    (hit : trySignPairJoint p=some out) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1.1 s<p.1.2)↔
      ∃ s : Nat→Int,Ternary s ∧ energy out.1 s<out.2 := by
  obtain ⟨_,fit,eq⟩ := try_sign_pair_joint_output hit
  rw [eq]
  exact general_joint_feasible (members_valid p.1.1 _ (primitive_names p.1.1 p.2)) fit p.1.2

def findSignPairRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? (fun u=>signPairJointCandidate p.1 (primitiveBase p.1 u))

def autoSignPairJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findSignPairRoot p).bind fun u=>trySignPairJoint (p,u)

theorem auto_sign_pair_joint_exact {p out : ThresholdModel} (hit : autoSignPairJoint p=some out) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2)↔
      ∃ s : Nat→Int,Ternary s ∧ energy out.1 s<out.2 := by
  cases h : findSignPairRoot p with
  | none => simp [autoSignPairJoint,h] at hit
  | some u => exact try_sign_pair_joint_exact (by simpa [autoSignPairJoint,h] using hit :
      trySignPairJoint (p,u)=some out)

theorem find_sign_pair_root_none_exact (p : ThresholdModel) :
    findSignPairRoot p=none↔
      ∀ u∈modelNames p.1, ¬(0<(groupMembers p.1 (primitiveBase p.1 u)).length ∧
        SampleFits (groupRamps p.1 (groupMembers p.1 (primitiveBase p.1 u))) (primitiveBase p.1 u)) := by
  rw [findSignPairRoot,List.find?_eq_none]
  constructor
  · intro no u mem qualifies
    exact no u mem ((sign_pair_joint_candidate_exact p.1 u).mpr qualifies)
  · intro no u mem yes
    exact no u mem ((sign_pair_joint_candidate_exact p.1 u).mp yes)

theorem auto_sign_pair_joint_none_exact (p : ThresholdModel) :
    autoSignPairJoint p=none↔ findSignPairRoot p=none := by
  cases h : findSignPairRoot p with
  | none => simp [autoSignPairJoint,h]
  | some u =>
    have passed : signPairJointCandidate p.1 (primitiveBase p.1 u)=true :=
      List.find?_some (p:=fun v : Nat=>signPairJointCandidate p.1 (primitiveBase p.1 v)) h
    simp [autoSignPairJoint,h,trySignPairJoint,passed]

theorem sign_pair_joint_candidate_from_hybrid (m : Model) (u : Nat)
    (old : hybridJointCandidate m (primitiveBase m u)=true) :
    signPairJointCandidate m (primitiveBase m u)=true := by
  simp only [hybridJointCandidate,Bool.and_eq_true,decide_eq_true_eq] at old
  have fit := (normalized_hybrid_sample_exact (primitive_base_labels_nodup m u)
    (beq_iff_eq.mp old.2)).mp rfl
  exact (sign_pair_joint_candidate_exact m u).mpr ⟨by omega,fit⟩

theorem try_sign_pair_joint_preserves {p : ThresholdModel×Nat} {out : ThresholdModel}
    (hit : tryHybridJoint p=some out) : trySignPairJoint p=some out := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  by_cases old : hybridJointCandidate m bs=true
  · have next := sign_pair_joint_candidate_from_hybrid m p.2 old
    simpa [trySignPairJoint,m,bs,cs,next] using (show (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out from
      by simpa [tryHybridJoint,m,bs,cs,old] using hit)
  · simp [tryHybridJoint,m,bs,old] at hit

#print axioms sign_pair_joint_candidate_exact
#print axioms try_sign_pair_joint_exact
#print axioms auto_sign_pair_joint_exact
#print axioms find_sign_pair_root_none_exact
#print axioms auto_sign_pair_joint_none_exact
#print axioms try_sign_pair_joint_preserves

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
