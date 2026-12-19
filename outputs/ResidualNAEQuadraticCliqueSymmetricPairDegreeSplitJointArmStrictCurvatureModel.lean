import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmStrictCurvatureWidth
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDerivativeModelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective

set_option maxHeartbeats 3500000

def strictCap (rs : Ramps) : Nat := (2*(rs.length+1))^2

def strictCheck (rs : Ramps) (bs : Charges) : Bool :=
  packedChainCheck rs (strictCap rs) bs

theorem strict_check_sound {rs : Ramps} {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    (passed : strictCheck rs bs=true) : SampleFits rs bs :=
  packed_chain_sound unique passed

theorem strict_check_exact {rs : Ramps} {bs : Charges} (positive : 0 < slope rs)
    (unique : (bs.map Prod.fst).Nodup) : strictCheck rs bs=true ↔ SampleFits rs bs :=
  ⟨strict_check_sound unique,fun fit => packed_chain_complete unique (strict_curvature_width positive unique fit) fit⟩

def strictJointCandidate (m : Model) (bs : Charges) : Bool :=
  let cs := groupMembers m bs
  let rs := groupRamps m cs
  decide (2 ≤ cs.length) && (slope rs != 0) && strictCheck rs bs

def tryStrictJoint (p : ThresholdModel × Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if strictJointCandidate m bs then some (generalJointModel m bs cs,jointThreshold m cs p.1.2) else none

theorem strict_candidate_exact {m : Model} {bs : Charges} (unique : (bs.map Prod.fst).Nodup) :
    strictJointCandidate m bs=true ↔
      2 ≤ (groupMembers m bs).length ∧ 0 < slope (groupRamps m (groupMembers m bs)) ∧
        SampleFits (groupRamps m (groupMembers m bs)) bs := by
  let rs := groupRamps m (groupMembers m bs)
  change (decide (2 ≤ (groupMembers m bs).length) && (slope rs != 0) && strictCheck rs bs)=true ↔
    2 ≤ (groupMembers m bs).length ∧ 0 < slope rs ∧ SampleFits rs bs
  constructor
  · intro passed
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at passed
    exact ⟨passed.1.1,Nat.pos_of_ne_zero passed.1.2,strict_check_sound unique passed.2⟩
  · rintro ⟨enough,positive,fit⟩
    have closed := (strict_check_exact positive unique).mpr fit
    simp [enough,show slope rs≠0 from Nat.ne_of_gt positive,closed]

theorem try_strict_joint_exact {p : ThresholdModel × Nat} {out : ThresholdModel} (hit : tryStrictJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1.1 s < p.1.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  have passed : strictJointCandidate m bs=true := by
    cases h : strictJointCandidate m bs
    · change (if strictJointCandidate m bs then _ else none)=some out at hit
      simp [h] at hit
    · rfl
  have e : (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out := by
    change (if strictJointCandidate m bs then _ else none)=some out at hit
    simpa [passed] using hit
  have fit := ((strict_candidate_exact (primitive_base_labels_nodup m p.2)).mp passed).2.2
  rw [← e]
  exact general_joint_feasible (members_valid m bs (primitive_names m p.2)) fit p.1.2

def findStrictRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? fun u => strictJointCandidate p.1 (primitiveBase p.1 u)

def autoStrictJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findStrictRoot p).bind fun u => tryStrictJoint (p,u)

theorem auto_strict_joint_exact {p out : ThresholdModel} (hit : autoStrictJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1 s < p.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  cases h : findStrictRoot p with
  | none => simp [autoStrictJoint,h] at hit
  | some u => exact try_strict_joint_exact (by simpa [autoStrictJoint,h] using hit : tryStrictJoint (p,u)=some out)

#print axioms strict_check_exact
#print axioms strict_candidate_exact
#print axioms auto_strict_joint_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

