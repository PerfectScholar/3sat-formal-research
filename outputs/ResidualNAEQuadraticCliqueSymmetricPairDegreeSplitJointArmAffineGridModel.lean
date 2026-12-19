import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAffineGridCheck

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

def affineGridJointCandidate (m : Model) (bs : Charges) : Bool :=
  let cs := groupMembers m bs
  decide (2≤cs.length) && affineGridSearch (groupRamps m cs) bs

def tryAffineGridJoint (p : ThresholdModel × Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if affineGridJointCandidate m bs then some (generalJointModel m bs cs,jointThreshold m cs p.1.2) else none

theorem try_affine_grid_joint_exact {p : ThresholdModel × Nat} {out : ThresholdModel}
    (hit : tryAffineGridJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1.1 s < p.1.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  have passed : affineGridJointCandidate m bs=true := by
    cases h : affineGridJointCandidate m bs
    · change (if affineGridJointCandidate m bs then _ else none)=some out at hit
      simp [h] at hit
    · rfl
  have e : (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out := by
    change (if affineGridJointCandidate m bs then _ else none)=some out at hit
    simpa [passed] using hit
  change (decide (2≤cs.length) && affineGridSearch (groupRamps m cs) bs)=true at passed
  simp only [Bool.and_eq_true,decide_eq_true_eq] at passed
  have fit := affine_grid_search_sound (primitive_base_labels_nodup m p.2) passed.2
  rw [← e]
  exact general_joint_feasible (members_valid m bs (primitive_names m p.2)) fit p.1.2

def findAffineGridRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? fun u => affineGridJointCandidate p.1 (primitiveBase p.1 u)

def autoAffineGridJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findAffineGridRoot p).bind fun u => tryAffineGridJoint (p,u)

theorem auto_affine_grid_joint_exact {p out : ThresholdModel} (hit : autoAffineGridJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1 s < p.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  cases h : findAffineGridRoot p with
  | none => simp [autoAffineGridJoint,h] at hit
  | some u =>
    exact try_affine_grid_joint_exact (by simpa [autoAffineGridJoint,h] using hit : tryAffineGridJoint (p,u)=some out)

private def affineExample : Model :=
  ([(10,9),(11,11),(12,29),(13,31),(14,49),(15,51),(1,89)],
    [((10,1),20),((10,2),20),((10,3),21),
     ((11,1),20),((11,2),20),((11,3),21),
     ((12,1),20),((12,2),20),((12,3),21),
     ((13,1),20),((13,2),20),((13,3),21),
     ((14,1),20),((14,2),20),((14,3),21),
     ((15,1),20),((15,2),20),((15,3),21)])

theorem affine_model_controls :
    (tryCenteredJoint ((affineExample,0),10)).isNone=true ∧
    (tryAffineGridJoint ((affineExample,0),10)).isSome=true ∧
    (autoAffineGridJoint (affineExample,0)).isSome=true ∧
    (((tryAffineGridJoint ((affineExample,0),10)).map (fun out => out.1.1.headD (0,0))).getD (0,0))=(1,89) := by
  decide

#print axioms auto_affine_grid_joint_exact
#print axioms affine_model_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

