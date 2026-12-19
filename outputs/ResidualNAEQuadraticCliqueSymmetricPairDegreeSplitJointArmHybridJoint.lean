import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmNormalizedHybrid
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmBucketJoint

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

def hybridJointCandidate (m : Model) (bs : Charges) : Bool :=
  let cs := groupMembers m bs
  decide (2≤cs.length) && normalizedHybridSample (groupRamps m cs) bs==some true

def tryHybridJoint (p : ThresholdModel×Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if hybridJointCandidate m bs then some (generalJointModel m bs cs,jointThreshold m cs p.1.2)
  else none

theorem try_hybrid_joint_exact {p : ThresholdModel×Nat} {out : ThresholdModel}
    (hit : tryHybridJoint p=some out) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1.1 s<p.1.2)↔
      ∃ s : Nat→Int,Ternary s ∧ energy out.1 s<out.2 := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  have passed : hybridJointCandidate m bs=true := by
    cases h : hybridJointCandidate m bs
    · change (if hybridJointCandidate m bs then _ else none)=some out at hit
      simp [h] at hit
    · rfl
  have eq : (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out := by
    change (if hybridJointCandidate m bs then _ else none)=some out at hit
    simpa [passed] using hit
  have checked : normalizedHybridSample (groupRamps m cs) bs=some true := by
    simp only [hybridJointCandidate,Bool.and_eq_true] at passed
    exact beq_iff_eq.mp passed.2
  have fit := (normalized_hybrid_sample_exact (primitive_base_labels_nodup m p.2) checked).mp rfl
  rw [← eq]
  exact general_joint_feasible (members_valid m bs (primitive_names m p.2)) fit p.1.2

def findHybridRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? (fun u=>hybridJointCandidate p.1 (primitiveBase p.1 u))

def autoHybridJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findHybridRoot p).bind fun u=>tryHybridJoint (p,u)

theorem auto_hybrid_joint_exact {p out : ThresholdModel} (hit : autoHybridJoint p=some out) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2)↔
      ∃ s : Nat→Int,Ternary s ∧ energy out.1 s<out.2 := by
  cases h : findHybridRoot p with
  | none => simp [autoHybridJoint,h] at hit
  | some u =>
    exact try_hybrid_joint_exact (by simpa [autoHybridJoint,h] using hit :
      tryHybridJoint (p,u)=some out)

theorem hybrid_joint_candidate_from_bucket (m : Model) (u : Nat)
    (old : bucketJointCandidate m (primitiveBase m u)=true) :
    hybridJointCandidate m (primitiveBase m u)=true := by
  let bs := primitiveBase m u
  let cs := groupMembers m bs
  have nd := primitive_base_labels_nodup m u
  simp only [bucketJointCandidate,Bool.and_eq_true] at old
  have hit : bucketRoundSample (groupRamps m cs) bs=some true := beq_iff_eq.mp old.2
  have fit := (bucket_round_sample_exact nd hit).mp rfl
  have oldMoment := bucket_moment_sample_preserves nd hit
  have offsetHit : offsetMomentSample (groupRamps m cs) bs=some true := by
    cases h : firstHeadDecision (offsetMomentResults (groupRamps m cs) bs) with
    | none => simpa [offsetMomentSample,h] using oldMoment
    | some b =>
      have eq := (offset_moment_result_exact nd (first_head_decision_mem h)).mpr fit
      simp [offsetMomentSample,h,eq]
  have check := normalized_hybrid_preserves nd (offset_hybrid_preserves nd offsetHit)
  simpa [hybridJointCandidate,bs,cs,check] using old.1

theorem try_hybrid_joint_preserves {p : ThresholdModel×Nat} {out : ThresholdModel}
    (hit : tryBucketJoint p=some out) : tryHybridJoint p=some out := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  by_cases old : bucketJointCandidate m bs=true
  · have next := hybrid_joint_candidate_from_bucket m p.2 old
    simpa [tryHybridJoint,m,bs,cs,next] using (show (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out from
      by simpa [tryBucketJoint,m,bs,cs,old] using hit)
  · simp [tryBucketJoint,m,bs,old] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev OB := encOption B
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev Ws := encList encCoupling
private abbrev M := encPair Ds Ws
private abbrev G := encPair M Ds
private abbrev H := encPair M I
private abbrev P := encPair H N
private abbrev O := encOption H

theorem hybrid_joint_candidate_poly :
    ComputableInPolyTime (fun p : Model×Charges=>hybridJointCandidate p.1 p.2) G B := by
  let m := fst M Ds
  let bs := snd M Ds
  let cs := group_members_poly
  let rs := group_ramps_poly.comp (m.prod cs)
  let check := normalized_hybrid_sample_poly.comp (rs.prod bs)
  exact bool_and' (binary_le' (const 2) (length_list_binary' cs))
    (beq check (const (encOut:=OB) (some true)))

theorem try_hybrid_joint_poly : ComputableInPolyTime tryHybridJoint P O := by
  let ctx := fst H N
  let m := ctx.fst'
  let u := snd H N
  let bs := primitive_base_poly.comp (m.prod u)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let out := (general_joint_model_poly.comp (frame.prod cs)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod ctx.snd'))
  exact (hybrid_joint_candidate_poly.comp frame).ite ((optionSome H).comp out) (const none)

theorem find_hybrid_root_poly : ComputableInPolyTime findHybridRoot H (encOption N) := by
  let ctx := fst H N
  let u := snd H N
  let m := ctx.fst'
  let test := hybrid_joint_candidate_poly.comp (m.prod (primitive_base_poly.comp (m.prod u)))
  exact findWithInput (test := fun (p : ThresholdModel) (u : Nat)=>hybridJointCandidate p.1 (primitiveBase p.1 u))
    (model_names_poly.comp (fst M I)) test

theorem auto_hybrid_joint_poly : ComputableInPolyTime autoHybridJoint H O :=
  (optionElimWithInput (body := fun (p : ThresholdModel) (u : Nat)=>tryHybridJoint (p,u))
    find_hybrid_root_poly (const none) try_hybrid_joint_poly).of_enc_eq
    (fun p=>by cases h : findHybridRoot p <;> simp [autoHybridJoint,h])

#print axioms try_hybrid_joint_exact
#print axioms auto_hybrid_joint_exact
#print axioms hybrid_joint_candidate_from_bucket
#print axioms try_hybrid_joint_preserves
#print axioms auto_hybrid_joint_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
