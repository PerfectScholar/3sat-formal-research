import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmBucketRoundNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmIntegratedJoint

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

def bucketJointCandidate (m : Model) (bs : Charges) : Bool :=
  let cs := groupMembers m bs
  decide (2≤cs.length) && bucketRoundSample (groupRamps m cs) bs==some true

def tryBucketJoint (p : ThresholdModel×Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if bucketJointCandidate m bs then some (generalJointModel m bs cs,jointThreshold m cs p.1.2)
  else none

theorem try_bucket_joint_exact {p : ThresholdModel×Nat} {out : ThresholdModel}
    (hit : tryBucketJoint p=some out) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1.1 s<p.1.2)↔
      ∃ s : Nat→Int,Ternary s ∧ energy out.1 s<out.2 := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  have passed : bucketJointCandidate m bs=true := by
    cases h : bucketJointCandidate m bs
    · change (if bucketJointCandidate m bs then _ else none)=some out at hit
      simp [h] at hit
    · rfl
  have eq : (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out := by
    change (if bucketJointCandidate m bs then _ else none)=some out at hit
    simpa [passed] using hit
  have checked : bucketRoundSample (groupRamps m cs) bs=some true := by
    simp only [bucketJointCandidate,Bool.and_eq_true] at passed
    exact beq_iff_eq.mp passed.2
  have fit := (bucket_round_sample_exact (primitive_base_labels_nodup m p.2) checked).mp rfl
  rw [← eq]
  exact general_joint_feasible (members_valid m bs (primitive_names m p.2)) fit p.1.2

def findBucketRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? (fun u=>bucketJointCandidate p.1 (primitiveBase p.1 u))

def autoBucketJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findBucketRoot p).bind fun u=>tryBucketJoint (p,u)

theorem auto_bucket_joint_exact {p out : ThresholdModel} (hit : autoBucketJoint p=some out) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2)↔
      ∃ s : Nat→Int,Ternary s ∧ energy out.1 s<out.2 := by
  cases h : findBucketRoot p with
  | none => simp [autoBucketJoint,h] at hit
  | some u =>
    exact try_bucket_joint_exact (by simpa [autoBucketJoint,h] using hit :
      tryBucketJoint (p,u)=some out)

theorem bucket_joint_candidate_from_integrated (m : Model) (u : Nat)
    (old : integratedJointCandidate m (primitiveBase m u)=true) :
    bucketJointCandidate m (primitiveBase m u)=true := by
  let bs := primitiveBase m u
  let cs := groupMembers m bs
  have nd := primitive_base_labels_nodup m u
  simp only [integratedJointCandidate,Bool.and_eq_true] at old
  have hit : integratedSampleCheck (groupRamps m cs) bs=some true := beq_iff_eq.mp old.2
  have check := bucket_round_sample_preserves nd (gap_prechecked_sample_preserves nd hit)
  simpa [bucketJointCandidate,bs,cs,check] using old.1

theorem try_bucket_joint_preserves {p : ThresholdModel×Nat} {out : ThresholdModel}
    (hit : tryIntegratedJoint p=some out) : tryBucketJoint p=some out := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  by_cases old : integratedJointCandidate m bs=true
  · have next := bucket_joint_candidate_from_integrated m p.2 old
    simpa [tryBucketJoint,m,bs,cs,next] using (show (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out from
      by simpa [tryIntegratedJoint,m,bs,cs,old] using hit)
  · simp [tryIntegratedJoint,m,bs,old] at hit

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

theorem bucket_joint_candidate_poly :
    ComputableInPolyTime (fun p : Model×Charges=>bucketJointCandidate p.1 p.2) G B := by
  let m := fst M Ds
  let bs := snd M Ds
  let cs := group_members_poly
  let rs := group_ramps_poly.comp (m.prod cs)
  let check := bucket_round_sample_poly.comp (rs.prod bs)
  exact bool_and' (binary_le' (const 2) (length_list_binary' cs))
    (beq check (const (encOut:=OB) (some true)))

theorem try_bucket_joint_poly : ComputableInPolyTime tryBucketJoint P O := by
  let ctx := fst H N
  let m := ctx.fst'
  let u := snd H N
  let bs := primitive_base_poly.comp (m.prod u)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let out := (general_joint_model_poly.comp (frame.prod cs)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod ctx.snd'))
  exact (bucket_joint_candidate_poly.comp frame).ite ((optionSome H).comp out) (const none)

theorem find_bucket_root_poly : ComputableInPolyTime findBucketRoot H (encOption N) := by
  let ctx := fst H N
  let u := snd H N
  let m := ctx.fst'
  let test := bucket_joint_candidate_poly.comp (m.prod (primitive_base_poly.comp (m.prod u)))
  exact findWithInput (test := fun (p : ThresholdModel) (u : Nat)=>bucketJointCandidate p.1 (primitiveBase p.1 u))
    (model_names_poly.comp (fst M I)) test

theorem auto_bucket_joint_poly : ComputableInPolyTime autoBucketJoint H O :=
  (optionElimWithInput (body := fun (p : ThresholdModel) (u : Nat)=>tryBucketJoint (p,u))
    find_bucket_root_poly (const none) try_bucket_joint_poly).of_enc_eq
    (fun p=>by cases h : findBucketRoot p <;> simp [autoBucketJoint,h])

#print axioms try_bucket_joint_exact
#print axioms auto_bucket_joint_exact
#print axioms bucket_joint_candidate_from_integrated
#print axioms try_bucket_joint_preserves
#print axioms auto_bucket_joint_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
