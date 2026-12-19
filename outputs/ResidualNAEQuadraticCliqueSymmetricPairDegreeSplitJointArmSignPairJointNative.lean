import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairJointSupport
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairSampleNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime signPairSampleCheck

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev Ws := encList encCoupling
private abbrev M := encPair Ds Ws
private abbrev G := encPair M Ds
private abbrev H := encPair M I
private abbrev P := encPair H N
private abbrev O := encOption H

theorem sign_pair_joint_candidate_poly :
    ComputableInPolyTime (fun p : Model×Charges=>signPairJointCandidate p.1 p.2) G B := by
  let m := fst M Ds
  let bs := snd M Ds
  let cs := group_members_poly
  let rs := group_ramps_poly.comp (m.prod cs)
  let check := sign_pair_sample_check_poly.comp (rs.prod bs)
  exact bool_and' (binary_lt' (const 0) (length_list_binary' cs)) check

attribute [local irreducible] signPairJointCandidate

theorem try_sign_pair_joint_poly : ComputableInPolyTime trySignPairJoint P O := by
  let ctx := fst H N
  let m := ctx.fst'
  let u := snd H N
  let bs := primitive_base_poly.comp (m.prod u)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let out := (general_joint_model_poly.comp (frame.prod cs)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod ctx.snd'))
  exact (sign_pair_joint_candidate_poly.comp frame).ite ((optionSome H).comp out) (const none)

theorem find_sign_pair_root_poly : ComputableInPolyTime findSignPairRoot H (encOption N) := by
  let ctx := fst H N
  let u := snd H N
  let m := ctx.fst'
  let test := sign_pair_joint_candidate_poly.comp (m.prod (primitive_base_poly.comp (m.prod u)))
  exact findWithInput (test:=fun (p : ThresholdModel) (u : Nat)=>signPairJointCandidate p.1 (primitiveBase p.1 u))
    (model_names_poly.comp (fst M I)) test

theorem auto_sign_pair_joint_poly : ComputableInPolyTime autoSignPairJoint H O :=
  (optionElimWithInput (body:=fun (p : ThresholdModel) (u : Nat)=>trySignPairJoint (p,u))
    find_sign_pair_root_poly (const none) try_sign_pair_joint_poly).of_enc_eq
    (fun p=>by cases h : findSignPairRoot p <;> simp [autoSignPairJoint,h])

#print axioms sign_pair_joint_candidate_poly
#print axioms auto_sign_pair_joint_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
