import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetChain
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetHeadNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDerivativeModelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev Ns := encList N
private abbrev OB := encOption B
private abbrev A := encPair (encPair R D) Ds
private abbrev T := encPair R Ds
private abbrev Tail := encPair D Ds
private abbrev Ws := encList encCoupling
private abbrev M := encPair Ds Ws
private abbrev G := encPair M Ds
private abbrev H := encPair M I
private abbrev P := encPair H N
private abbrev O := encOption H

theorem head_scales_poly : ComputableInPolyTime headScales R Ns := by
  let first := map (fst N N)
  let twice := map (binary_mul' (const (encOut := N) 2) (fst N N))
  exact cons' (const 1) (listAppend' first twice)

theorem multi_offset_head_poly :
    ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>multiOffsetHead p.1.1 p.1.2 p.2) A OB := by
  let ctx := fst A N
  let row := snd A N
  let test := offset_head_search_poly.comp ((ctx.fst'.prod row).prod ctx.snd')
  let scales := head_scales_poly.comp (fst (encPair R D) Ds).fst'
  exact first_head_decision_poly.comp
    (mapWithInput (f := fun (p : (Ramps×(Nat×Int))×Charges) (k : Nat)=>
      offsetHeadSearch p.1.1 p.1.2 k p.2) scales test)

private theorem offset_tails_poly :
    ComputableInPolyTime (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails (α := Nat×Int))
      Ds (encList Tail) := by
  let ix := encPair D U
  let f := fst Ds ix
  let i := snd Ds ix
  let drop := listDropWithInput f (unary_add' i.snd' (const 1))
  exact mapWithInput (f := fun (ds : Charges) (t : (Nat×Int)×Nat)=>(t.1,ds.drop (t.2+1)))
    (zipIdx D) (i.fst'.prod drop)

theorem offset_chain_pass_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>offsetChainPass p.1 p.2) T B := by
  let ctx := fst T Tail
  let row := snd T Tail
  let head := multi_offset_head_poly.comp ((ctx.fst'.prod row.fst').prod row.snd')
  let test := beq head (const (encOut := OB) (some true))
  exact allWithInput (test := fun (p : Ramps×Charges) (d : (Nat×Int)×Charges)=>
    offsetHeadPass p.1 d.1 d.2) (offset_tails_poly.comp (snd R Ds)) test

theorem offset_joint_candidate_poly :
    ComputableInPolyTime (fun p : Model×Charges=>offsetJointCandidate p.1 p.2) G B := by
  let m := fst M Ds
  let bs := snd M Ds
  let cs := group_members_poly
  let rs := group_ramps_poly.comp (m.prod cs)
  let checked := offset_chain_pass_poly.comp (rs.prod bs)
  exact bool_and' (binary_le' (const 2) (length_list_binary' cs)) checked

theorem try_offset_joint_poly : ComputableInPolyTime tryOffsetJoint P O := by
  let ctx := fst H N
  let m := ctx.fst'
  let u := snd H N
  let bs := primitive_base_poly.comp (m.prod u)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let out := (general_joint_model_poly.comp (frame.prod cs)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod ctx.snd'))
  exact (offset_joint_candidate_poly.comp frame).ite ((optionSome H).comp out) (const none)

theorem find_offset_root_poly : ComputableInPolyTime findOffsetRoot H (encOption N) := by
  let ctx := fst H N
  let u := snd H N
  let m := ctx.fst'
  let test := offset_joint_candidate_poly.comp (m.prod (primitive_base_poly.comp (m.prod u)))
  exact findWithInput (test := fun (p : ThresholdModel) (u : Nat)=>offsetJointCandidate p.1 (primitiveBase p.1 u))
    (model_names_poly.comp (fst M I)) test

theorem auto_offset_joint_poly : ComputableInPolyTime autoOffsetJoint H O :=
  (optionElimWithInput (body := fun (p : ThresholdModel) (u : Nat)=>tryOffsetJoint (p,u))
    find_offset_root_poly (const none) try_offset_joint_poly).of_enc_eq
    (fun p=>by cases h : findOffsetRoot p <;> simp [autoOffsetJoint,h])

#print axioms multi_offset_head_poly
#print axioms offset_chain_pass_poly
#print axioms auto_offset_joint_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
