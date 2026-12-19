import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmStrictCurvatureModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev M := encPair Ds (encList encCoupling)
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev G := encPair M Ds
private abbrev H := encPair M I
private abbrev P := encPair H N
private abbrev O := encOption H

theorem strict_cap_poly : ComputableInPolyTime strictCap R U := by
  let n := unary_mul' (const 2) (unary_add' (length_list RR) (const 1))
  exact (unary_mul' n n).of_enc_eq (fun p => by simp [strictCap,pow_two])

theorem strict_check_poly :
    ComputableInPolyTime (fun p : Ramps × Charges => strictCheck p.1 p.2) (encPair R Ds) encBool := by
  let rs := fst R Ds
  let cap := strict_cap_poly.comp rs
  exact packed_chain_check_poly.comp ((rs.prod cap).prod (snd R Ds))

theorem strict_joint_candidate_poly :
    ComputableInPolyTime (fun p : Model × Charges => strictJointCandidate p.1 p.2) G encBool := by
  let bs := snd M Ds
  let cs := group_members_poly
  let rs := group_ramps_poly.comp ((fst M Ds).prod cs)
  let checked := strict_check_poly.comp (rs.prod bs)
  let positive := bne (slope_poly.comp rs) (const 0)
  exact bool_and' (bool_and' (binary_le' (const 2) (length_list_binary' cs)) positive) checked

theorem try_strict_joint_poly : ComputableInPolyTime tryStrictJoint P O := by
  let ctx := fst H N
  let m := ctx.fst'
  let u := snd H N
  let bs := primitive_base_poly.comp (m.prod u)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let out := (general_joint_model_poly.comp (frame.prod cs)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod ctx.snd'))
  exact (strict_joint_candidate_poly.comp frame).ite ((optionSome H).comp out) (const none)

theorem find_strict_root_poly : ComputableInPolyTime findStrictRoot H (encOption N) := by
  let ctx := fst H N
  let u := snd H N
  let m := ctx.fst'
  let test := strict_joint_candidate_poly.comp (m.prod (primitive_base_poly.comp (m.prod u)))
  exact findWithInput (test := fun (p : ThresholdModel) u => strictJointCandidate p.1 (primitiveBase p.1 u))
    (model_names_poly.comp (fst M I)) test

theorem auto_strict_joint_poly : ComputableInPolyTime autoStrictJoint H O :=
  (optionElimWithInput (body := fun p u => tryStrictJoint (p,u)) find_strict_root_poly (const none)
    try_strict_joint_poly).of_enc_eq (fun p => by cases h : findStrictRoot p <;> simp [autoStrictJoint,h])

private def strictModel : Model :=
  ([(10,0),(11,4),(12,8),(1,79)],
    [((10,1),2),((10,2),2),((10,3),1),
     ((11,1),4),((11,2),4),((11,3),2),
     ((12,1),4),((12,2),4),((12,3),2)])

theorem strict_controls :
    strictCheck [(0,1),(2,2),(4,2)] [(1,2),(2,2),(3,1)]=true ∧
    strictCheck [(0,1),(2,2),(4,3)] [(1,2),(2,2),(3,1)]=false ∧
    strictCheck [(0,1)] [(1,1),(2,2),(3,4),(4,8),(5,16),(6,32)]=false ∧
    (tryStrictJoint ((strictModel,0),10)).isSome=true ∧
    (autoStrictJoint (strictModel,0)).isSome=true ∧
    (((tryStrictJoint ((strictModel,0),10)).map (fun out => out.1.1.headD (0,0))).getD (0,0))=(1,79) := by decide

#print axioms strict_cap_poly
#print axioms strict_check_poly
#print axioms auto_strict_joint_poly
#print axioms strict_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

