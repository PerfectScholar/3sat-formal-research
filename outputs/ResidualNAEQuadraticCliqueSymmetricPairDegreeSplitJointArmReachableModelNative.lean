import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmReachableModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev K := encKey
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev M := encPair Ds Ws
private abbrev Rmp := encPair N N
private abbrev Rmps := encList Rmp
private abbrev Is := encList I
private abbrev R := encPair Rmps Is
private abbrev G := encPair M Ds
private abbrev J := encPair G Ds
private abbrev H := encPair M I
private abbrev P := encPair H N

theorem integral_slope_poly : ComputableInPolyTime (fun p : ReachRequest => integralSlope p.1 p.2) R N := by
  let num := intBin_natAbs.comp square_num_poly
  let r := field_limit_poly.comp (snd Rmps Is)
  exact (binary_div' num (binary_mul' r r)).of_enc_eq (fun p => by simp [integralSlope,pow_two])

theorem reach_data_poly :
    ComputableInPolyTime (fun p : (Model × Charges) × Members => reachData p.1.1 p.1.2 p.2) J R := by
  let frame := fst G Ds
  let cs := snd G Ds
  let input := group_input_poly.comp (frame.fst'.prod cs)
  let coeffs := (map (snd N I)).comp frame.snd'
  exact (normalized_ramps_poly.comp input).prod coeffs

theorem reachable_joint_model_poly :
    ComputableInPolyTime (fun p : (Model × Charges) × Members => reachableJointModel p.1.1 p.1.2 p.2) J M := by
  let g := fst G Ds
  let cs := snd G Ds
  let cleared := clear_model_poly.comp (g.fst'.prod (group_names_poly.comp cs))
  let q := integral_slope_poly.comp reach_data_poly
  let patch := square_rows_poly.comp (g.snd'.prod q)
  exact cleared.fst'.prod (listAppend' cleared.snd' patch)

theorem reachable_joint_candidate_poly :
    ComputableInPolyTime (fun p : Model × Charges => reachableJointCandidate p.1 p.2) G B := by
  let bs := snd M Ds
  let cs := group_members_poly
  let data := reach_data_poly.comp ((id' (encIn := G)).prod cs)
  let closed := reachable_check_poly.comp data
  let primitive := beq (base_divisor_poly.comp bs) (const 1)
  exact bool_and' (bool_and' (binary_le' (const 2) (length_list_binary' cs)) primitive) closed

theorem try_reachable_joint_poly : ComputableInPolyTime tryReachableJoint P (encOption H) := by
  let p := fst H N
  let u := snd H N
  let m := p.fst'
  let bs := primitive_base_poly.comp (m.prod u)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let out := (reachable_joint_model_poly.comp (frame.prod cs)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod p.snd'))
  exact (reachable_joint_candidate_poly.comp frame).ite ((optionSome H).comp out) (const none)

theorem find_reachable_root_poly : ComputableInPolyTime findReachableRoot H (encOption N) := by
  let ctx := fst H N
  let u := snd H N
  let m := ctx.fst'
  let candidate := reachable_joint_candidate_poly.comp (m.prod (primitive_base_poly.comp (m.prod u)))
  exact findWithInput (test := fun (p : ThresholdModel) u => reachableJointCandidate p.1 (primitiveBase p.1 u))
    (model_names_poly.comp (fst M I)) candidate

theorem auto_reachable_joint_poly : ComputableInPolyTime autoReachableJoint H (encOption H) :=
  (optionElimWithInput (body := fun p u => tryReachableJoint (p,u)) find_reachable_root_poly (const none) try_reachable_joint_poly).of_enc_eq
    (fun p => by cases h : findReachableRoot p <;> simp [autoReachableJoint,h])

private def sparse : Model :=
  ([(10,0),(11,6),(12,9),(13,20),(1,50)], [((10,1),4),((10,2),10),
    ((11,1),6),((11,2),15),((12,1),6),((12,2),15),((13,1),8),((13,2),20)])

private def near : Model :=
  ([(10,0),(11,6),(12,9),(13,19),(1,50)],sparse.2)

theorem primitive_sparse_controls :
    (tryJoint ((sparse,0),10)).isSome = false ∧
    (tryReachableJoint ((sparse,0),10)).isSome = true ∧
    (tryReachableJoint ((near,0),10)).isSome = false ∧
    (autoReachableJoint (sparse,0)).isSome = true ∧
    reachSlope sparse (primitiveBase sparse 10) (groupMembers sparse (primitiveBase sparse 10))=1 ∧
    (((tryReachableJoint ((sparse,0),10)).map (fun out => out.1.1)).getD [])=[(1,50)] := by decide

#print axioms integral_slope_poly
#print axioms reachable_joint_model_poly
#print axioms try_reachable_joint_poly
#print axioms auto_reachable_joint_poly
#print axioms primitive_sparse_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

