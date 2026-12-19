import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDerivativeModel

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
private abbrev Ws := encList encCoupling
private abbrev M := encPair Ds Ws
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev G := encPair M Ds
private abbrev J := encPair G Ds
private abbrev H := encPair M I
private abbrev P := encPair H N
private abbrev O := encOption H

theorem general_cap_poly : ComputableInPolyTime (fun p : Ramps × Charges => generalCap p.1 p.2) (encPair R Ds) U := by
  let rs := (length_list RR).comp (fst R Ds)
  let bs := (length_list D).comp (snd R Ds)
  exact unary_mul' (unary_mul' (const 4) (unary_add' rs (const 1))) (unary_add' bs (const 1))

theorem general_joint_model_poly :
    ComputableInPolyTime (fun p : (Model × Charges) × Members => generalJointModel p.1.1 p.1.2 p.2) J M := by
  let ctx := fst G Ds
  let m := ctx.fst'
  let bs := ctx.snd'
  let cs := snd G Ds
  let cleared := clear_model_poly.comp (m.prod (group_names_poly.comp cs))
  let ramps := group_ramps_poly.comp (m.prod cs)
  let patch := sampled_patch_poly.comp (ramps.prod bs)
  exact (listAppend' cleared.fst' patch.fst').prod (listAppend' cleared.snd' patch.snd')

theorem general_joint_candidate_poly :
    ComputableInPolyTime (fun p : Model × Charges => generalJointCandidate p.1 p.2) G encBool := by
  let m := fst M Ds
  let bs := snd M Ds
  let cs := group_members_poly
  let rs := group_ramps_poly.comp (m.prod cs)
  let cap := general_cap_poly.comp (rs.prod bs)
  let checked := packed_chain_check_poly.comp ((rs.prod cap).prod bs)
  exact bool_and' (binary_le' (const 2) (length_list_binary' cs)) checked

theorem try_general_joint_poly : ComputableInPolyTime tryGeneralJoint P O := by
  let ctx := fst H N
  let m := ctx.fst'
  let u := snd H N
  let bs := primitive_base_poly.comp (m.prod u)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let out := (general_joint_model_poly.comp (frame.prod cs)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod ctx.snd'))
  exact (general_joint_candidate_poly.comp frame).ite ((optionSome H).comp out) (const none)

theorem find_general_root_poly : ComputableInPolyTime findGeneralRoot H (encOption N) := by
  let ctx := fst H N
  let u := snd H N
  let m := ctx.fst'
  let test := general_joint_candidate_poly.comp (m.prod (primitive_base_poly.comp (m.prod u)))
  exact findWithInput (test := fun (p : ThresholdModel) u => generalJointCandidate p.1 (primitiveBase p.1 u))
    (model_names_poly.comp (fst M I)) test

theorem auto_general_joint_poly : ComputableInPolyTime autoGeneralJoint H O :=
  (optionElimWithInput (body := fun p u => tryGeneralJoint (p,u)) find_general_root_poly (const none)
    try_general_joint_poly).of_enc_eq (fun p => by cases h : findGeneralRoot p <;> simp [autoGeneralJoint,h])

private theorem fallback_poly {f g : ThresholdModel → Option ThresholdModel}
    (hf : ComputableInPolyTime f H O) (hg : ComputableInPolyTime g H O) :
    ComputableInPolyTime (fun p => (f p).orElse fun _ => g p) H O :=
  (optionElimWithInput (body := fun _ d => some d) hf hg ((optionSome H).comp (snd H H))).of_enc_eq
    (fun p => by cases f p <;> simp)

theorem auto_joint_extended_poly : ComputableInPolyTime autoJointExtended H O :=
  fallback_poly auto_reachable_joint_poly (fallback_poly auto_pivot_joint_poly auto_general_joint_poly)

private def twoExceptions : Model :=
  ([(10,3),(11,9),(1,77)], [((10,1),6),((10,2),6),((10,3),1),((10,4),1),
    ((11,1),6),((11,2),6),((11,3),1),((11,4),1)])

private def near : Model :=
  ([(10,3),(11,8),(1,77)],twoExceptions.2)

theorem derivative_model_controls :
    (tryReachableJoint ((twoExceptions,0),10)).isSome=false ∧
    (tryPivotJoint ((twoExceptions,0),10)).isSome=false ∧
    (tryGeneralJoint ((twoExceptions,0),10)).isSome=true ∧
    (tryGeneralJoint ((near,0),10)).isSome=false ∧
    (autoGeneralJoint (twoExceptions,0)).isSome=true ∧
    (((tryGeneralJoint ((twoExceptions,0),10)).map (fun out => out.1.1.headD (0,0))).getD (0,0))=(1,77) := by decide

#print axioms general_joint_model_poly
#print axioms try_general_joint_poly
#print axioms auto_general_joint_poly
#print axioms auto_joint_extended_poly
#print axioms derivative_model_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

