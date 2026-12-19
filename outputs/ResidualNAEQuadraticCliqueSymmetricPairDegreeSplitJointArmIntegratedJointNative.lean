import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmIntegratedJoint
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroCoreGateNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetChainNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPartialDenseGraphNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickBadGraphNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitGraphEntryNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev OB := encOption B
private abbrev Obs := encList OB
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev Ws := encList encCoupling
private abbrev M := encPair Ds Ws
private abbrev R := encList (encPair N N)
private abbrev A := encPair (encPair R D) Ds
private abbrev T := encPair R Ds
private abbrev Tail := encPair D Ds
private abbrev G := encPair M Ds
private abbrev H := encPair M I
private abbrev P := encPair H N
private abbrev O := encOption H

theorem integrated_head_results_poly :
    ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>
      integratedHeadResults p.1.1 p.1.2 p.2) A Obs := by
  exact cons' monotone_head_check_poly
    (cons' multi_offset_head_poly
      (cons' parallel_head_check_poly
        (cons' unit_parallel_head_check_poly
          (cons' enhanced_lattice_head_check_poly
            (cons' thick_parallel_head_check_poly (cons' thick_bad_head_check_poly (const [])))))))

theorem integrated_head_check_poly :
    ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>
      integratedHeadCheck p.1.1 p.1.2 p.2) A OB :=
  first_head_decision_poly.comp integrated_head_results_poly

private theorem integrated_tails_poly :
    ComputableInPolyTime (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails (α := Nat×Int))
      Ds (encList Tail) := by
  let ix := encPair D U
  let f := fst Ds ix
  let i := snd Ds ix
  let drop := listDropWithInput f (unary_add' i.snd' (const 1))
  exact mapWithInput (f := fun (ds : Charges) (t : (Nat×Int)×Nat)=>(t.1,ds.drop (t.2+1)))
    (zipIdx D) (i.fst'.prod drop)

theorem integrated_chain_results_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>integratedChainResults p.1 p.2) T Obs := by
  let ctx := fst T Tail
  let row := snd T Tail
  let each := integrated_head_check_poly.comp ((ctx.fst'.prod row.fst').prod row.snd')
  exact mapWithInput (f := fun (p : Ramps×Charges) (d : (Nat×Int)×Charges)=>
    integratedHeadCheck p.1 d.1 d.2) (integrated_tails_poly.comp (snd R Ds)) each

theorem integrated_chain_check_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>integratedChainCheck p.1 p.2) T OB :=
  merge_decisions_poly.comp integrated_chain_results_poly

theorem integrated_sample_check_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>integratedSampleCheck p.1 p.2) T OB := by
  let core := integrated_chain_check_poly.comp ((fst R Ds).prod core_block_poly)
  let both := cons' core (cons' integrated_chain_check_poly (const []))
  exact (zero_core_gate_poly.ite (first_head_decision_poly.comp both) (const (some false))).of_enc_eq
    (fun p=>by simp [integratedSampleCheck])

theorem integrated_joint_candidate_poly :
    ComputableInPolyTime (fun p : Model×Charges=>integratedJointCandidate p.1 p.2) G B := by
  let m := fst M Ds
  let bs := snd M Ds
  let cs := group_members_poly
  let rs := group_ramps_poly.comp (m.prod cs)
  let check := integrated_sample_check_poly.comp (rs.prod bs)
  exact bool_and' (binary_le' (const 2) (length_list_binary' cs))
    (beq check (const (encOut:=OB) (some true)))

theorem try_integrated_joint_poly : ComputableInPolyTime tryIntegratedJoint P O := by
  let ctx := fst H N
  let m := ctx.fst'
  let u := snd H N
  let bs := primitive_base_poly.comp (m.prod u)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let out := (general_joint_model_poly.comp (frame.prod cs)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod ctx.snd'))
  exact (integrated_joint_candidate_poly.comp frame).ite ((optionSome H).comp out) (const none)

theorem find_integrated_root_poly : ComputableInPolyTime findIntegratedRoot H (encOption N) := by
  let ctx := fst H N
  let u := snd H N
  let m := ctx.fst'
  let test := integrated_joint_candidate_poly.comp (m.prod (primitive_base_poly.comp (m.prod u)))
  exact findWithInput (test := fun (p : ThresholdModel) (u : Nat)=>integratedJointCandidate p.1 (primitiveBase p.1 u))
    (model_names_poly.comp (fst M I)) test

theorem auto_integrated_joint_poly : ComputableInPolyTime autoIntegratedJoint H O :=
  (optionElimWithInput (body := fun (p : ThresholdModel) (u : Nat)=>tryIntegratedJoint (p,u))
    find_integrated_root_poly (const none) try_integrated_joint_poly).of_enc_eq
    (fun p=>by cases h : findIntegratedRoot p <;> simp [autoIntegratedJoint,h])

#print axioms integrated_head_results_poly
#print axioms integrated_chain_check_poly
#print axioms integrated_sample_check_poly
#print axioms auto_integrated_joint_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
