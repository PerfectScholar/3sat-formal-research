import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAffineGridModel
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredModelNative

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
private abbrev GR := encPair N (encPair I I)
private abbrev GS := encList GR
private abbrev A := encPair R Ds
private abbrev C := encPair A N
private abbrev S := encPair R (encPair N N)
private abbrev Q := encPair S (encPair N I)
private abbrev M := encPair Ds (encList encCoupling)
private abbrev G := encPair M Ds
private abbrev H := encPair M I
private abbrev P := encPair H N
private abbrev O := encOption H

theorem affine_grid_slope_poly :
    ComputableInPolyTime (fun p : Ramps × (Nat × Nat) => affineGridSlope p.1 p.2.1 p.2.2) S I := by
  let rs := fst R (encPair N N)
  let r := (snd R (encPair N N)).fst'
  let F := (snd R (encPair N N)).snd'
  let center := intBin_mul' (const 2) (intBin_natCast.comp r)
  let upper := signed_profile_poly.comp (rs.prod (intBin_add' center (intBin_natCast.comp F)))
  let value := signed_profile_poly.comp (rs.prod center)
  exact divide_signed_poly.comp ((intBin_sub' upper value).prod F)

theorem affine_grid_point_poly :
    ComputableInPolyTime (fun p : ((Ramps × (Nat × Nat)) × (Nat × Int)) × Nat =>
      affineGridPoint p.1.1.1 p.1.1.2.1 p.1.2.1 p.1.2.2 p.2) (encPair Q U) B := by
  let ctx := fst Q U
  let rs := ctx.fst'.fst'
  let r := intBin_natCast.comp ctx.fst'.snd'.fst'
  let F := intBin_natCast.comp ctx.snd'.fst'
  let B := ctx.snd'.snd'
  let q := intBin_natCast.comp (unary_to_binary.comp (snd Q U))
  let p := intBin_mul' (intBin_mul' (const 2) r) q
  let v := signed_profile_poly.comp (rs.prod p)
  let d := intBin_mul' (intBin_mul' B q) F
  let lo := signed_profile_poly.comp (rs.prod (intBin_sub' p F))
  let hi := signed_profile_poly.comp (rs.prod (intBin_add' p F))
  exact bool_and' (beq lo (intBin_sub' v d)) (beq hi (intBin_add' v d))

theorem affine_grid_range_poly :
    ComputableInPolyTime (fun p : (Ramps × (Nat × Nat)) × (Nat × Int) =>
      affineGridRangeCheck p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) Q B := by
  let rs := (fst S (encPair N I)).fst'
  let n := (fst S (encPair N I)).snd'.snd'
  let len := (length_list RR).comp rs
  let clip := binary_min_unary' len n
  let indexes := unary_range' (unary_add' clip (const 1))
  have all := allWithInput (test := fun (p : (Ramps × (Nat × Nat)) × (Nat × Int)) q =>
    affineGridPoint p.1.1 p.1.2.1 p.2.1 p.2.2 q) indexes affine_grid_point_poly
  exact (bool_and' (binary_le' n (length_list_binary' rs)) all).of_enc_eq
    (fun p => by simp [affineGridRangeCheck,min_comm])

theorem scaled_grid_poly :
    ComputableInPolyTime (fun p : Nat × GridRows => scaledGrid p.1 p.2) (encPair N GS) Ds := by
  let ctx := encPair N GS
  let r := intBin_natCast.comp (fst ctx GR).fst'
  let d := snd ctx GR
  let w := intBin_mul' (intBin_mul' (const 2) r) d.snd'.fst'
  exact mapWithInput (f := fun (p : Nat × GridRows) d => scaleGridRow p.1 d)
    (snd N GS) (d.fst'.prod w)

theorem affine_grid_radius_poly :
    ComputableInPolyTime (fun p : (Ramps × Charges) × Nat => affineGridRadiusCheck p.1.1 p.1.2 p.2) C B := by
  let rs := (fst A N).fst'
  let bs := (fst A N).snd'
  let r := snd A N
  let rows := split_grid_poly.comp (r.prod bs)
  let n := base_radius_poly.comp (grid_coarse_poly.comp rows)
  let F := base_radius_poly.comp (grid_fine_poly.comp rows)
  let B := affine_grid_slope_poly.comp (rs.prod (r.prod F))
  let line := affine_grid_range_poly.comp ((rs.prod (r.prod n)).prod (F.prod B))
  let cap := unary_add' (unary_mul' (const 2) (binary_min_unary' ((length_list RR).comp rs) n)) (const 1)
  let reduced := scaled_grid_poly.comp (r.prod rows)
  let packed := packed_chain_check_poly.comp ((rs.prod cap).prod reduced)
  exact (bool_and' (bool_and' (bool_and' (binary_lt' (const 0) r) (binary_lt' (const 0) n)) line) packed).of_enc_eq
    (fun p => by simp [affineGridRadiusCheck,min_comm])

theorem affine_radii_poly : ComputableInPolyTime affineRadii R Ns := by
  let X := encPair R RR
  let a := (fst X RR).snd'.fst'
  let b := (snd X RR).fst'
  let mid := binary_div' (binary_add' a b) (const 2)
  have inner : ComputableInPolyTime (fun p : Ramps × Ramp => p.1.map fun b => (p.2.1+b.1)/2) X Ns :=
    mapWithInput (f := fun (p : Ramps × Ramp) b => (p.2.1+b.1)/2) (fst R RR) mid
  have outer := mapWithInput (f := fun (rs : Ramps) a => rs.map fun b => (a.1+b.1)/2) (id' (encIn := R)) inner
  exact ((flatten N).comp outer).of_enc_eq (fun p => by simp [affineRadii,List.flatMap_def])

theorem affine_grid_search_poly :
    ComputableInPolyTime (fun p : Ramps × Charges => affineGridSearch p.1 p.2) A B := by
  have each : ComputableInPolyTime (fun p : (Ramps × Charges) × Nat => affineGridRadiusCheck p.1.1 p.1.2 p.2)
      C B := affine_grid_radius_poly
  have run := anyWithInput (test := fun (p : Ramps × Charges) r => affineGridRadiusCheck p.1 p.2 r)
    (affine_radii_poly.comp (fst R Ds)) each
  exact run.of_enc_eq (fun p => by rfl)

theorem affine_grid_joint_candidate_poly :
    ComputableInPolyTime (fun p : Model × Charges => affineGridJointCandidate p.1 p.2) G B := by
  let bs := snd M Ds
  let cs := group_members_poly
  let rs := group_ramps_poly.comp ((fst M Ds).prod cs)
  exact bool_and' (binary_le' (const 2) (length_list_binary' cs)) (affine_grid_search_poly.comp (rs.prod bs))

theorem try_affine_grid_joint_poly : ComputableInPolyTime tryAffineGridJoint P O := by
  let ctx := fst H N
  let m := ctx.fst'
  let u := snd H N
  let bs := primitive_base_poly.comp (m.prod u)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let out := (general_joint_model_poly.comp (frame.prod cs)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod ctx.snd'))
  exact (affine_grid_joint_candidate_poly.comp frame).ite ((optionSome H).comp out) (const none)

theorem find_affine_grid_root_poly : ComputableInPolyTime findAffineGridRoot H (encOption N) := by
  let ctx := fst H N
  let u := snd H N
  let m := ctx.fst'
  let test := affine_grid_joint_candidate_poly.comp (m.prod (primitive_base_poly.comp (m.prod u)))
  exact findWithInput (test := fun (p : ThresholdModel) u => affineGridJointCandidate p.1 (primitiveBase p.1 u))
    (model_names_poly.comp (fst M I)) test

theorem auto_affine_grid_joint_poly : ComputableInPolyTime autoAffineGridJoint H O :=
  (optionElimWithInput (body := fun p u => tryAffineGridJoint (p,u)) find_affine_grid_root_poly (const none)
    try_affine_grid_joint_poly).of_enc_eq (fun p => by cases h : findAffineGridRoot p <;> simp [autoAffineGridJoint,h])

#print axioms affine_grid_range_poly
#print axioms affine_grid_radius_poly
#print axioms affine_grid_search_poly
#print axioms auto_affine_grid_joint_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

