import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredModel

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
private abbrev Q := encPair R (encPair N N)
private abbrev A := encPair R Ds
private abbrev C := encPair A N
private abbrev M := encPair Ds (encList encCoupling)
private abbrev G := encPair M Ds
private abbrev H := encPair M I
private abbrev P := encPair H N
private abbrev O := encOption H

theorem centered_keys_poly :
    ComputableInPolyTime (fun p : Ramps × (Nat × Nat) => centeredKeys p.2.1 (min p.2.2 p.1.length)) Q Ns := by
  let r := (snd R (encPair N N)).fst'
  let n := (snd R (encPair N N)).snd'
  let cap := (length_list RR).comp (fst R (encPair N N))
  let bound := binary_min_unary' cap n
  let index := unary_to_binary.comp (snd Q U)
  let width := (fst Q U).snd'.fst'
  let key := binary_mul' width (binary_add' (binary_mul' (const 2) index) (const 1))
  have make : ComputableInPolyTime
      (fun p : (Ramps × (Nat × Nat)) × Nat => centeredThreshold p.1.2.1 p.2) (encPair Q U) N := key
  exact (mapWithInput (f := fun (p : Ramps × (Nat × Nat)) j => centeredThreshold p.2.1 j)
    (unary_range' bound) make).of_enc_eq (fun p => by simp [centeredKeys,min_comm])

theorem centered_profile_check_poly :
    ComputableInPolyTime (fun p : Ramps × (Nat × Nat) => centeredProfileCheck p.1 p.2.1 p.2.2) Q B := by
  let rs := fst R (encPair N N)
  let r := (snd R (encPair N N)).fst'
  let n := (snd R (encPair N N)).snd'
  let K := bucket_mass_poly.comp (rs.prod r)
  let L := binary_mul' r (binary_add' (binary_mul' (const 2) n) (const 1))
  let positive := binary_lt' (const 0) r
  let bounded := binary_le' n (length_list_binary' rs)
  let valid := bne K (const 0)
  let each := beq (bucket_mass_poly.comp ((fst Q N).fst'.prod (snd Q N))) (K.comp (fst Q N))
  let keys := allWithInput (test := fun (p : Ramps × (Nat × Nat)) k => bucketMass p.1 k == bucketMass p.1 p.2.1)
    centered_keys_poly each
  let x := snd Q RR
  let zero := beq x.snd' (const 0)
  let away := binary_le' (L.comp (fst Q RR)) x.fst'
  let inside := contains (centered_keys_poly.comp (fst Q RR)) x.fst'
  let cover := allWithInput (test := fun (p : Ramps × (Nat × Nat)) x =>
    (x.2 == 0) || decide (centeredGridLimit p.2.1 p.2.2≤x.1) ||
      (centeredKeys p.2.1 (min p.2.2 p.1.length)).contains x.1) rs
    (bool_or' (bool_or' zero away) inside)
  exact bool_and' (bool_and' (bool_and' (bool_and' positive bounded) valid) keys) cover

theorem nearest_coarse_poly :
    ComputableInPolyTime (fun p : Nat × Int => nearestCoarse p.1 p.2) D I := by
  let r := fst N I
  let w := snd N I
  let R := intBin_natCast.comp r
  let shifted := (intBin_lt' w (const 0)).ite (intBin_sub' w R) (intBin_add' w R)
  exact (divide_signed_poly.comp (shifted.prod (binary_mul' (const 2) r))).of_enc_eq
    (fun p => by simp [nearestCoarse])

theorem split_grid_poly :
    ComputableInPolyTime (fun p : Nat × Charges => splitGrid p.1 p.2) (encPair N Ds) GS := by
  let a := encPair N Ds
  let r := (fst a D).fst'
  let w := (snd a D).snd'
  let c := nearest_coarse_poly.comp (r.prod w)
  let f := intBin_sub' w (intBin_mul' (intBin_mul' (const 2) (intBin_natCast.comp r)) c)
  exact mapWithInput (f := fun (p : Nat × Charges) d => splitGridRow p.1 d)
    (snd N Ds) ((snd a D).fst'.prod (c.prod f))

theorem grid_coarse_poly : ComputableInPolyTime gridCoarse GS Ds :=
  map ((fst N (encPair I I)).prod (snd N (encPair I I)).fst')

theorem grid_fine_poly : ComputableInPolyTime gridFine GS Ds :=
  map ((fst N (encPair I I)).prod (snd N (encPair I I)).snd')

theorem centered_radius_check_poly :
    ComputableInPolyTime (fun p : (Ramps × Charges) × Nat => centeredRadiusCheck p.1.1 p.1.2 p.2) C B := by
  let rs := (fst A N).fst'
  let bs := (fst A N).snd'
  let r := snd A N
  let rows := split_grid_poly.comp (r.prod bs)
  let n := base_radius_poly.comp (grid_coarse_poly.comp rows)
  let fine := base_radius_poly.comp (grid_fine_poly.comp rows)
  exact bool_and' (bool_and' (binary_lt' (const 0) n) (binary_le' fine r))
    (centered_profile_check_poly.comp (rs.prod (r.prod n)))

theorem centered_search_poly :
    ComputableInPolyTime (fun p : Ramps × Charges => centeredSearch p.1 p.2) A B := by
  let radii := (map (fst N N)).comp (fst R Ds)
  exact anyWithInput (encIn := A) (encA := N)
    (test := fun (p : Ramps × Charges) (r : Nat) => centeredRadiusCheck p.1 p.2 r)
    radii centered_radius_check_poly

theorem centered_joint_candidate_poly :
    ComputableInPolyTime (fun p : Model × Charges => centeredJointCandidate p.1 p.2) G B := by
  let bs := snd M Ds
  let cs := group_members_poly
  let rs := group_ramps_poly.comp ((fst M Ds).prod cs)
  exact bool_and' (binary_le' (const 2) (length_list_binary' cs)) (centered_search_poly.comp (rs.prod bs))

theorem try_centered_joint_poly : ComputableInPolyTime tryCenteredJoint P O := by
  let ctx := fst H N
  let m := ctx.fst'
  let u := snd H N
  let bs := primitive_base_poly.comp (m.prod u)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let out := (general_joint_model_poly.comp (frame.prod cs)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod ctx.snd'))
  exact (centered_joint_candidate_poly.comp frame).ite ((optionSome H).comp out) (const none)

theorem find_centered_root_poly : ComputableInPolyTime findCenteredRoot H (encOption N) := by
  let ctx := fst H N
  let u := snd H N
  let m := ctx.fst'
  let test := centered_joint_candidate_poly.comp (m.prod (primitive_base_poly.comp (m.prod u)))
  exact findWithInput (test := fun (p : ThresholdModel) u => centeredJointCandidate p.1 (primitiveBase p.1 u))
    (model_names_poly.comp (fst M I)) test

theorem auto_centered_joint_poly : ComputableInPolyTime autoCenteredJoint H O :=
  (optionElimWithInput (body := fun p u => tryCenteredJoint (p,u)) find_centered_root_poly (const none)
    try_centered_joint_poly).of_enc_eq (fun p => by cases h : findCenteredRoot p <;> simp [autoCenteredJoint,h])

private def centeredExample : Model :=
  ([(10,8),(11,24),(12,40),(1,83)],
    [((10,1),17),((10,2),18),((10,3),20),
     ((11,1),17),((11,2),18),((11,3),20),
     ((12,1),17),((12,2),18),((12,3),20)])

theorem centered_controls :
    centeredRadiusCheck (centeredRamps 1024 10) (gridJoined 1024 (shiftedDyadicRows 10)) 1024=true ∧
    centeredSearch (centeredRamps 1024 10) (gridJoined 1024 (shiftedDyadicRows 10))=true ∧
    centeredRadiusCheck [(8,1),(24,1),(40,2)] [(1,17),(2,18),(3,20)] 8=false ∧
    centeredRadiusCheck [(8,1),(24,1),(40,1)] [(1,17),(2,18),(3,21)] 8=true ∧
    centeredRadiusCheck [(8,1),(24,1),(40,1)] [(1,17),(2,18),(3,22)] 8=false ∧
    (tryCenteredJoint ((centeredExample,0),10)).isSome=true ∧
    (autoCenteredJoint (centeredExample,0)).isSome=true ∧
    (((tryCenteredJoint ((centeredExample,0),10)).map (fun out => out.1.1.headD (0,0))).getD (0,0))=(1,83) := by decide

#print axioms centered_profile_check_poly
#print axioms centered_search_poly
#print axioms auto_centered_joint_poly
#print axioms centered_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

