import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroProxyModel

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
private abbrev A := encPair R Ds
private abbrev T := encPair (encPair R U) Ds
private abbrev G := encPair M Ds
private abbrev H := encPair M I
private abbrev P := encPair H N
private abbrev O := encOption H

theorem zero_block_poly : ComputableInPolyTime (fun p : Ramps × Charges => zeroBlock p.1 p.2) A Ds := by
  let rs := (fst A D).fst'
  let d := snd A D
  let value := signed_profile_poly.comp (rs.prod d.snd')
  exact filterWithInput (test := fun (p : Ramps × Charges) (d : Nat × Int) => signedProfile p.1 d.2 == 0)
    (snd R Ds) (beq value (const 0))

theorem core_block_poly : ComputableInPolyTime (fun p : Ramps × Charges => coreBlock p.1 p.2) A Ds := by
  let rs := (fst A D).fst'
  let d := snd A D
  let value := signed_profile_poly.comp (rs.prod d.snd')
  exact filterWithInput (test := fun (p : Ramps × Charges) (d : Nat × Int) => signedProfile p.1 d.2 != 0)
    (snd R Ds) (bne value (const 0))

theorem proxy_label_poly : ComputableInPolyTime proxyLabel Ds N :=
  binary_add' (binary_sum.comp (map (fst N I))) (const 1)

theorem compressed_boundary_poly : ComputableInPolyTime (fun p : Ramps × Charges => compressedBoundary p.1 p.2) A Ds := by
  let radius := base_radius_poly.comp zero_block_poly
  let label := proxy_label_poly.comp (snd R Ds)
  let row := label.prod (intBin_natCast.comp radius)
  exact ((beq radius (const 0)).ite (snd R Ds) (cons' row core_block_poly)).of_enc_eq
    (fun p => by simp [compressedBoundary])

theorem zero_proxy_check_poly :
    ComputableInPolyTime (fun p : (Ramps × Nat) × Charges => zeroProxyCheck p.1.1 p.1.2 p.2) T encBool := by
  let header := fst (encPair R U) Ds
  let rs := header.fst'
  let bs := snd (encPair R U) Ds
  let plain := rs.prod bs
  let radius := base_radius_poly.comp (zero_block_poly.comp plain)
  let value := signed_profile_poly.comp (rs.prod (intBin_natCast.comp radius))
  let transformed := packed_chain_check_poly.comp (header.prod (compressed_boundary_poly.comp plain))
  exact ((beq radius (const 0)).ite (packed_chain_check_poly) (bool_and' (beq value (const 0)) transformed)).of_enc_eq
    (fun p => by simp [zeroProxyCheck])

theorem zero_joint_candidate_poly :
    ComputableInPolyTime (fun p : Model × Charges => zeroJointCandidate p.1 p.2) G encBool := by
  let bs := snd M Ds
  let cs := group_members_poly
  let rs := group_ramps_poly.comp ((fst M Ds).prod cs)
  let cap := general_cap_poly.comp (rs.prod bs)
  let checked := zero_proxy_check_poly.comp ((rs.prod cap).prod bs)
  exact bool_and' (binary_le' (const 2) (length_list_binary' cs)) checked

theorem try_zero_joint_poly : ComputableInPolyTime tryZeroJoint P O := by
  let ctx := fst H N
  let m := ctx.fst'
  let u := snd H N
  let bs := primitive_base_poly.comp (m.prod u)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let out := (general_joint_model_poly.comp (frame.prod cs)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod ctx.snd'))
  exact (zero_joint_candidate_poly.comp frame).ite ((optionSome H).comp out) (const none)

theorem find_zero_root_poly : ComputableInPolyTime findZeroRoot H (encOption N) := by
  let ctx := fst H N
  let u := snd H N
  let m := ctx.fst'
  let test := zero_joint_candidate_poly.comp (m.prod (primitive_base_poly.comp (m.prod u)))
  exact findWithInput (test := fun (p : ThresholdModel) u => zeroJointCandidate p.1 (primitiveBase p.1 u))
    (model_names_poly.comp (fst M I)) test

theorem auto_zero_joint_poly : ComputableInPolyTime autoZeroJoint H O :=
  (optionElimWithInput (body := fun p u => tryZeroJoint (p,u)) find_zero_root_poly (const none)
    try_zero_joint_poly).of_enc_eq (fun p => by cases h : findZeroRoot p <;> simp [autoZeroJoint,h])

private def dyadicBoundary (n : Nat) : Charges :=
  [(1,((2^(n+1):Nat):Int)),(2,((2^(n+1):Nat):Int))]++(List.range n).map (fun i => (100+i,((2^i:Nat):Int)))

private def compressedExample (n : Nat) : Model :=
  ([(10,(2^n:Nat)),(11,3*(2^n:Nat)),(1,97)],
    (dyadicBoundary n).flatMap fun d => [((10,d.1),d.2),((11,d.1),d.2)])

private def exampleRamps (n : Nat) : Ramps := [(2^n,1),(3*2^n,1)]

theorem zero_proxy_controls :
    (compressedBoundary (exampleRamps 10) (dyadicBoundary 10)).length=3 ∧
    zeroProxyCheck (exampleRamps 10) 30 (dyadicBoundary 10)=true ∧
    (tryZeroJoint ((compressedExample 10,0),10)).isSome=true ∧
    (autoZeroJoint (compressedExample 10,0)).isSome=true ∧
    (((tryZeroJoint ((compressedExample 10,0),10)).map (fun out => out.1.1.headD (0,0))).getD (0,0))=(1,97) := by decide

#print axioms compressed_boundary_poly
#print axioms zero_proxy_check_poly
#print axioms try_zero_joint_poly
#print axioms auto_zero_joint_poly
#print axioms zero_proxy_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

