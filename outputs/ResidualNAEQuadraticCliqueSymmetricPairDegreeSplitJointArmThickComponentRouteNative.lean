import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentRoute
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFiberGraphNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberAffineNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev E := encPair N V
private abbrev Es := encList E
private abbrev R := encList (encPair N N)
private abbrev A := encPair (encPair Vs V) I
private abbrev B := encPair (encPair R N) (encPair Is Es)
private abbrev Tab := encList (encPair I Vs)
private abbrev OT := encOption Tab

theorem thick_component_target_poly :
    ComputableInPolyTime (fun p : (List FieldInterval×FieldInterval)×Int=>
      thickComponentTarget p.1.1 p.1.2 p.2) A (encOption V) := by
  let env := fst A V
  let target := snd A V
  let source := env.fst'.snd'
  let shift := env.snd'
  let test := bool_and' (intBin_le' target.fst' (intBin_add' source.fst' shift))
    (intBin_le' (intBin_add' source.snd' shift) target.snd')
  exact (findWithInput (test := fun (p : (List FieldInterval×FieldInterval)×Int) t=>
    decide (t.1≤p.1.2.1+p.2 ∧ p.1.2.2+p.2≤t.2)) (fst (encPair Vs V) I).fst'
    (test.of_enc_eq (fun p=>by simp [encBool])))

theorem thick_grid_prepare_poly :
    ComputableInPolyTime (fun p : (Ramps×Nat)×(List Int×GridRows)=>
      let vs := gridFiberVectors p.2.2
      boundedUnitFiberRunRadius ((((thickFiberCap p.1.1,p.2.1),jointRadius vs+p.1.2+1),p.1.2),vs))
      B OT := by
  let p := fst (encPair R N) (encPair Is Es)
  let q := snd (encPair R N) (encPair Is Es)
  let vs := grid_fiber_vectors_poly.comp q.snd'
  let cap := thick_fiber_cap_poly.comp p.fst'
  let lim := binary_add' (binary_add' (joint_radius_poly.comp vs) p.snd') (const 1)
  exact bounded_unit_fiber_run_radius_poly.comp ((((cap.prod q.fst').prod lim).prod p.snd').prod vs)

#print axioms thick_component_target_poly
#print axioms thick_grid_prepare_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

