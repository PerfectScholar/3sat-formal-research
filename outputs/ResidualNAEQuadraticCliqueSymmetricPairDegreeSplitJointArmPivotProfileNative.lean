import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPivotProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Ds := encList (encPair N N)
private abbrev Is := encList I
private abbrev P := encPair Ds (encPair I Is)
private abbrev R := encPair Ds Is
private abbrev XI := encPair I I
private abbrev W := encPair P XI
private abbrev V := encPair P I

theorem signed_profile_poly :
    ComputableInPolyTime (fun p : Ramps × Int => signedProfile p.1 p.2) (encPair Ds I) I :=
  profile_poly.comp ((fst Ds I).prod (intBin_natAbs.comp (snd Ds I)))

theorem pivot_scale_poly : ComputableInPolyTime pivotScale Is I := by
  let r := field_limit_poly
  let base := intBin_mul' (const 2) square_den_poly
  exact ((beq r (const 0)).ite (const 1) base).of_enc_eq (fun p => by simp [pivotScale,squareDen])

theorem pivot_base_poly : ComputableInPolyTime (fun p : ReachRequest => pivotBase p.1 p.2) R I := by
  let rs := fst Ds Is
  let ws := snd Ds Is
  let r := intBin_natCast.comp (field_limit_poly.comp ws)
  exact intBin_mul' (const 2) (signed_profile_poly.comp (rs.prod r))

theorem pivot_cross_poly : ComputableInPolyTime (fun p : PivotRequest => pivotCross p.1 p.2.1 p.2.2) P I := by
  let rs := fst Ds (encPair I Is)
  let pair := snd Ds (encPair I Is)
  let p := pair.fst'
  let r := intBin_natCast.comp (field_limit_poly.comp pair.snd')
  let upper := signed_profile_poly.comp (rs.prod (intBin_add' p r))
  let lower := signed_profile_poly.comp (rs.prod (intBin_sub' p r))
  exact intBin_mul' r (intBin_sub' upper lower)

theorem pivot_diag_poly : ComputableInPolyTime (fun p : PivotRequest => pivotDiag p.1 p.2.1 p.2.2) P I := by
  let rs := fst Ds (encPair I Is)
  let pair := snd Ds (encPair I Is)
  exact intBin_mul' (pivot_scale_poly.comp pair.snd') (signed_profile_poly.comp (rs.prod pair.fst'))

theorem pivot_quad_poly :
    ComputableInPolyTime (fun p : PivotRequest × (Int × Int) =>
      pivotQuad p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) W I := by
  let q := fst P XI
  let v := snd P XI
  let x := v.fst'
  let h := v.snd'
  let a := pivot_base_poly.comp (q.fst'.prod q.snd'.snd')
  let b := pivot_cross_poly.comp q
  let c := pivot_diag_poly.comp q
  let base := intBin_mul' a (intBin_mul' h h)
  let cross := intBin_mul' (intBin_mul' b x) h
  let diag := intBin_mul' c (intBin_mul' x x)
  exact (intBin_add' (intBin_add' base cross) diag).of_enc_eq (fun p => by simp [pivotQuad,pow_two])

theorem pivot_point_check_poly :
    ComputableInPolyTime (fun p : PivotRequest × Int =>
      pivotPointCheck p.1.1 p.1.2.1 p.1.2.2 p.2) V encBool := by
  let q := fst P I
  let h := snd P I
  let scale := pivot_scale_poly.comp q.snd'.snd'
  let atZero := intBin_mul' scale (signed_profile_poly.comp (q.fst'.prod h))
  let atOne := intBin_mul' scale (signed_profile_poly.comp (q.fst'.prod (intBin_add' q.snd'.fst' h)))
  let qzero := pivot_quad_poly.comp (q.prod ((const (encOut := I) 0).prod h))
  let qone := pivot_quad_poly.comp (q.prod ((const (encOut := I) 1).prod h))
  exact bool_and' (beq atZero qzero) (beq atOne qone)

theorem midpoint_check_poly :
    ComputableInPolyTime (fun p : PivotRequest => midpointCheck p.1 p.2.1 (fieldLimit p.2.2:Int)) P encBool := by
  let rs := fst Ds (encPair I Is)
  let pair := snd Ds (encPair I Is)
  let p := pair.fst'
  let r := intBin_natCast.comp (field_limit_poly.comp pair.snd')
  let upper := signed_profile_poly.comp (rs.prod (intBin_add' p r))
  let lower := signed_profile_poly.comp (rs.prod (intBin_sub' p r))
  let center := signed_profile_poly.comp (rs.prod p)
  exact beq (intBin_add' lower upper) (intBin_mul' (const 2) center)

theorem pivot_check_poly : ComputableInPolyTime pivotCheck P encBool := by
  let rs := fst Ds (encPair I Is)
  let pair := snd Ds (encPair I Is)
  let ws := pair.snd'
  let input := rs.prod ws
  let cap := capped_reach_poly.comp input
  let scan := allWithInput (test := fun (p : PivotRequest × List Int) h =>
      pivotPointCheck p.1.1 p.1.2.1 p.1.2.2 h)
    (snd P Is) (pivot_point_check_poly.comp ((fst (encPair P Is) I).fst'.prod (snd (encPair P Is) I)))
  let checked := optionElimWithInput (body := fun p xs => xs.all (pivotPointCheck p.1 p.2.1 p.2.2))
    cap (const false) scan
  let num := square_num_poly.comp input
  let radius := field_limit_poly.comp ws
  exact ((beq radius (const 0)).ite (const true) ((beq num (const 0)).ite midpoint_check_poly checked)).of_enc_eq
    (fun p => by simp [pivotCheck])

#print axioms pivot_quad_poly
#print axioms pivot_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

