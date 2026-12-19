import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDerivativePacked
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPivotModelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev O := encOption Is
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev R := encList (encPair N N)
private abbrev L := encPair N N
private abbrev V := encPair I I
private abbrev A := encPair (encPair R D) Ds
private abbrev T := encPair (encPair R U) Ds
private abbrev P := encPair (encPair R U) (encPair D Ds)
private abbrev B := encPair U N

theorem patch_pair_value_poly :
    ComputableInPolyTime (fun p : Ramps × (Int × Int) => patchPairValue p.1 p.2.1 p.2.2) (encPair R V) I := by
  let rs := fst R V
  let vs := snd R V
  let plus := signed_profile_poly.comp (rs.prod (intBin_add' vs.fst' vs.snd'))
  let a := signed_profile_poly.comp (rs.prod vs.fst')
  let b := signed_profile_poly.comp (rs.prod vs.snd')
  exact intBin_sub' (intBin_sub' plus a) b

theorem derivative_rows_poly :
    ComputableInPolyTime (fun p : (Ramps × (Nat × Int)) × Charges => derivativeRows p.1.1 p.1.2 p.2) A Ds := by
  let ctx := fst A D
  let e := snd A D
  let val := patch_pair_value_poly.comp (ctx.fst'.fst'.prod (ctx.fst'.snd'.snd'.prod e.snd'))
  exact mapWithInput (f := fun (p : (Ramps × (Nat × Int)) × Charges) (e : Nat × Int) =>
      (e.1,patchPairValue p.1.1 p.1.2.2 e.2)) (snd (encPair R D) Ds) (e.fst'.prod val)

theorem score_limits_poly :
    ComputableInPolyTime (fun p : (Ramps × (Nat × Int)) × Charges => scoreLimits p.1.1 p.1.2 p.2) A L :=
  (base_radius_poly.comp (snd (encPair R D) Ds)).prod (base_radius_poly.comp derivative_rows_poly)

theorem score_radix_poly : ComputableInPolyTime scoreRadix L N :=
  binary_add' (binary_mul' (const 2) (snd N N)) (const 1)

theorem pack_score_poly : ComputableInPolyTime (fun p : (Nat × Nat) × (Int × Int) => packScore p.1 p.2) (encPair L V) I := by
  let radix := intBin_natCast.comp (score_radix_poly.comp (fst L V))
  let x := snd L V
  exact intBin_add' (intBin_mul' radix x.fst') x.snd'

theorem decode_score_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Int => decodeScore p.1 p.2) (encPair L I) V := by
  let ctx := fst L I
  let z := snd L I
  let base := score_radix_poly.comp ctx
  let rad := intBin_natCast.comp base
  let h := intBin_natCast.comp ctx.fst'
  let l := intBin_natCast.comp ctx.snd'
  let shift := intBin_natAbs.comp (intBin_add' (intBin_add' z (intBin_mul' rad h)) l)
  let left := intBin_sub' (intBin_natCast.comp (binary_div' shift base)) h
  let right := intBin_sub' (intBin_natCast.comp (binary_mod' shift base)) l
  exact left.prod right

theorem packed_rows_poly :
    ComputableInPolyTime (fun p : (Ramps × (Nat × Int)) × Charges => packedRows p.1.1 p.1.2 p.2) A Ds := by
  let ctx := fst A D
  let e := snd A D
  let limits := score_limits_poly.comp ctx
  let value := patch_pair_value_poly.comp (ctx.fst'.fst'.prod (ctx.fst'.snd'.snd'.prod e.snd'))
  let weight := pack_score_poly.comp (limits.prod (e.snd'.prod value))
  exact mapWithInput (f := fun (p : (Ramps × (Nat × Int)) × Charges) (e : Nat × Int) =>
      (e.1,packScore (scoreLimits p.1.1 p.1.2 p.2) (e.2,patchPairValue p.1.1 p.1.2.2 e.2)))
    (snd (encPair R D) Ds) (e.fst'.prod weight)

theorem packed_weights_poly :
    ComputableInPolyTime (fun p : (Ramps × (Nat × Int)) × Charges => packedWeights p.1.1 p.1.2 p.2) A Is :=
  (map (snd N I)).comp packed_rows_poly

theorem packed_score_check_poly :
    ComputableInPolyTime (fun p : ((Ramps × (Nat × Int)) × Charges) × Int =>
      packedScoreCheck p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair A I) encBool := by
  let ctx := fst A I
  let z := snd A I
  let rs := ctx.fst'.fst'
  let w := ctx.fst'.snd'.snd'
  let v := decode_score_poly.comp ((score_limits_poly.comp ctx).prod z)
  let atNext := signed_profile_poly.comp (rs.prod (intBin_add' w v.fst'))
  let atPrev := signed_profile_poly.comp (rs.prod v.fst')
  let atSingle := signed_profile_poly.comp (rs.prod w)
  exact beq atNext (intBin_add' (intBin_add' atPrev atSingle) v.snd')

private theorem packed_head_input_poly :
    ComputableInPolyTime (fun p : ((Ramps × Nat) × ((Nat × Int) × Charges)) =>
      ((p.1.1,p.2.1),p.2.2)) P A :=
  let q := fst (encPair R U) (encPair D Ds)
  let r := snd (encPair R U) (encPair D Ds)
  (q.fst'.prod r.fst').prod r.snd'

private theorem packed_capped_values_poly :
    ComputableInPolyTime (fun p : ((Ramps × Nat) × ((Nat × Int) × Charges)) =>
      cappedValues p.1.2 (packedWeights p.1.1 p.2.1 p.2.2)) P O := by
  let cap := (fst (encPair R U) (encPair D Ds)).snd'
  let ws := packed_weights_poly.comp packed_head_input_poly
  let limit := field_limit_poly.comp ws
  exact (bounded_values_poly.comp ((cap.prod limit).prod ws)).of_enc_eq (fun p => by
    change O (cappedValues p.1.2 (packedWeights p.1.1 p.2.1 p.2.2)) =
      O (boundedValues ((p.1.2,fieldLimit (packedWeights p.1.1 p.2.1 p.2.2)),packedWeights p.1.1 p.2.1 p.2.2))
    rw [bounded_values_exact _ _ (by rfl)])

theorem packed_head_check_poly :
    ComputableInPolyTime (fun p : ((Ramps × Nat) × ((Nat × Int) × Charges)) =>
      packedHeadCheck p.1.1 p.1.2 p.2.1 p.2.2) P encBool := by
  let frame := (fst (encPair P Is) I).fst'
  let test := packed_score_check_poly.comp ((packed_head_input_poly.comp frame).prod (snd (encPair P Is) I))
  let scan := allWithInput (test := fun (p : ((Ramps × Nat) × ((Nat × Int) × Charges)) × List Int) (z : Int) =>
      packedScoreCheck p.1.1.1 p.1.2.1 p.1.2.2 z) (snd P Is) test
  exact optionElimWithInput (body := fun p xs => xs.all (packedScoreCheck p.1.1 p.2.1 p.2.2))
    packed_capped_values_poly (const false) scan

theorem packed_chain_tails (rs : Ramps) (cap : Nat) (bs : Charges) :
    packedChainCheck rs cap bs =
      (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails bs).all (fun d => packedHeadCheck rs cap d.1 d.2) := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    have step : CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails (d::bs) =
        (d,bs)::CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails bs := by
      simp only [CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails,List.zipIdx_cons',List.map_cons,
        List.map_map,Function.comp_def,List.drop_succ_cons,List.drop_zero]
      rfl
    rw [packedChainCheck,step,List.all_cons,ih]

private theorem derivative_tails_poly :
    ComputableInPolyTime (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails (α := Nat × Int)) Ds (encList (encPair D Ds)) := by
  let ix := encPair D U
  let f := fst Ds ix
  let i := snd Ds ix
  let drop := listDropWithInput f (unary_add' i.snd' (const 1))
  exact mapWithInput (f := fun (ds : Charges) (t : (Nat × Int) × Nat) => (t.1,ds.drop (t.2+1)))
    (zipIdx D) (i.fst'.prod drop)

theorem packed_chain_check_poly :
    ComputableInPolyTime (fun p : (Ramps × Nat) × Charges => packedChainCheck p.1.1 p.1.2 p.2) T encBool := by
  let ctx := fst T (encPair D Ds)
  let row := snd T (encPair D Ds)
  have test : ComputableInPolyTime (fun p : ((Ramps × Nat) × Charges) × ((Nat × Int) × Charges) =>
      packedHeadCheck p.1.1.1 p.1.1.2 p.2.1 p.2.2) (encPair T (encPair D Ds)) encBool :=
    packed_head_check_poly.comp (ctx.fst'.prod row)
  have scan : ComputableInPolyTime (fun p : (Ramps × Nat) × Charges =>
      (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails p.2).all
        (fun d => packedHeadCheck p.1.1 p.1.2 d.1 d.2)) T encBool :=
    allWithInput (test := fun (p : (Ramps × Nat) × Charges) (d : (Nat × Int) × Charges) =>
      packedHeadCheck p.1.1 p.1.2 d.1 d.2) (derivative_tails_poly.comp (snd (encPair R U) Ds)) test
  exact scan.of_enc_eq (fun p => by rw [packed_chain_tails])

#print axioms packed_rows_poly
#print axioms packed_head_check_poly
#print axioms packed_chain_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

