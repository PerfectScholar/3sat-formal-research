import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberMomentCheck
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmConditionalFiberMomentNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberAffineNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredModelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev E := encPair N V
private abbrev Es := encList E
private abbrev T := encPair I Ds
private abbrev Ts := encList T
private abbrev L := encPair I V
private abbrev R := encList (encPair N N)
private abbrev O := encOption V
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev OB := encOption B
private abbrev Obs := encList OB
private abbrev A := encPair (encPair R I) V
private abbrev F := encPair (encPair R Es) (encPair I V)
private abbrev G := encPair (encPair (encPair R Is) Es) Row
private abbrev H := encPair (encPair R U) Es

theorem perturbed_rows_poly : ComputableInPolyTime perturbedRows Es Ds :=
  map ((fst N V).prod (intBin_add' (snd N V).fst' (snd N V).snd'))

theorem fine_fiber_target_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×ScoreRange=>fineFiberTarget p.1.1 p.1.2 p.2) A L := by
  let env := fst (encPair R I) V
  let range := snd (encPair R I) V
  let lo := range.fst'
  let hi := range.snd'
  let a := signed_profile_poly.comp (env.fst'.prod (intBin_add' env.snd' lo))
  let b := signed_profile_poly.comp (env.fst'.prod (intBin_add' env.snd' hi))
  let one := (const (encOut:=I) 1).prod ((const (encOut:=I) 0).prod a)
  let den := intBin_sub' hi lo
  let coef := intBin_sub' b a
  let bias := intBin_sub' (intBin_mul' hi a) (intBin_mul' lo b)
  exact ((beq lo hi).ite one (den.prod (coef.prod bias))).of_enc_eq (fun p=>by simp [fineFiberTarget])

theorem fine_error_polynomial_poly :
    ComputableInPolyTime (fun p : (Ramps×GridRows)×(Int×ScoreRange)=>
      fineErrorPolynomial p.1.1 p.1.2 p.2.1 p.2.2) F Ts := by
  let env := fst (encPair R Es) (encPair I V)
  let args := snd (encPair R Es) (encPair I V)
  let l := fine_fiber_target_poly.comp ((env.fst'.prod args.fst').prod args.snd')
  let actual := perturbed_rows_poly.comp env.snd'
  let m := sampled_patch_poly.comp (env.fst'.prod actual)
  let terms := energy_condition_terms_poly.comp m
  let scaled := conditional_scale_poly.comp (l.fst'.prod terms)
  let fine := grid_fine_poly.comp env.snd'
  let linear := linear_condition_terms_poly.comp ((intBin_neg.comp l.snd'.fst').prod fine)
  let bias := (intBin_neg.comp l.snd'.snd').prod (const (encOut:=Ds) [])
  exact listAppend' (listAppend' scaled linear) (cons' bias (const []))

theorem fine_moment_row_body_poly :
    ComputableInPolyTime (fun p : ((((Ramps×List Int)×GridRows)×(Int×Option ScoreRange))×ScoreRange)=>
      if profileHullUnbroken p.1.1.1.1 (p.1.2.1+p.2.1) (p.1.2.1+p.2.2) then
        some (conditionalFiberZero p.1.1.1.2 (gridCoarse p.1.1.2) p.1.2.1
          (fineErrorPolynomial p.1.1.1.1 p.1.1.2 p.1.2.1 p.2))
      else none) (encPair G V) OB := by
  let env := fst G V
  let range := snd G V
  let spec := env.fst'
  let rs := spec.fst'.fst'
  let keys := spec.fst'.snd'
  let rows := spec.snd'
  let q := env.snd'.fst'
  let bounds := (intBin_add' q range.fst').prod (intBin_add' q range.snd')
  let pass := profile_hull_unbroken_poly.comp (rs.prod bounds)
  let terms := fine_error_polynomial_poly.comp ((rs.prod rows).prod (q.prod range))
  let base := grid_coarse_poly.comp rows
  let check := conditional_fiber_zero_poly.comp (((keys.prod base).prod q).prod terms)
  exact pass.ite ((optionSome B).comp check) (const none)

theorem fine_moment_row_poly :
    ComputableInPolyTime (fun p : (((Ramps×List Int)×GridRows)×(Int×Option ScoreRange))=>
      fineMomentRowCheck p.1.1.1 p.1.1.2 p.1.2 p.2) G OB := by
  exact (optionElimWithInput (body := fun (p : ((Ramps×List Int)×GridRows)×(Int×Option ScoreRange)) (range : ScoreRange)=>
    if profileHullUnbroken p.1.1.1 (p.2.1+range.1) (p.2.1+range.2) then
      some (conditionalFiberZero p.1.1.2 (gridCoarse p.1.2) p.2.1
        (fineErrorPolynomial p.1.1.1 p.1.2 p.2.1 range))
    else none)
    (snd (encPair (encPair R Is) Es) Row).snd' (const (some true)) fine_moment_row_body_poly).of_enc_eq
    (fun p=>by unfold fineMomentRowCheck; cases p.2.2 <;> rfl)

theorem fine_moment_table_checks_poly :
    ComputableInPolyTime (fun p : ((Ramps×Nat)×GridRows)×ScoreRangeTable=>
      p.2.map (fineMomentRowCheck p.1.1.1 (p.2.map Prod.fst) p.1.2)) (encPair H Tab) Obs := by
  let env := fst (encPair H Tab) Row
  let row := snd (encPair H Tab) Row
  let rs := env.fst'.fst'.fst'
  let rows := env.fst'.snd'
  let keys := (map (fst I O)).comp env.snd'
  let each := fine_moment_row_poly.comp (((rs.prod keys).prod rows).prod row)
  exact mapWithInput (f := fun (p : ((Ramps×Nat)×GridRows)×ScoreRangeTable) row=>
    fineMomentRowCheck p.1.1.1 (p.2.map Prod.fst) p.1.2 row) (snd H Tab) each

theorem fine_moment_check_poly :
    ComputableInPolyTime (fun p : (Ramps×Nat)×GridRows=>fineMomentCheck p.1.1 p.1.2 p.2) H OB := by
  let cap := (fst (encPair R U) Es).snd'
  let vs := grid_fiber_vectors_poly.comp (snd (encPair R U) Es)
  let first := capped_score_run_poly.comp (cap.prod vs)
  let check := merge_decisions_poly.comp fine_moment_table_checks_poly
  exact (optionElimWithInput (body := fun (p : (Ramps×Nat)×GridRows) (tab : ScoreRangeTable)=>
    mergeDecisions (tab.map (fineMomentRowCheck p.1.1 (tab.map Prod.fst) p.2)))
    first (const none) check).of_enc_eq (fun p=>by
      unfold fineMomentCheck
      change OB ((cappedScoreRun p.1.2 (gridFiberVectors p.2)).bind
        (fun t=>mergeDecisions (t.map (fineMomentRowCheck p.1.1 (t.map Prod.fst) p.2)))) =
        OB ((cappedScoreRun p.1.2 (gridFiberVectors p.2)).elim none
          (fun t=>mergeDecisions (t.map (fineMomentRowCheck p.1.1 (t.map Prod.fst) p.2))))
      cases cappedScoreRun p.1.2 (gridFiberVectors p.2) <;> rfl)

#print axioms fine_error_polynomial_poly
#print axioms fine_moment_row_poly
#print axioms fine_moment_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
