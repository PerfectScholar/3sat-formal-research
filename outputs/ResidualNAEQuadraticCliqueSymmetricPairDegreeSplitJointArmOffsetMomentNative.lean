import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetMoment
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmBucketMomentNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetHeadNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev Ns := encList N
private abbrev V := encPair I I
private abbrev E := encPair N V
private abbrev Es := encList E
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev A := encPair R Ds
private abbrev W := encPair RR Ds
private abbrev G := encPair (encPair A RR) N
private abbrev Row := encPair I (encOption V)
private abbrev Tab := encList Row
private abbrev OT := encOption Tab
private abbrev OB := encOption B
private abbrev Obs := encList OB

theorem offset_moment_rows_poly :
    ComputableInPolyTime (fun p : (Nat×Nat)×Charges=>offsetMomentRows p.1.1 p.1.2 p.2) W Es := by
  let env := fst W D
  let d := snd W D
  let scale := intBin_natCast.comp env.fst'.fst'
  let q := offset_coeff_poly.comp (env.fst'.prod d.snd')
  let base := intBin_mul' scale q
  let fine := intBin_sub' d.snd' base
  exact mapWithInput (f := fun (p : (Nat×Nat)×Charges) d=>
    let base := (p.1.1:Int)*offsetCoeff p.1.1 p.1.2 d.2
    (d.1,base,d.2-base)) (snd RR Ds) (d.fst'.prod (base.prod fine))

theorem offset_moment_candidate_rows_poly :
    ComputableInPolyTime (fun p : ((Ramps×Charges)×Ramp)×Nat=>
      offsetMomentRows (max 1 p.1.2.1) p.2 p.1.1.2) G Es := by
  let ctx := fst (encPair A RR) N
  let scale := binary_max' (const 1) ctx.snd'.fst'
  exact offset_moment_rows_poly.comp ((scale.prod (snd (encPair A RR) N)).prod ctx.fst'.snd')

theorem offset_moment_prepare_poly :
    ComputableInPolyTime (fun p : ((Ramps×Charges)×Ramp)×Nat=>
      cappedScoreRun (coarseHeadCap p.1.1.1 p.1.1.2)
        (gridFiberVectors (offsetMomentRows (max 1 p.1.2.1) p.2 p.1.1.2))) G OT := by
  let ctx := fst (encPair A RR) N
  let cap := coarse_head_cap_poly.comp ctx.fst'
  let vs := grid_fiber_vectors_poly.comp offset_moment_candidate_rows_poly
  exact capped_score_run_poly.comp (cap.prod vs)

theorem offset_moment_prepared_check_poly :
    ComputableInPolyTime (fun p : (((Ramps×Charges)×Ramp)×Nat)×ScoreRangeTable=>
      mergeDecisions (p.2.map (fineMomentRowCheck p.1.1.1.1 (p.2.map Prod.fst)
        (offsetMomentRows (max 1 p.1.1.2.1) p.1.2 p.1.1.1.2)))) (encPair G Tab) OB := by
  let frame := fst G Tab
  let ctx := frame.fst'.fst'
  let rs := ctx.fst'
  let cap := coarse_head_cap_poly.comp ctx
  let rows := offset_moment_candidate_rows_poly.comp frame
  let check := fine_moment_table_checks_poly.comp (((rs.prod cap).prod rows).prod (snd G Tab))
  exact merge_decisions_poly.comp check

theorem offset_moment_candidate_poly :
    ComputableInPolyTime (fun p : ((Ramps×Charges)×Ramp)×Nat=>
      offsetMomentCandidate p.1.1.1 p.1.1.2 p.1.2 p.2) G OB := by
  let ctx := fst (encPair A RR) N
  let offset := snd (encPair A RR) N
  let scale := binary_max' (const 1) ctx.snd'.fst'
  let guard := bool_and' (binary_lt' (const 0) ctx.snd'.snd') (binary_lt' offset scale)
  let run := optionElimWithInput (body := fun (p : ((Ramps×Charges)×Ramp)×Nat) (tab : ScoreRangeTable)=>
    mergeDecisions (tab.map (fineMomentRowCheck p.1.1.1 (tab.map Prod.fst)
      (offsetMomentRows (max 1 p.1.2.1) p.2 p.1.1.2))))
    offset_moment_prepare_poly (const (encOut:=OB) (some false)) offset_moment_prepared_check_poly
  exact (guard.ite run (const none)).of_enc_eq (fun p=>by
    let ready := cappedScoreRun (coarseHeadCap p.1.1.1 p.1.1.2)
      (gridFiberVectors (offsetMomentRows (max 1 p.1.2.1) p.2 p.1.1.2))
    let check := fun tab : ScoreRangeTable=>mergeDecisions (tab.map
      (fineMomentRowCheck p.1.1.1 (tab.map Prod.fst) (offsetMomentRows (max 1 p.1.2.1) p.2 p.1.1.2)))
    change OB (if 0<p.1.2.2 ∧ p.2<max 1 p.1.2.1 then
      match ready with | none=>some false | some tab=>check tab
      else none) =
      OB (if (decide (0<p.1.2.2) && decide (p.2<max 1 p.1.2.1))=true then
        ready.elim (some false) check else none)
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : 0<p.1.2.2 ∧ p.2<max 1 p.1.2.1
    · rw [ite_eq_left h,ite_eq_left h]
      cases ready <;> rfl
    · rw [ite_eq_right h,ite_eq_right h])
theorem offset_moment_ramp_results_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×Ramp=>
      (offsetCandidates (max 1 p.2.1) p.1.2).map fun offset=>
        offsetMomentCandidate p.1.1 p.1.2 p.2 offset) (encPair A RR) Obs := by
  let scale := binary_max' (const 1) (snd A RR).fst'
  let bs := (fst A RR).snd'
  let candidates := offset_candidates_poly.comp (scale.prod bs)
  exact mapWithInput (f := fun (p : (Ramps×Charges)×Ramp) offset=>
    offsetMomentCandidate p.1.1 p.1.2 p.2 offset) candidates offset_moment_candidate_poly

theorem offset_moment_results_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>offsetMomentResults p.1 p.2) A Obs := by
  let mapped := mapWithInput (f := fun (p : Ramps×Charges) (r : Ramp)=>
    (offsetCandidates (max 1 r.1) p.2).map fun offset=>
      offsetMomentCandidate p.1 p.2 r offset) (fst R Ds) offset_moment_ramp_results_poly
  exact ((flatten OB).comp mapped).of_enc_eq (fun p=>by simp [offsetMomentResults,List.flatMap_def])

theorem offset_moment_sample_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>offsetMomentSample p.1 p.2) A OB := by
  let run := first_head_decision_poly.comp offset_moment_results_poly
  have body : ComputableInPolyTime (fun p : (Ramps×Charges)×Bool=>some p.2) (encPair A B) OB :=
    (optionSome B).comp (snd A B)
  exact (optionElimWithInput (body := fun (_ : Ramps×Charges) b=>some b)
    run bucket_moment_sample_poly body).of_enc_eq (fun p=>by
      unfold offsetMomentSample
      change OB (match firstHeadDecision (offsetMomentResults p.1 p.2) with
        | some b => some b
        | none => bucketMomentSample p.1 p.2) =
        OB ((firstHeadDecision (offsetMomentResults p.1 p.2)).elim (bucketMomentSample p.1 p.2) (fun b=>some b))
      cases firstHeadDecision (offsetMomentResults p.1 p.2) <;> rfl)

#print axioms offset_moment_prepare_poly
#print axioms offset_moment_candidate_poly
#print axioms offset_moment_sample_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
