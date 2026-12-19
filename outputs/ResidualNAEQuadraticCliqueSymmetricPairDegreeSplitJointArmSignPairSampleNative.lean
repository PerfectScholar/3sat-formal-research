import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairSample
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairCountFoldNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberMomentCheckNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Is := encList I
private abbrev H := encPair V (encOption Is)
private abbrev Hs := encList H
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev P := encPair H H
private abbrev Ps := encList P
private abbrev Row := encPair P N
private abbrev Tab := encList Row
private abbrev T := encPair I Ds
private abbrev Ts := encList T
private abbrev A := encPair R Ds
private abbrev Count := encPair (encPair A Ds) P
private abbrev M := encPair A P
private abbrev S := encPair M Ts

theorem sign_pair_count_lookup_poly :
    ComputableInPolyTime (fun p : SignPairCountTable×SignPairState=>signPairCountLookup p.1 p.2) (encPair Tab P) N := by
  let env := fst (encPair Tab P) Row
  let row := snd (encPair Tab P) Row
  let found := findWithInput (test:=fun (p : SignPairCountTable×SignPairState) e=>e.1==p.2)
    (fst Tab P) (beq row.fst' env.snd')
  exact (optionElimWithInput (body:=fun (_ : SignPairCountTable×SignPairState) e=>e.2)
    found (const 0) row.snd').of_enc_eq (fun p=>by
      unfold signPairCountLookup
      cases p.1.find? (fun e=>e.1==p.2) <;> rfl)

theorem sign_pair_computed_count_poly :
    ComputableInPolyTime (fun p : ((Ramps×Charges)×SpinConditions)×SignPairState=>
      signPairComputedCount p.1.1.1 p.1.1.2 p.1.2 p.2) Count N := by
  let env := fst (encPair A Ds) P
  let k := snd (encPair A Ds) P
  let run := sign_pair_count_run_poly.comp env
  let read := sign_pair_count_lookup_poly.comp ((snd Count Tab).prod (k.comp (fst Count Tab)))
  exact (optionElimWithInput (body:=fun (p : ((Ramps×Charges)×SpinConditions)×SignPairState) tab=>
    signPairCountLookup tab p.2) run (const 0) read).of_enc_eq (fun p=>by
      unfold signPairComputedCount
      simp only [Function.comp_apply]
      cases signPairCountRun p.1.1.1 p.1.2 p.1.1.2 <;> rfl)

private theorem sign_pair_conditional_term_poly :
    ComputableInPolyTime (fun p : (((Ramps×Charges)×SignPairState)×ConditionalPolynomial)×ConditionalTerm=>
      p.2.1*(signPairComputedCount p.1.1.1.1 p.1.1.1.2 p.2.2 p.1.1.2:Int)) (encPair S T) I := by
  let env := fst S T
  let t := snd S T
  let data := env.fst'.fst'
  let k := env.fst'.snd'
  let count := sign_pair_computed_count_poly.comp ((data.prod t.snd').prod k)
  exact intBin_mul' t.fst' (intBin_natCast.comp count)

theorem sign_pair_conditional_sum_poly :
    ComputableInPolyTime (fun p : ((Ramps×Charges)×SignPairState)×ConditionalPolynomial=>
      signPairConditionalSum p.1.1.1 p.1.1.2 p.1.2 p.2) S I := by
  let terms := mapWithInput (f:=fun (p : ((Ramps×Charges)×SignPairState)×ConditionalPolynomial) (t : ConditionalTerm)=>
    t.1*(signPairComputedCount p.1.1.1 p.1.1.2 t.2 p.1.2:Int)) (snd M Ts) sign_pair_conditional_term_poly
  exact intBin_sum.comp terms

theorem sign_pair_conditional_zero_poly :
    ComputableInPolyTime (fun p : ((Ramps×Charges)×SignPairState)×ConditionalPolynomial=>
      signPairConditionalZero p.1.1.1 p.1.1.2 p.1.2 p.2) S B := by
  let ts := snd M Ts
  let square := conditional_product_poly.comp (ts.prod ts)
  let value := sign_pair_conditional_sum_poly.comp ((fst M Ts).prod square)
  exact beq value (const 0)

theorem sign_field_mid_poly :
    ComputableInPolyTime (fun p : Int×Int=>signFieldMid p.1 p.2) V I :=
  intBin_div' (intBin_add' (fst I I) (snd I I)) (const 2)

theorem sign_pair_range_poly : ComputableInPolyTime signPairRange P V := by
  let a := (fst H H).fst'
  let b := (snd H H).fst'
  let lo := sign_field_mid_poly.comp (a.fst'.prod b.fst')
  let hi := sign_field_mid_poly.comp (a.snd'.prod b.snd')
  exact lo.prod hi

theorem sign_pair_error_terms_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×SignPairState=>signPairErrorTerms p.1.1 p.1.2 p.2) M Ts := by
  let env := fst A P
  let rs := env.fst'
  let bs := env.snd'
  let range := sign_pair_range_poly.comp (snd A P)
  let l := fine_fiber_target_poly.comp ((rs.prod (const (encOut:=I) 0)).prod range)
  let m := sampled_patch_poly.comp env
  let terms := energy_condition_terms_poly.comp m
  let scaled := conditional_scale_poly.comp (l.fst'.prod terms)
  let linear := linear_condition_terms_poly.comp ((intBin_neg.comp l.snd'.fst').prod bs)
  let bias := (intBin_neg.comp l.snd'.snd').prod (const (encOut:=Ds) [])
  exact listAppend' (listAppend' scaled linear) (cons' bias (const []))

theorem sign_pair_component_check_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×SignPairState=>signPairComponentCheck p.1.1 p.1.2 p.2) M B := by
  let env := fst A P
  let range := sign_pair_range_poly.comp (snd A P)
  let pass := positive_hull_check_poly.comp (env.fst'.prod range)
  let check := sign_pair_conditional_zero_poly.comp (id'.prod sign_pair_error_terms_poly)
  exact bool_and' pass check

attribute [local irreducible] signPairComponentCheck

theorem sign_pair_sample_check_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>signPairSampleCheck p.1 p.2) A B := by
  let rs := fst R Ds
  let bs := snd R Ds
  let zero := allWithInput (test:=fun (_ : Ramps×Charges) (r : Ramp)=>r.2==0) rs
    (beq (snd A RR).snd' (const 0))
  let weights := (map (snd N I)).comp bs
  let geo := sign_hull_run_poly.comp (rs.prod weights)
  let states := sign_pair_states_poly.comp (snd A Hs)
  have frame : ComputableInPolyTime (fun p : ((Ramps×Charges)×List SignHullSummary)×SignPairState=>(p.1.1,p.2))
      (encPair (encPair A Hs) P) M :=
    (fst (encPair A Hs) P).fst'.prod (snd (encPair A Hs) P)
  have each : ComputableInPolyTime (fun p : ((Ramps×Charges)×List SignHullSummary)×SignPairState=>
      signPairComponentCheck p.1.1.1 p.1.1.2 p.2) (encPair (encPair A Hs) P) B :=
    sign_pair_component_check_poly.comp' frame
  have body : ComputableInPolyTime (fun p : (Ramps×Charges)×List SignHullSummary=>
      (signPairStates p.2).all (signPairComponentCheck p.1.1 p.1.2)) (encPair A Hs) B :=
    allWithInput (test:=fun (p : (Ramps×Charges)×List SignHullSummary) (k : SignPairState)=>
      signPairComponentCheck p.1.1 p.1.2 k) states each
  let main := optionElimWithInput (body:=fun (p : Ramps×Charges) (hs : List SignHullSummary)=>
    (signPairStates hs).all (signPairComponentCheck p.1 p.2)) geo (const false) body
  exact (zero.ite (const true) main).of_enc_eq (fun p=>by
    unfold signPairSampleCheck
    simp only [Function.comp_apply]
    cases p.1.all (fun r=>r.2==0)
    <;> cases signHullRun p.1 (p.2.map Prod.snd)
    <;> rfl)

theorem sign_pair_sample_decision_poly :
    ∃ check : Ramps×Charges→Bool,
      ComputableInPolyTime check A B ∧
      ∀ rs bs,(bs.map Prod.fst).Nodup → (check (rs,bs)=true↔SampleFits rs bs) :=
  ⟨fun p=>signPairSampleCheck p.1 p.2,sign_pair_sample_check_poly,fun _ _ h=>sign_pair_sample_exact h⟩

#print axioms sign_pair_conditional_zero_poly
#print axioms sign_pair_component_check_poly
#print axioms sign_pair_sample_check_poly
#print axioms sign_pair_sample_decision_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
