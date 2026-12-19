import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCustomCoarseHead
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberSecantNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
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
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev Ns := encList N
private abbrev O := encOption V
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev OT := encOption Tab
private abbrev OS := encOption Is
private abbrev ST := encList (encPair I OS)
private abbrev OB := encOption B
private abbrev Obs := encList OB
private abbrev Shift := encPair R I
private abbrev J := encPair Shift V
private abbrev L := encPair I V
private abbrev OL := encOption L
private abbrev G := encPair (encPair R D) (encPair RR V)
private abbrev X := encPair G Ds
private abbrev H := encPair (encPair (encPair R D) (encPair RR U)) Ds
private abbrev F := encPair (encPair H ST) Row
private abbrev M := encPair (encPair (encPair R D) RR) Ds
private abbrev Search := encPair (encPair (encPair R D) N) Ds

abbrev OffsetFiberRequest := (((Ramps×(Nat×Int))×((Nat×Nat)×Nat))×Charges)×FiberSampleTable
abbrev OffsetFiberInput := OffsetFiberRequest×(Int×Option ScoreRange)
abbrev OffsetHeadInput := ((Ramps×(Nat×Int))×(Nat×Nat))×Charges

theorem offset_coeff_poly :
    ComputableInPolyTime (fun p : (Nat×Nat)×Int => offsetCoeff p.1.1 p.1.2 p.2)
      (encPair RR I) I := by
  let scale := intBin_natCast.comp (fst RR I).fst'
  let offset := intBin_natCast.comp (fst RR I).snd'
  exact intBin_div' (intBin_add' (snd RR I) offset) scale

theorem offset_break_poly :
    ComputableInPolyTime (fun p : Nat×Int => offsetBreak p.1 p.2) D N := by
  let s := fst N I
  let w := snd N I
  let rem := intBin_mod' w (intBin_natCast.comp s)
  exact binary_sub' s (intBin_natAbs.comp rem)

theorem offset_candidates_poly :
    ComputableInPolyTime (fun p : Nat×Charges => offsetCandidates p.1 p.2) (encPair N Ds) Ns := by
  let Q := encPair N Ds
  let each := offset_break_poly.comp ((fst Q D).fst'.prod (snd Q D).snd')
  let breaks := mapWithInput (f := fun (p : Nat×Charges) (d : Nat×Int) => offsetBreak p.1 d.2) (snd N Ds) each
  let unique := (CanonicalResidual.AutarkyProfile.dedup_poly N).comp (cons' (const 0) breaks)
  exact filterWithInput (test := fun (p : Nat×Charges) k => decide (k<p.1)) unique
    (binary_lt' (snd Q N) (fst Q N).fst')

theorem candidate_fiber_line_poly :
    ComputableInPolyTime (fun p : ((Ramps×Int)×ScoreRange)×FiberSamples =>
      candidateFiberLine p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair J OS) OL := by
  let p := fst J OS
  let affine := head_interval_line_poly.comp p
  let good := head_interval_check_poly.comp p
  let regular := (optionSome L).comp ((const (encOut := I) 1).prod affine)
  let secant := endpoint_secant_poly.comp p
  have alternate := optionElimWithInput (body := fun (p : ((Ramps×Int)×ScoreRange)×FiberSamples) _ =>
      some (endpointSecant p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2)) (snd J OS) (const none)
    ((optionSome L).comp (secant.comp (fst (encPair J OS) Is)))
  exact (good.ite regular alternate).of_enc_eq (fun p => by
    unfold candidateFiberLine
    cases p.2 <;> simp)

theorem offset_original_vectors_poly :
    ComputableInPolyTime (fun p : (Nat×Nat)×Charges => customOriginalVectors (offsetCoeff p.1.1 p.1.2) p.2)
      (encPair RR Ds) Vs := by
  let Q := encPair RR Ds
  let w := (snd Q D).snd'
  let c := offset_coeff_poly.comp ((fst Q D).fst'.prod w)
  exact mapWithInput (f := fun (p : (Nat×Nat)×Charges) (d : Nat×Int) => (offsetCoeff p.1.1 p.1.2 d.2,d.2))
    (snd RR Ds) (c.prod w)

theorem offset_corrected_vectors_poly :
    ComputableInPolyTime (fun p : ((Ramps×(Nat×Int))×((Nat×Nat)×(Int×Int)))×Charges =>
      customCorrectedVectors p.1.1.1 p.1.1.2 (offsetCoeff p.1.2.1.1 p.1.2.1.2) p.1.2.2.1 p.1.2.2.2 p.2)
      X Vs := by
  let ctx := (fst X D).fst'
  let rs := ctx.fst'.fst'
  let head := ctx.fst'.snd'.snd'
  let den := ctx.snd'.snd'.fst'
  let num := ctx.snd'.snd'.snd'
  let w := (snd X D).snd'
  let c := offset_coeff_poly.comp (ctx.snd'.fst'.prod w)
  let val := patch_pair_value_poly.comp (rs.prod (head.prod w))
  let corrected := intBin_sub' (intBin_mul' den val) (intBin_mul' num w)
  exact mapWithInput (f := fun (p : ((Ramps×(Nat×Int))×((Nat×Nat)×(Int×Int)))×Charges) (d : Nat×Int) =>
      (offsetCoeff p.1.2.1.1 p.1.2.1.2 d.2,p.1.2.2.1*patchPairValue p.1.1.1 p.1.1.2.2 d.2-p.1.2.2.2*d.2))
    (snd G Ds) (c.prod corrected)

theorem offset_fiber_check_poly :
    ComputableInPolyTime (fun p : OffsetFiberInput =>
      customFiberCheck p.1.1.1.1.1 p.1.1.1.1.2 (offsetCoeff p.1.1.1.2.1.1 p.1.1.1.2.1.2)
        p.1.1.1.2.2 p.1.1.2 p.1.2 p.2) F OB := by
  let ctx := fst F V
  let env := ctx.fst'.fst'
  let header := env.fst'
  let rs := header.fst'.fst'
  let d := header.fst'.snd'
  let offsets := header.snd'.fst'
  let cap := header.snd'.snd'
  let bs := env.snd'
  let samples := ctx.fst'.snd'
  let key := ctx.snd'.fst'
  let range := snd F V
  let args := (rs.prod d.snd').prod range
  let lookup := fiber_sample_lookup_poly.comp (samples.prod key)
  let line := candidate_fiber_line_poly.comp (args.prod lookup)
  let fr := fst (encPair F V) L
  let chosen := snd (encPair F V) L
  let vectors := offset_corrected_vectors_poly.comp
    (((rs.prod d).comp fr).prod ((offsets.comp fr).prod (chosen.fst'.prod chosen.snd'.fst')) |>.prod (bs.comp fr))
  let run := capped_score_run_poly.comp ((cap.comp fr).prod vectors)
  let context := fst (encPair (encPair F V) L) Tab
  let tab := snd (encPair (encPair F V) L) Tab
  let hit := score_lookup_poly.comp (tab.prod ((key.comp fr).comp context))
  let b := context.snd'.snd'.snd'
  let expected := (optionSome V).comp (b.prod b)
  let check := (optionSome B).comp (beq hit expected)
  have scan : ComputableInPolyTime (fun p : (OffsetFiberInput×ScoreRange)×(Int×(Int×Int)) =>
    (cappedScoreRun p.1.1.1.1.1.2.2 (customCorrectedVectors p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2
      (offsetCoeff p.1.1.1.1.1.2.1.1 p.1.1.1.1.1.2.1.2) p.2.1 p.2.2.1 p.1.1.1.1.2)).map
      fun tab => scoreLookup tab p.1.1.2.1==some (p.2.2.2,p.2.2.2)) (encPair (encPair F V) L) OB :=
    (optionElimWithInput (body := fun (p : (OffsetFiberInput×ScoreRange)×(Int×(Int×Int))) tab =>
      some (scoreLookup tab p.1.1.2.1==some (p.2.2.2,p.2.2.2))) run (const none) check).of_enc_eq
      (fun p => by simp; cases cappedScoreRun _ _ <;> rfl)
  have body := optionElimWithInput (body := fun (p : OffsetFiberInput×ScoreRange) l =>
    (cappedScoreRun p.1.1.1.1.2.2 (customCorrectedVectors p.1.1.1.1.1.1 p.1.1.1.1.1.2
      (offsetCoeff p.1.1.1.1.2.1.1 p.1.1.1.1.2.1.2) l.1 l.2.1 p.1.1.1.2)).map
      fun tab => scoreLookup tab p.1.2.1==some (l.2.2,l.2.2)) line (const none) scan
  exact (optionElimWithInput (body := fun (p : OffsetFiberInput) range =>
    (candidateFiberLine p.1.1.1.1.1 p.1.1.1.1.2.2 range (fiberSampleLookup p.1.2 p.2.1)).bind fun l =>
      (cappedScoreRun p.1.1.1.2.2 (customCorrectedVectors p.1.1.1.1.1 p.1.1.1.1.2
        (offsetCoeff p.1.1.1.2.1.1 p.1.1.1.2.1.2) l.1 l.2.1 p.1.1.2)).map
        fun tab => scoreLookup tab p.2.1==some (l.2.2,l.2.2))
    (snd (encPair H ST) Row).snd' (const (encOut := OB) (some true))
    (body.of_enc_eq (fun p => by simp; cases candidateFiberLine _ _ _ _ <;> rfl))).of_enc_eq
    (fun p => by cases h : p.2.2 <;> simp [customFiberCheck,h])

theorem offset_custom_head_poly :
    ComputableInPolyTime (fun p : OffsetHeadInput =>
      customHeadCheck p.1.1.1 p.1.1.2 (offsetCoeff p.1.2.1 p.1.2.2) p.2) M OB := by
  let ctx := fst (encPair (encPair R D) RR) Ds
  let rs := ctx.fst'.fst'
  let offsets := ctx.snd'
  let bs := snd (encPair (encPair R D) RR) Ds
  let cap := coarse_head_cap_poly.comp (rs.prod bs)
  let vs := offset_original_vectors_poly.comp (offsets.prod bs)
  let first := capped_score_run_poly.comp (cap.prod vs)
  let a := fst M Tab
  let header := a.fst'
  let tab := snd M Tab
  let keys := (map (fst I O)).comp tab
  let samples := fiber_sample_run_poly.comp (((const (encOut := U) 2).prod keys).prod (vs.comp a))
  let budget := ((header.fst'.prod (header.snd'.prod (cap.comp a))).prod a.snd')
  let p := fst (encPair M Tab) Row
  let each := offset_fiber_check_poly.comp (((budget.prod samples).comp p).prod (snd (encPair M Tab) Row))
  have mapped := mapWithInput (f := fun (p : OffsetHeadInput×ScoreRangeTable) row =>
      customFiberCheck p.1.1.1.1 p.1.1.1.2 (offsetCoeff p.1.1.2.1 p.1.1.2.2)
        (coarseHeadCap p.1.1.1.1 p.1.2) p.1.2
        (fiberSampleRun 2 (p.2.map Prod.fst) (customOriginalVectors (offsetCoeff p.1.1.2.1 p.1.1.2.2) p.1.2)) row)
    (snd M Tab) each
  have body : ComputableInPolyTime (fun p : OffsetHeadInput×ScoreRangeTable =>
    mergeDecisions (p.2.map (customFiberCheck p.1.1.1.1 p.1.1.1.2 (offsetCoeff p.1.1.2.1 p.1.1.2.2)
      (coarseHeadCap p.1.1.1.1 p.1.2) p.1.2
      (fiberSampleRun 2 (p.2.map Prod.fst) (customOriginalVectors (offsetCoeff p.1.1.2.1 p.1.1.2.2) p.1.2))))) (encPair M Tab) OB :=
      merge_decisions_poly.comp mapped
  exact (optionElimWithInput (body := fun (p : OffsetHeadInput) tab =>
      mergeDecisions (tab.map (customFiberCheck p.1.1.1 p.1.1.2 (offsetCoeff p.1.2.1 p.1.2.2)
        (coarseHeadCap p.1.1.1 p.2) p.2 (fiberSampleRun 2 (tab.map Prod.fst)
          (customOriginalVectors (offsetCoeff p.1.2.1 p.1.2.2) p.2)))))
    first (const none) body).of_enc_eq
    (fun p => by simp [customHeadCheck]; cases cappedScoreRun _ _ <;> rfl)

theorem first_head_decision_poly : ComputableInPolyTime firstHeadDecision Obs OB := by
  have no := anyWithInput (test := fun (_ : List (Option Bool)) x => x==some false)
    (id' (encIn := Obs)) (beq (snd Obs OB) (const (encOut := OB) (some false)))
  have yes := anyWithInput (test := fun (_ : List (Option Bool)) x => x==some true)
    (id' (encIn := Obs)) (beq (snd Obs OB) (const (encOut := OB) (some true)))
  exact no.ite (const (encOut := OB) (some false)) (yes.ite (const (encOut := OB) (some true)) (const none))

theorem offset_head_search_poly :
    ComputableInPolyTime (fun p : ((Ramps×(Nat×Int))×Nat)×Charges =>
      offsetHeadSearch p.1.1.1 p.1.1.2 p.1.2 p.2) Search OB := by
  let a := fst (encPair (encPair R D) N) Ds
  let scale := a.snd'
  let bs := snd (encPair (encPair R D) N) Ds
  let candidates := offset_candidates_poly.comp (scale.prod bs)
  let p := fst Search N
  let k := snd Search N
  let env := p.fst'
  let each := offset_custom_head_poly.comp ((env.fst'.prod (env.snd'.prod k)).prod p.snd')
  exact first_head_decision_poly.comp (mapWithInput (f := fun (p : ((Ramps×(Nat×Int))×Nat)×Charges) k =>
    customHeadCheck p.1.1.1 p.1.1.2 (offsetCoeff p.1.2 k) p.2) candidates each)

#print axioms offset_candidates_poly
#print axioms offset_custom_head_poly
#print axioms offset_head_search_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective


