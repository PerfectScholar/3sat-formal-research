import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberSamplesNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseHeadCheckNative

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
private abbrev O := encOption V
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev OT := encOption Tab
private abbrev OB := encOption B
private abbrev Obs := encList OB
private abbrev OS := encOption Is
private abbrev ST := encList (encPair I OS)
private abbrev Shift := encPair R I
private abbrev J := encPair Shift V
private abbrev L := encPair I V
private abbrev G := encPair (encPair R D) (encPair N V)
private abbrev X := encPair G Ds
private abbrev H := encPair (encPair (encPair R D) (encPair N U)) Ds
private abbrev F := encPair (encPair H ST) Row
private abbrev M := encPair (encPair (encPair R D) N) Ds

abbrev FiberHeadRequest := (((Ramps×(Nat×Int))×(Nat×Nat))×Charges)×FiberSampleTable
abbrev FiberSecantRequest := FiberHeadRequest×(Int×Option ScoreRange)
abbrev CoarseHeadRequest := ((Ramps×(Nat×Int))×Nat)×Charges

theorem endpoint_secant_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×(Int×Int) =>
      endpointSecant p.1.1 p.1.2 p.2.1 p.2.2) J L := by
  let ctx := fst Shift V
  let lo := (snd Shift V).fst'
  let hi := (snd Shift V).snd'
  let w := ctx.snd'
  let rs := ctx.fst'
  let a := patch_pair_value_poly.comp (rs.prod (w.prod lo))
  let b := patch_pair_value_poly.comp (rs.prod (w.prod hi))
  let den := intBin_sub' hi lo
  let num := intBin_sub' b a
  let offset := intBin_sub' (intBin_mul' den a) (intBin_mul' num lo)
  let simple := (const (encOut := I) 1).prod ((const (encOut := I) 0).prod a)
  exact ((beq lo hi).ite simple (den.prod (num.prod offset))).of_enc_eq
    (fun p => by simp [endpointSecant])

theorem secant_corrected_vectors_poly :
    ComputableInPolyTime (fun p : ((Ramps×(Nat×Int))×(Nat×(Int×Int)))×Charges =>
      secantCorrectedVectors p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) X Vs := by
  let ctx := (fst X D).fst'
  let rs := ctx.fst'.fst'
  let head := ctx.fst'.snd'.snd'
  let t := intBin_natCast.comp ctx.snd'.fst'
  let den := ctx.snd'.snd'.fst'
  let num := ctx.snd'.snd'.snd'
  let w := (snd X D).snd'
  let val := patch_pair_value_poly.comp (rs.prod (head.prod w))
  let score := intBin_sub' (intBin_mul' den val) (intBin_mul' num w)
  exact mapWithInput (f := fun (p : ((Ramps×(Nat×Int))×(Nat×(Int×Int)))×Charges) d =>
      (d.2/(p.1.2.1:Int),p.1.2.2.1*patchPairValue p.1.1.1 p.1.1.2.2 d.2-p.1.2.2.2*d.2))
    (snd G Ds) ((intBin_div' w t).prod score)

theorem fiber_secant_check_poly :
    ComputableInPolyTime (fun p : FiberSecantRequest =>
      fiberSecantCheck p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2) F OB := by
  let ctx := fst F V
  let env := ctx.fst'.fst'
  let header := env.fst'
  let rs := header.fst'.fst'
  let d := header.fst'.snd'
  let t := header.snd'.fst'
  let cap := header.snd'.snd'
  let bs := env.snd'
  let samples := ctx.fst'.snd'
  let key := ctx.snd'.fst'
  let range := snd F V
  let args := (rs.prod d.snd').prod range
  let line := endpoint_secant_poly.comp args
  let vectors := secant_corrected_vectors_poly.comp
    (((rs.prod d).prod (t.prod (line.fst'.prod line.snd'.fst'))).prod bs)
  let run := capped_score_run_poly.comp (cap.prod vectors)
  let frame := fst (encPair F V) Tab
  let hit := score_lookup_poly.comp ((snd (encPair F V) Tab).prod (key.comp frame))
  let b := line.snd'.snd'.comp frame
  let expected := (optionSome V).comp (b.prod b)
  let check := (optionSome B).comp (beq hit expected)
  have scan : ComputableInPolyTime (fun p : FiberSecantRequest×ScoreRange =>
      let l := endpointSecant p.1.1.1.1.1.1 p.1.1.1.1.1.2.2 p.2.1 p.2.2
      (cappedScoreRun p.1.1.1.1.2.2 (secantCorrectedVectors p.1.1.1.1.1.1
        p.1.1.1.1.1.2 p.1.1.1.1.2.1 l.1 l.2.1 p.1.1.1.2)).map
        fun tab => scoreLookup tab p.1.2.1==some (l.2.2,l.2.2)) (encPair F V) OB :=
    (optionElimWithInput (body := fun (p : FiberSecantRequest×ScoreRange) tab =>
      let l := endpointSecant p.1.1.1.1.1.1 p.1.1.1.1.1.2.2 p.2.1 p.2.2
      some (scoreLookup tab p.1.2.1==some (l.2.2,l.2.2))) run (const none) check).of_enc_eq
      (fun p => by simp; cases cappedScoreRun _ _ <;> rfl)
  let lookup := fiber_sample_lookup_poly.comp (samples.prod key)
  have body : ComputableInPolyTime (fun p : FiberSecantRequest×ScoreRange =>
      (fiberSampleLookup p.1.1.2 p.1.2.1).bind fun _ =>
        let l := endpointSecant p.1.1.1.1.1.1 p.1.1.1.1.1.2.2 p.2.1 p.2.2
        (cappedScoreRun p.1.1.1.1.2.2 (secantCorrectedVectors p.1.1.1.1.1.1
          p.1.1.1.1.1.2 p.1.1.1.1.2.1 l.1 l.2.1 p.1.1.1.2)).map
          fun tab => scoreLookup tab p.1.2.1==some (l.2.2,l.2.2)) (encPair F V) OB :=
    (optionElimWithInput (body := fun (p : FiberSecantRequest×ScoreRange) _ =>
      let l := endpointSecant p.1.1.1.1.1.1 p.1.1.1.1.1.2.2 p.2.1 p.2.2
      (cappedScoreRun p.1.1.1.1.2.2 (secantCorrectedVectors p.1.1.1.1.1.1
        p.1.1.1.1.1.2 p.1.1.1.1.2.1 l.1 l.2.1 p.1.1.1.2)).map
        fun tab => scoreLookup tab p.1.2.1==some (l.2.2,l.2.2))
      lookup (const none) (scan.comp (fst (encPair F V) Is))).of_enc_eq
        (fun p => by simp; cases fiberSampleLookup _ _ <;> rfl)
  exact (optionElimWithInput (body := fun (p : FiberSecantRequest) range =>
    (fiberSampleLookup p.1.2 p.2.1).bind fun _ =>
      let l := endpointSecant p.1.1.1.1.1 p.1.1.1.1.2.2 range.1 range.2
      (cappedScoreRun p.1.1.1.2.2 (secantCorrectedVectors p.1.1.1.1.1
        p.1.1.1.1.2 p.1.1.1.2.1 l.1 l.2.1 p.1.1.2)).map
        fun tab => scoreLookup tab p.2.1==some (l.2.2,l.2.2))
    (snd (encPair H ST) Row).snd' (const (encOut := OB) (some true)) body).of_enc_eq
      (fun p => by cases h : p.2.2 <;> simp [fiberSecantCheck,h])

theorem fiber_head_with_secant_poly :
    ComputableInPolyTime (fun p : FiberSecantRequest =>
      fiberHeadWithSecant p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2) F OB := by
  let regular := fiber_head_check_poly.comp ((fst (encPair H ST) Row).fst'.prod (snd (encPair H ST) Row))
  exact (optionElimWithInput (body := fun (_ : FiberSecantRequest) b => some b)
    regular fiber_secant_check_poly ((optionSome B).comp (snd F B))).of_enc_eq
    (fun p => by unfold fiberHeadWithSecant; simp; cases fiberHeadCheck _ _ _ _ _ _ <;> rfl)

theorem coarse_head_with_secant_poly :
    ComputableInPolyTime (fun p : CoarseHeadRequest => coarseHeadWithSecant p.1.1.1 p.1.1.2 p.1.2 p.2) M OB := by
  let ctx := fst (encPair (encPair R D) N) Ds
  let rs := ctx.fst'.fst'
  let t := ctx.snd'
  let bs := snd (encPair (encPair R D) N) Ds
  let cap := coarse_head_cap_poly.comp (rs.prod bs)
  let vs := coarse_original_vectors_poly.comp (t.prod bs)
  let first := capped_score_run_poly.comp (cap.prod vs)
  let a := fst M Tab
  let header := a.fst'
  let tab := snd M Tab
  let keys := (map (fst I O)).comp tab
  let samples := fiber_sample_run_poly.comp (((const (encOut := U) 2).prod keys).prod (vs.comp a))
  let budget := ((header.fst'.prod (header.snd'.prod (cap.comp a))).prod a.snd')
  let p := fst (encPair M Tab) Row
  let each := fiber_head_with_secant_poly.comp (((budget.prod samples).comp p).prod (snd (encPair M Tab) Row))
  have mapped := mapWithInput (f := fun (p : CoarseHeadRequest×ScoreRangeTable) row =>
      fiberHeadWithSecant p.1.1.1.1 p.1.1.1.2 p.1.1.2 (coarseHeadCap p.1.1.1.1 p.1.2) p.1.2
        (fiberSampleRun 2 (p.2.map Prod.fst) (coarseOriginalVectors p.1.1.2 p.1.2)) row) (snd M Tab) each
  have body : ComputableInPolyTime (fun p : CoarseHeadRequest×ScoreRangeTable =>
      mergeDecisions (p.2.map (fiberHeadWithSecant p.1.1.1.1 p.1.1.1.2 p.1.1.2
        (coarseHeadCap p.1.1.1.1 p.1.2) p.1.2
        (fiberSampleRun 2 (p.2.map Prod.fst) (coarseOriginalVectors p.1.1.2 p.1.2))))) (encPair M Tab) OB :=
    merge_decisions_poly.comp mapped
  exact (optionElimWithInput (body := fun (p : CoarseHeadRequest) tab =>
      mergeDecisions (tab.map (fiberHeadWithSecant p.1.1.1 p.1.1.2 p.1.2
        (coarseHeadCap p.1.1.1 p.2) p.2 (fiberSampleRun 2 (tab.map Prod.fst) (coarseOriginalVectors p.1.2 p.2)))))
    first (const none) body).of_enc_eq
      (fun p => by simp [coarseHeadWithSecant]; cases cappedScoreRun _ _ <;> rfl)

#print axioms endpoint_secant_poly
#print axioms fiber_secant_check_poly
#print axioms coarse_head_with_secant_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

