import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseHeadCheck
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberRangeNative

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
private abbrev Shift := encPair R I
private abbrev J := encPair Shift V
private abbrev G := encPair (encPair R D) (encPair N I)
private abbrev X := encPair G Ds
private abbrev H := encPair (encPair (encPair R D) (encPair N U)) Ds
private abbrev F := encPair H Row
private abbrev M := encPair (encPair (encPair R D) N) Ds

theorem head_knots_poly :
    ComputableInPolyTime (fun p : Ramps×Int => headKnots p.1 p.2) Shift Is := by
  let ctx := fst Shift RR
  let r := snd Shift RR
  let t := intBin_natCast.comp r.fst'
  let neg := intBin_neg.comp t
  let w := ctx.snd'
  have each : ComputableInPolyTime (fun p : (Ramps×Int)×Ramp =>
      [-(p.2.1:Int),(p.2.1:Int),-(p.2.1:Int)-p.1.2,(p.2.1:Int)-p.1.2])
      (encPair Shift RR) Is :=
    cons' neg (cons' t (cons' (intBin_sub' neg w) (cons' (intBin_sub' t w) (const []))))
  exact ((flatten I).comp (mapWithInput (f := fun (p : Ramps×Int) (r : Ramp) =>
    [-(r.1:Int),(r.1:Int),-(r.1:Int)-p.2,(r.1:Int)-p.2]) (fst R I) each)).of_enc_eq
    (fun p => by simp [headKnots,List.flatMap_def])

theorem head_interval_line_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×(Int×Int) => headIntervalLine p.1.1 p.1.2 p.2.1 p.2.2)
      J V := by
  let ctx := fst Shift V
  let pair := snd Shift V
  let lo := pair.fst'
  let hi := pair.snd'
  let value := patch_pair_value_poly.comp (ctx.fst'.prod (ctx.snd'.prod lo))
  let next := patch_pair_value_poly.comp (ctx.fst'.prod (ctx.snd'.prod (intBin_add' lo (const 1))))
  let a := (beq lo hi).ite (const 0) (intBin_sub' next value)
  let b := intBin_sub' value (intBin_mul' a lo)
  exact (a.prod b).of_enc_eq (fun p => by simp [headIntervalLine])

theorem head_interval_check_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×(Int×Int) => headIntervalCheck p.1.1 p.1.2 p.2.1 p.2.2)
      J B := by
  let ctx := fst Shift V
  let arg := snd Shift V
  let hi := arg.snd'
  let line := head_interval_line_poly
  let value := patch_pair_value_poly.comp (ctx.fst'.prod (ctx.snd'.prod hi))
  let upper := beq value (intBin_add' (intBin_mul' line.fst' hi) line.snd')
  let q := fst J I
  let k := snd J I
  let lo' := q.snd'.fst'
  let hi' := q.snd'.snd'
  let l := line.comp q
  let affine := intBin_add' (intBin_mul' l.fst' k) l.snd'
  let actual := patch_pair_value_poly.comp (q.fst'.fst'.prod (q.fst'.snd'.prod k))
  let within := bool_and' (intBin_le' lo' k) (intBin_le' k hi')
  have each : ComputableInPolyTime (fun p : ((Ramps×Int)×(Int×Int))×Int =>
      if p.1.2.1≤p.2 ∧ p.2≤p.1.2.2 then
        patchPairValue p.1.1.1 p.1.1.2 p.2==affineAt (headIntervalLine p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2) p.2
      else true) (encPair J I) B :=
    (within.ite (beq actual affine) (const true)).of_enc_eq (fun p => by simp [affineAt])
  have all := allWithInput (test := fun (p : (Ramps×Int)×(Int×Int)) k =>
      if p.2.1≤k ∧ k≤p.2.2 then
        patchPairValue p.1.1 p.1.2 k==affineAt (headIntervalLine p.1.1 p.1.2 p.2.1 p.2.2) k
      else true) (head_knots_poly.comp ctx) each
  exact (bool_and' upper all).of_enc_eq (fun p => by simp [headIntervalCheck,affineAt])

theorem coarse_head_cap_poly :
    ComputableInPolyTime (fun p : Ramps×Charges => coarseHeadCap p.1 p.2) (encPair R Ds) U := by
  let m := (length_list RR).comp (fst R Ds)
  let n := (length_list D).comp (snd R Ds)
  let cap := unary_mul' (unary_mul' (const 2) (unary_add' m (const 1)))
    (unary_add' (unary_mul' (const 2) n) (const 3))
  exact (unary_mul' cap cap).of_enc_eq (fun p => by simp [coarseHeadCap,pow_two])

theorem coarse_original_vectors_poly :
    ComputableInPolyTime (fun p : Nat×Charges => coarseOriginalVectors p.1 p.2) (encPair N Ds) Vs := by
  let Q := encPair N Ds
  let w := (snd Q D).snd'
  let t := intBin_natCast.comp (fst Q D).fst'
  exact mapWithInput (f := fun (p : Nat×Charges) d => (d.2/(p.1:Int),d.2))
    (snd N Ds) ((intBin_div' w t).prod w)

theorem coarse_corrected_vectors_poly :
    ComputableInPolyTime (fun p : ((Ramps×(Nat×Int))×(Nat×Int))×Charges =>
      coarseCorrectedVectors p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) X Vs := by
  let ctx := (fst X D).fst'
  let rs := ctx.fst'.fst'
  let head := ctx.fst'.snd'.snd'
  let t := intBin_natCast.comp ctx.snd'.fst'
  let a := ctx.snd'.snd'
  let w := (snd X D).snd'
  let value := patch_pair_value_poly.comp (rs.prod (head.prod w))
  let score := intBin_sub' value (intBin_mul' a w)
  exact mapWithInput (f := fun (p : ((Ramps×(Nat×Int))×(Nat×Int))×Charges) d =>
      (d.2/(p.1.2.1:Int),patchPairValue p.1.1.1 p.1.1.2.2 d.2-p.1.2.2*d.2))
    (snd G Ds) ((intBin_div' w t).prod score)

theorem fiber_head_check_poly :
    ComputableInPolyTime (fun p : (((Ramps×(Nat×Int))×(Nat×Nat))×Charges)×(Int×Option ScoreRange) =>
      fiberHeadCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) F OB := by
  let ctx := fst F V
  let header := ctx.fst'.fst'
  let rs := header.fst'.fst'
  let d := header.fst'.snd'
  let t := header.snd'.fst'
  let cap := header.snd'.snd'
  let bs := ctx.fst'.snd'
  let key := ctx.snd'.fst'
  let range := snd F V
  let args := (rs.prod d.snd').prod range
  let line := head_interval_line_poly.comp args
  let test := head_interval_check_poly.comp args
  let vectors := coarse_corrected_vectors_poly.comp (((rs.prod d).prod (t.prod line.fst')).prod bs)
  let run := capped_score_run_poly.comp (cap.prod vectors)
  let frame := fst (encPair F V) Tab
  let hit := score_lookup_poly.comp ((snd (encPair F V) Tab).prod (key.comp frame))
  let b := line.snd'.comp frame
  let expected := (optionSome V).comp (b.prod b)
  have check : ComputableInPolyTime (fun p :
      (((((Ramps×(Nat×Int))×(Nat×Nat))×Charges)×(Int×Option ScoreRange))×ScoreRange)×ScoreRangeTable =>
      some (scoreLookup p.2 p.1.1.2.1==some ((headIntervalLine p.1.1.1.1.1.1 p.1.1.1.1.1.2.2 p.1.2.1 p.1.2.2).2,
        (headIntervalLine p.1.1.1.1.1.1 p.1.1.1.1.1.2.2 p.1.2.1 p.1.2.2).2)))
      (encPair (encPair F V) Tab) OB := (optionSome B).comp (beq hit expected)
  let scan := optionElimWithInput (body := fun p tab =>
      let l := headIntervalLine p.1.1.1.1.1 p.1.1.1.1.2.2 p.2.1 p.2.2
      some (scoreLookup tab p.1.2.1==some (l.2,l.2)))
    run (const none) check
  have body := test.ite scan (const none)
  have result := optionElimWithInput (body := fun p range =>
      if headIntervalCheck p.1.1.1.1 p.1.1.1.2.2 range.1 range.2 then
        let l := headIntervalLine p.1.1.1.1 p.1.1.1.2.2 range.1 range.2
        (cappedScoreRun p.1.1.2.2 (coarseCorrectedVectors p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 l.1 p.1.2)).map
          fun tab => scoreLookup tab p.2.1==some (l.2,l.2)
      else none)
    (snd H Row).snd' (const (encOut := OB) (some true))
     (body.of_enc_eq (fun p => by simp; split <;> simp_all; cases cappedScoreRun _ _ <;> rfl))
  exact result.of_enc_eq (fun p => by cases h : p.2.2 <;> simp [fiberHeadCheck,h])

theorem merge_decisions_poly : ComputableInPolyTime mergeDecisions Obs OB := by
  have any := anyWithInput (test := fun (_ : List (Option Bool)) x => x==some false)
    (id' (encIn := Obs)) (beq (snd Obs OB) (const (encOut := OB) (some false)))
  have all := allWithInput (test := fun (_ : List (Option Bool)) x => x==some true)
    (id' (encIn := Obs)) (beq (snd Obs OB) (const (encOut := OB) (some true)))
  exact any.ite (const (encOut := OB) (some false)) (all.ite (const (encOut := OB) (some true)) (const none))

theorem coarse_head_check_poly :
    ComputableInPolyTime (fun p : ((Ramps×(Nat×Int))×Nat)×Charges =>
      coarseHeadCheck p.1.1.1 p.1.1.2 p.1.2 p.2) M OB := by
  let ctx := fst (encPair (encPair R D) N) Ds
  let rs := ctx.fst'.fst'
  let t := ctx.snd'
  let bs := snd (encPair (encPair R D) N) Ds
  let cap := coarse_head_cap_poly.comp (rs.prod bs)
  let first := capped_score_run_poly.comp (cap.prod (coarse_original_vectors_poly.comp (t.prod bs)))
  let p := fst (encPair M Tab) Row
  let a := p.fst'
  let header := a.fst'
  let cap' := cap.comp p.fst'
  let env := ((header.fst'.prod (header.snd'.prod cap')).prod a.snd')
  let each := fiber_head_check_poly.comp (env.prod (snd (encPair M Tab) Row))
  have mapped := mapWithInput (f := fun (p : (((Ramps×(Nat×Int))×Nat)×Charges)×ScoreRangeTable) row =>
      fiberHeadCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2 (coarseHeadCap p.1.1.1.1 p.1.2) p.1.2 row)
    (snd M Tab) each
  have body : ComputableInPolyTime (fun p : (((Ramps×(Nat×Int))×Nat)×Charges)×ScoreRangeTable =>
      mergeDecisions (p.2.map (fiberHeadCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2 (coarseHeadCap p.1.1.1.1 p.1.2) p.1.2)))
      (encPair M Tab) OB := merge_decisions_poly.comp mapped
  exact (optionElimWithInput (body := fun (p : ((Ramps×(Nat×Int))×Nat)×Charges) tab =>
      mergeDecisions (tab.map (fiberHeadCheck p.1.1.1 p.1.1.2 p.1.2 (coarseHeadCap p.1.1.1 p.2) p.2)))
    first (const none) body).of_enc_eq
    (fun p => by simp [coarseHeadCheck]; cases cappedScoreRun _ _ <;> rfl)

#print axioms head_interval_check_poly
#print axioms fiber_head_check_poly
#print axioms coarse_head_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

