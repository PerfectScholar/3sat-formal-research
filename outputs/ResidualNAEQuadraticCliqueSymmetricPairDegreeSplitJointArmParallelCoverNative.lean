import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelCoverCheck
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberSamplesNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev O := encOption V
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev OT := encOption Tab
private abbrev OS := encOption Is
private abbrev OB := encOption B
private abbrev F := encPair (encPair Vs V) OS
private abbrev A := encPair (encPair Vs I) Vs

theorem parallel_value_poly :
    ComputableInPolyTime (fun p : Int×JointPoint=>parallelValue p.1 p.2) (encPair I V) I := by
  let a := fst I V
  let v := snd I V
  exact intBin_sub' v.snd' (intBin_mul' a v.fst')

theorem parallel_vectors_poly :
    ComputableInPolyTime (fun p : Int×List JointPoint=>parallelVectors p.1 p.2) (encPair I Vs) Vs := by
  let Q := encPair I Vs
  let input := fst Q V
  let v := snd Q V
  let value := parallel_value_poly.comp (input.fst'.prod v)
  exact mapWithInput (f := fun (p : Int×List JointPoint) (v : JointPoint)=>(parallelValue p.1 v,v.1))
    (snd I Vs) (value.prod v.fst')

theorem parallel_cap_poly : ComputableInPolyTime parallelCap Vs U := by
  let n := length_list V
  exact (unary_mul' (const (encOut:=U) 3) (unary_mul' n (unary_mul' n n))).of_enc_eq
    (fun ls=>by simp [parallelCap,pow_succ,Nat.mul_assoc])

theorem affine_point_covered_poly :
    ComputableInPolyTime (fun p : List AffineValue×JointPoint=>affinePointCovered p.1 p.2)
      (encPair Vs V) B := by
  let Q := encPair Vs V
  let ctx := fst Q V
  let l := snd Q V
  let p := ctx.snd'
  let y := intBin_add' (intBin_mul' l.fst' p.fst') l.snd'
  exact anyWithInput (test := fun (p : List AffineValue×JointPoint) (l : AffineValue)=>p.2.2==affineAt l p.2.1)
    (fst Vs V) (beq p.snd' y)

theorem parallel_fiber_covered_poly :
    ComputableInPolyTime (fun p : (List AffineValue×(Int×Int))×FiberSamples=>
      parallelFiberCovered p.1.1 p.1.2.1 p.1.2.2 p.2) F B := by
  let ctx := fst F V
  let line := snd F V
  let present := anyWithInput (test := fun (p : (List AffineValue×(Int×Int))×FiberSamples) (l : AffineValue)=>l==p.1.2)
    (fst (encPair Vs V) OS).fst' (beq line ctx.fst'.snd')
  let env := fst (encPair F Is) I
  let x := snd (encPair F Is) I
  let l := env.fst'.fst'.snd'
  let ls := env.fst'.fst'.fst'
  let point := x.prod (intBin_add' (intBin_mul' l.fst' x) l.snd')
  let each := affine_point_covered_poly.comp (ls.prod point)
  have scan := allWithInput (test := fun (p : ((List AffineValue×(Int×Int))×FiberSamples)×List Int) (x : Int)=>
      affinePointCovered p.1.1.1 (x,p.1.1.2.1*x+p.1.1.2.2)) (snd F Is) each
  let regular := optionElimWithInput (body := fun (p : (List AffineValue×(Int×Int))×FiberSamples) xs=>
    xs.all (fun x=>affinePointCovered p.1.1 (x,p.1.2.1*x+p.1.2.2)))
    (snd (encPair Vs V) OS) (const false) scan
  exact (present.ite (const true) regular).of_enc_eq (fun p=>by
    simp [parallelFiberCovered])

theorem parallel_cover_at_poly :
    ComputableInPolyTime (fun p : (List AffineValue×Int)×List JointPoint=>
      parallelCoverAt p.1.1 p.1.2 p.2) A OB := by
  let env := fst (encPair Vs I) Vs
  let cap := parallel_cap_poly.comp env.fst'
  let pv := parallel_vectors_poly.comp (env.snd'.prod (snd (encPair Vs I) Vs))
  let first := capped_score_run_poly.comp (cap.prod pv)
  let frame := fst A Tab
  let tab := snd A Tab
  let keys := (map (fst I O)).comp tab
  let size := (length_list V).comp frame.fst'.fst'
  let samples := fiber_sample_run_poly.comp ((size.prod keys).prod (pv.comp frame))
  let f := fst (encPair A Tab) I
  let q := snd (encPair A Tab) I
  let lookup := fiber_sample_lookup_poly.comp ((samples.comp f).prod q)
  let ctx := f.fst'.fst'
  let each := parallel_fiber_covered_poly.comp ((ctx.fst'.prod (ctx.snd'.prod q)).prod lookup)
  have scan : ComputableInPolyTime (fun p : ((List AffineValue×Int)×List JointPoint)×ScoreRangeTable=>
      (p.2.map Prod.fst).all (fun q=>parallelFiberCovered p.1.1.1 p.1.1.2 q (fiberSampleLookup
        (fiberSampleRun p.1.1.1.length (p.2.map Prod.fst) (parallelVectors p.1.1.2 p.1.2)) q)))
      (encPair A Tab) B :=
    allWithInput (test := fun (p : ((List AffineValue×Int)×List JointPoint)×ScoreRangeTable) (q : Int)=>
      parallelFiberCovered p.1.1.1 p.1.1.2 q (fiberSampleLookup
        (fiberSampleRun p.1.1.1.length (p.2.map Prod.fst) (parallelVectors p.1.1.2 p.1.2)) q))
      keys each
  have body : ComputableInPolyTime (fun p : ((List AffineValue×Int)×List JointPoint)×ScoreRangeTable=>
      some ((p.2.map Prod.fst).all (fun q=>parallelFiberCovered p.1.1.1 p.1.1.2 q (fiberSampleLookup
        (fiberSampleRun p.1.1.1.length (p.2.map Prod.fst) (parallelVectors p.1.1.2 p.1.2)) q))))
      (encPair A Tab) OB := (optionSome B).comp scan
  exact (optionElimWithInput (body := fun (p : (List AffineValue×Int)×List JointPoint) table=>
      some ((table.map Prod.fst).all fun q=>parallelFiberCovered p.1.1 p.1.2 q
        (fiberSampleLookup (fiberSampleRun p.1.1.length (table.map Prod.fst)
          (parallelVectors p.1.2 p.2)) q)))
    first (const none) body).of_enc_eq (fun p=>by
      unfold parallelCoverAt
      simp
      cases cappedScoreRun _ _ <;> rfl)

theorem parallel_cover_check_poly :
    ComputableInPolyTime (fun p : List AffineValue×List JointPoint=>parallelCoverCheck p.1 p.2)
      (encPair Vs Vs) B := by
  let Q := encPair Vs Vs
  let input := fst Q V
  let l := snd Q V
  let result := parallel_cover_at_poly.comp ((input.fst'.prod l.fst').prod input.snd')
  exact anyWithInput (test := fun (p : List AffineValue×List JointPoint) (l : AffineValue)=>
    parallelCoverAt p.1 l.1 p.2==some true) (fst Vs Vs) (beq result (const (encOut:=OB) (some true)))

#print axioms parallel_vectors_poly
#print axioms parallel_cover_at_poly
#print axioms parallel_cover_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

