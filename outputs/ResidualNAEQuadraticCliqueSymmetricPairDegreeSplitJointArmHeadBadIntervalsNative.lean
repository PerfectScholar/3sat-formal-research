import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHeadBadIntervals
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelHeadNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev R := encList (encPair N N)
private abbrev S := encPair R I
private abbrev G := encPair S V
private abbrev J := encPair G V

theorem valid_ranges_poly : ComputableInPolyTime validRanges Vs Vs := by
  let p := snd Vs V
  exact filterWithInput (test := fun (_ : List ScoreRange) (p : ScoreRange)=>decide (p.1≤p.2))
    (id' (encIn:=Vs)) (intBin_le' p.fst' p.snd')

theorem affine_bad_ranges_poly :
    ComputableInPolyTime (fun p : AffineValue×ScoreRange=>affineBadRanges p.1 p.2.1 p.2.2) (encPair V V) Vs := by
  let l := fst V V
  let bounds := snd V V
  let lo := bounds.fst'
  let hi := bounds.snd'
  let z := intBin_div' (intBin_neg.comp l.snd') l.fst'
  let valid := bool_and' (beq (intBin_add' (intBin_mul' l.fst' z) l.snd') (const 0))
    (bool_and' (intBin_le' lo z) (intBin_le' z hi))
  let out := cons' (lo.prod (intBin_sub' z (const 1))) (cons' ((intBin_add' z (const 1)).prod hi) (const []))
  let full := cons' bounds (const [])
  exact ((intBin_lt' hi lo).ite (const (encOut:=Vs) [])
    ((beq l.fst' (const 0)).ite ((beq l.snd' (const 0)).ite (const []) full)
      (valid.ite (valid_ranges_poly.comp out) full))).of_enc_eq (fun p=>by simp [affineBadRanges,affineAt])

theorem head_range_anchors_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×ScoreRange=>headRangeAnchors p.1.1 p.1.2 p.2.1 p.2.2) G Is := by
  let source := head_knots_poly.comp (fst S V)
  let range := (fst G I).snd'
  let k := snd G I
  let filtered := filterWithInput (test := fun (p : (Ramps×Int)×ScoreRange) k=>decide (p.2.1≤k ∧ k≤p.2.2))
    source ((bool_and' (intBin_le' range.fst' k) (intBin_le' k range.snd')).of_enc_eq (fun p=>by simp))
  exact cons' (snd S V).fst' (cons' (snd S V).snd' filtered)

theorem anchor_pairs_poly :
    ComputableInPolyTime (fun xs : List Int=>xs.flatMap fun a=>xs.map fun b=>(a,b)) Is Vs := by
  let pairs := mapWithInput (f := fun (p : List Int×Int) (b : Int)=>(p.2,b))
    (fst Is I) (((fst (encPair Is I) I).snd').prod (snd (encPair Is I) I))
  let mapped := mapWithInput (f := fun (p : List Int) (a : Int)=>p.map fun b=>(a,b))
    (id' (encIn:=Is)) pairs
  exact ((flatten V).comp mapped).of_enc_eq (fun p=>by simp [List.flatMap_def])

theorem head_range_segments_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×ScoreRange=>headRangeSegments p.1.1 p.1.2 p.2.1 p.2.2) G Vs := by
  let raw := anchor_pairs_poly.comp head_range_anchors_poly
  let frame := fst (encPair G V) I
  let seg := frame.snd'
  let k := snd (encPair G V) I
  let no := bool_not.comp (bool_and' (intBin_lt' seg.fst' k) (intBin_lt' k seg.snd'))
  let knots := head_knots_poly.comp (fst G V).fst'
  let all := allWithInput (test := fun (p : ((Ramps×Int)×ScoreRange)×ScoreRange) k=>!(decide (p.2.1<k ∧ k<p.2.2)))
    knots (no.of_enc_eq (fun p=>by simp))
  let p := snd G V
  exact filterWithInput (test := fun (p : (Ramps×Int)×ScoreRange) (s : ScoreRange)=>
    decide (s.1 ≤ s.2) && (headKnots p.1.1 p.1.2).all (fun k=>!(decide (s.1 < k ∧ k < s.2))))
    raw (bool_and' (intBin_le' p.fst' p.snd') all)

theorem head_bad_ranges_poly :
    ComputableInPolyTime (fun p : ((Ramps×Int)×AffineValue)×ScoreRange=>headBadRanges p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) J Vs := by
  let p := fst J V
  let seg := snd J V
  let l := p.fst'.snd'
  let src := head_line_at_poly.comp (p.fst'.fst'.prod seg.fst')
  let diff := (intBin_sub' src.fst' l.fst').prod (intBin_sub' src.snd' l.snd')
  let each := affine_bad_ranges_poly.comp (diff.prod seg)
  let ranges := head_range_segments_poly.comp ((fst G V).fst'.prod (snd G V))
  let mapped := mapWithInput (f := fun (p : ((Ramps×Int)×AffineValue)×ScoreRange) (s : ScoreRange)=>
      let src := headLineAt p.1.1.1 p.1.1.2 s.1
      affineBadRanges (src.1-p.1.2.1,src.2-p.1.2.2) s.1 s.2) ranges each
  exact ((flatten V).comp mapped).of_enc_eq (fun p=>by simp [headBadRanges,List.flatMap_def])

#print axioms affine_bad_ranges_poly
#print axioms head_range_segments_poly
#print axioms head_bad_ranges_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
