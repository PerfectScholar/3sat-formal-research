import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmLatticePacking
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelHeadNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev Shift := encPair R I
private abbrev J := encPair Shift V
private abbrev DR := encPair N I
private abbrev L := encPair J DR

theorem lattice_field_poly :
    ComputableInPolyTime (fun p : (Nat×Int)×Int=>latticeField p.1.1 p.1.2 p.2) (encPair DR I) I := by
  let a := fst DR I
  let d := intBin_natCast.comp a.fst'
  exact intBin_add' (intBin_mul' d (snd DR I)) a.snd'

theorem lattice_head_knots_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×(Nat×Int)=>latticeHeadKnots p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair Shift DR) Is := by
  let Q := encPair Shift DR
  let p := fst Q I
  let k := snd Q I
  let d := intBin_natCast.comp p.snd'.fst'
  let r := p.snd'.snd'
  let q := intBin_div' (intBin_sub' k r) d
  let list := cons' q (cons' (intBin_add' q (const 1)) (const []))
  let knots := head_knots_poly.comp (fst Shift DR)
  exact ((flatten I).comp (mapWithInput (f := fun (p : (Ramps×Int)×(Nat×Int)) (k : Int)=>
    [(k-p.2.2)/(p.2.1:Int),(k-p.2.2)/(p.2.1:Int)+1]) knots list)).of_enc_eq
    (fun p=>by simp [latticeHeadKnots,List.flatMap_def])

theorem lattice_head_point_poly :
    ComputableInPolyTime (fun p : (((Ramps×Int)×AffineValue)×(Nat×Int))×Int=>
      latticeHeadPoint p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2) (encPair L I) B := by
  let p := fst L I
  let h := lattice_field_poly.comp (p.snd'.prod (snd L I))
  exact (head_graph_point_poly.comp (p.fst'.prod h)).of_enc_eq (fun p=>rfl)

theorem lattice_head_hull_poly :
    ComputableInPolyTime (fun p : (((Ramps×Int)×AffineValue)×(Nat×Int))×ScoreRange=>
      latticeHeadHull p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2) (encPair L V) B := by
  let A := encPair L V
  let p := fst L V
  let range := snd L V
  let left := lattice_head_point_poly.comp (p.prod range.fst')
  let right := lattice_head_point_poly.comp (p.prod range.snd')
  let env := fst A I
  let k := snd A I
  let inside := bool_and' (intBin_le' env.snd'.fst' k) (intBin_le' k env.snd'.snd')
  let value := lattice_head_point_poly.comp (env.fst'.prod k)
  have each : ComputableInPolyTime
    (fun p : ((((Ramps×Int)×AffineValue)×(Nat×Int))×ScoreRange)×Int=>
      if p.1.2.1≤p.2 ∧ p.2≤p.1.2.2 then
        latticeHeadPoint p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.2 else true)
      (encPair A I) B := (inside.ite value (const true)).of_enc_eq (fun p=>by simp)
  let knots := lattice_head_knots_poly.comp (p.fst'.fst'.prod p.snd')
  let all := allWithInput (test := fun (p : (((Ramps×Int)×AffineValue)×(Nat×Int))×ScoreRange) (k : Int)=>
    if p.2.1≤k ∧ k≤p.2.2 then
      latticeHeadPoint p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 k else true) knots each
  exact (bool_and' (bool_and' left right) all).of_enc_eq (fun p=>rfl)

theorem lattice_residues_poly :
    ComputableInPolyTime (fun p : Nat×List JointPoint=>latticeResidues p.1 p.2) (encPair N Vs) Is := by
  let Q := encPair N Vs
  let d := intBin_natCast.comp (fst Q V).fst'
  let h := (snd Q V).snd'
  exact mapWithInput (f := fun (p : Nat×List JointPoint) (v : JointPoint)=>v.2%(p.1:Int))
    (snd N Vs) (intBin_mod' h d)

theorem lattice_radius_poly :
    ComputableInPolyTime (fun p : Nat×List JointPoint=>latticeRadius p.1 p.2) (encPair N Vs) N :=
  field_limit_poly.comp lattice_residues_poly

theorem lattice_base_poly : ComputableInPolyTime latticeBase N I := by
  let b := intBin_natCast
  exact intBin_add' (intBin_mul' (const 2) b) (const 1)

theorem lattice_key_quotient_poly :
    ComputableInPolyTime (fun p : Nat×Int=>latticeKeyQuotient p.1 p.2) (encPair N I) I := by
  let b := fst N I
  let k := snd N I
  exact intBin_div' (intBin_add' k (intBin_natCast.comp b)) (lattice_base_poly.comp b)

theorem lattice_key_residue_poly :
    ComputableInPolyTime (fun p : Nat×Int=>latticeKeyResidue p.1 p.2) (encPair N I) I := by
  let base := lattice_base_poly.comp (fst N I)
  exact intBin_sub' (snd N I) (intBin_mul' base lattice_key_quotient_poly)

theorem lattice_packed_vectors_poly :
    ComputableInPolyTime (fun p : (Nat×Nat)×List JointPoint=>latticePackedVectors p.1.1 p.1.2 p.2)
      (encPair RR Vs) Vs := by
  let Q := encPair RR Vs
  let env := (fst Q V).fst'
  let v := snd Q V
  let d := intBin_natCast.comp env.fst'
  let base := lattice_base_poly.comp env.snd'
  let r := intBin_mod' v.snd' d
  let x := intBin_div' v.snd' d
  let key := intBin_add' (intBin_mul' base v.fst') r
  exact mapWithInput (f := fun (p : (Nat×Nat)×List JointPoint) (v : JointPoint)=>
    (latticePack p.1.2 v.1 (v.2%(p.1.1:Int)),v.2/(p.1.1:Int))) (snd RR Vs) (key.prod x)

#print axioms lattice_head_hull_poly
#print axioms lattice_radius_poly
#print axioms lattice_packed_vectors_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
