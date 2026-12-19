import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberAffine
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelHeadNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev R := encList (encPair N N)
private abbrev RR := encPair N N
private abbrev E := encPair N V
private abbrev Es := encList E
private abbrev O := encOption V
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev OB := encOption B
private abbrev F := encPair R V
private abbrev G := encPair R Row
private abbrev H := encPair (encPair R U) Es

theorem grid_fiber_vectors_poly : ComputableInPolyTime gridFiberVectors Es Vs :=
  map (snd N V)

theorem profile_hull_unbroken_poly :
    ComputableInPolyTime (fun p : Ramps×(Int×Int)=>profileHullUnbroken p.1 p.2.1 p.2.2) F B := by
  let frame := fst F RR
  let r := snd F RR
  let t := intBin_natCast.comp r.fst'
  let neg := intBin_neg.comp t
  let lo := frame.snd'.fst'
  let hi := frame.snd'.snd'
  let a := bool_not.comp (bool_and' (intBin_lt' lo neg) (intBin_lt' neg hi))
  let b := bool_not.comp (bool_and' (intBin_lt' lo t) (intBin_lt' t hi))
  exact allWithInput (test := fun (p : Ramps×(Int×Int)) (r : Ramp)=>
    decide (¬(p.2.1< -(r.1:Int) ∧ -(r.1:Int)<p.2.2) ∧
      ¬(p.2.1<(r.1:Int) ∧ (r.1:Int)<p.2.2))) (fst R V)
    ((bool_and' a b).of_enc_eq (fun p=>by
      apply congrArg B
      apply Bool.eq_iff_iff.mpr
      simp))

theorem fine_hull_row_poly :
    ComputableInPolyTime (fun p : Ramps×(Int×Option ScoreRange)=>fineHullRowCheck p.1 p.2) G B := by
  let frame := fst G V
  let row := snd G V
  let q := frame.snd'.fst'
  let check := profile_hull_unbroken_poly.comp
    (frame.fst'.prod ((intBin_add' q row.fst').prod (intBin_add' q row.snd')))
  exact (optionElimWithInput (body := fun (p : Ramps×(Int×Option ScoreRange)) (range : ScoreRange)=>
    profileHullUnbroken p.1 (p.2.1+range.1) (p.2.1+range.2))
    (snd R Row).snd' (const true) check).of_enc_eq (fun p=>by
      unfold fineHullRowCheck
      cases p.2.2 <;> rfl)

theorem fine_hull_check_poly :
    ComputableInPolyTime (fun p : (Ramps×Nat)×GridRows=>fineHullCheck p.1.1 p.1.2 p.2) H OB := by
  let rs := (fst (encPair R U) Es).fst'
  let cap := (fst (encPair R U) Es).snd'
  let vs := grid_fiber_vectors_poly.comp (snd (encPair R U) Es)
  let first := capped_score_run_poly.comp (cap.prod vs)
  let env := fst (encPair H Tab) Row
  let row := snd (encPair H Tab) Row
  let each := fine_hull_row_poly.comp (env.fst'.fst'.fst'.prod row)
  let all := allWithInput (test := fun (p : ((Ramps×Nat)×GridRows)×ScoreRangeTable) row=>
    fineHullRowCheck p.1.1.1 row) (snd H Tab) each
  have body : ComputableInPolyTime (fun p : ((Ramps×Nat)×GridRows)×ScoreRangeTable=>
    some (p.2.all (fineHullRowCheck p.1.1.1))) (encPair H Tab) OB := (optionSome B).comp all
  exact (optionElimWithInput (body := fun (p : (Ramps×Nat)×GridRows) (tab : ScoreRangeTable)=>
    some (tab.all (fineHullRowCheck p.1.1))) first (const none) body).of_enc_eq (fun p=>by
      change OB ((cappedScoreRun p.1.2 (gridFiberVectors p.2)).map (fun t=>t.all (fineHullRowCheck p.1.1))) =
        OB ((cappedScoreRun p.1.2 (gridFiberVectors p.2)).elim none (fun t=>some (t.all (fineHullRowCheck p.1.1))))
      cases cappedScoreRun p.1.2 (gridFiberVectors p.2) <;> rfl)

#print axioms profile_hull_unbroken_poly
#print axioms fine_hull_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
