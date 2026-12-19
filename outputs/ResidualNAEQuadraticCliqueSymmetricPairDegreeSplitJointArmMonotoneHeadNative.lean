import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroHeadWidth
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelHeadNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev R := encList (encPair N N)
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev S := encPair R I
private abbrev O := encOption V
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev OB := encOption B
private abbrev G := encPair S Row
private abbrev H := encPair S Vs

theorem constant_head_row_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×(Int×Option ScoreRange)=>
      constantHeadRowCheck p.1.1 p.1.2 p.2) G B := by
  let frame := fst G V
  let bounds := snd G V
  let l := (const (encOut:=I) 0).prod frame.snd'.fst'
  let test := head_graph_ends_poly.comp ((frame.fst'.prod l).prod bounds)
  exact (optionElimWithInput (body := fun (p : (Ramps×Int)×(Int×Option ScoreRange)) range=>
      headGraphEnds p.1.1 p.1.2 (0,p.2.1) range)
    (snd S Row).snd' (const true) test).of_enc_eq (fun p=>by
      unfold constantHeadRowCheck
      cases p.2.2 <;> rfl)

theorem monotone_head_graph_check_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×List JointPoint=>
      monotoneHeadGraphCheck p.1.1 p.1.2 p.2) H OB := by
  let rsw := fst S Vs
  let vs := snd S Vs
  let cap := (length_list V).comp (head_affine_lines_poly.comp rsw)
  let pv := parallel_vectors_poly.comp ((const (encOut:=I) 0).prod vs)
  let run := capped_score_run_poly.comp (cap.prod pv)
  let frame := fst (encPair H Tab) Row
  let row := snd (encPair H Tab) Row
  let each := constant_head_row_poly.comp (frame.fst'.fst'.prod row)
  let all := allWithInput (test := fun (p : ((Ramps×Int)×List JointPoint)×ScoreRangeTable) row=>
    constantHeadRowCheck p.1.1.1 p.1.1.2 row) (snd H Tab) each
  let zero := beq (signed_profile_poly.comp (rsw.fst'.prod rsw.snd')) (const 0)
  let fallback := zero.ite (const (encOut:=OB) (some false)) (const none)
  have body : ComputableInPolyTime (fun p : ((Ramps×Int)×List JointPoint)×ScoreRangeTable=>
    some (p.2.all (constantHeadRowCheck p.1.1.1 p.1.1.2))) (encPair H Tab) OB := (optionSome B).comp all
  exact (optionElimWithInput (body := fun (p : (Ramps×Int)×List JointPoint) (tab : ScoreRangeTable)=>
    some (tab.all (constantHeadRowCheck p.1.1 p.1.2))) run fallback body).of_enc_eq (fun p=>by
      unfold monotoneHeadGraphCheck
      change OB (match cappedScoreRun (headAffineLines p.1.1 p.1.2).length (parallelVectors 0 p.2) with
        | some tab => some (tab.all (constantHeadRowCheck p.1.1 p.1.2))
        | none => if signedProfile p.1.1 p.1.2=0 then some false else none) =
        OB ((cappedScoreRun (headAffineLines p.1.1 p.1.2).length (parallelVectors 0 p.2)).elim
          (if (signedProfile p.1.1 p.1.2==0)=true then some false else none)
          (fun tab=>some (tab.all (constantHeadRowCheck p.1.1 p.1.2))))
      cases cappedScoreRun (headAffineLines p.1.1 p.1.2).length (parallelVectors 0 p.2) <;> simp)

theorem monotone_head_check_poly :
    ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>
      monotoneHeadCheck p.1.1 p.1.2 p.2) (encPair (encPair R D) Ds) OB := by
  let p := fst (encPair R D) Ds
  have args : ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>
    ((p.1.1,p.1.2.2),jointHeadVectors p.1.1 p.1.2 p.2)) (encPair (encPair R D) Ds) H :=
    (p.fst'.prod p.snd'.snd').prod joint_head_vectors_poly
  exact (monotone_head_graph_check_poly.comp args).of_enc_eq (fun p=>rfl)

#print axioms constant_head_row_poly
#print axioms monotone_head_graph_check_poly
#print axioms monotone_head_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
