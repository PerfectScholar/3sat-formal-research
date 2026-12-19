import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHybridFiberMoment
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSparseFiberMomentNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev E := encPair N V
private abbrev Es := encList E
private abbrev R := encList (encPair N N)
private abbrev ST := encList (encPair I (encOption Is))
private abbrev O := encOption V
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev OB := encOption B
private abbrev Obs := encList OB
private abbrev C := encPair (encPair (encPair (encPair R Is) Is) Es) ST
private abbrev G := encPair C Row
private abbrev A := encPair (encPair R U) Es
private abbrev P := encPair A Tab
private abbrev H := encPair (encPair (encPair R U) U) Es

theorem hybrid_moment_row_poly :
    ComputableInPolyTime (fun p : ((((Ramps×List Int)×List Int)×GridRows)×FiberSampleTable)×(Int×Option ScoreRange)=>
      hybridMomentRow p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) G OB := by
  let env := fst C Row
  let row := snd C Row
  let rs := env.fst'.fst'.fst'.fst'
  let keys := env.fst'.fst'.fst'.snd'
  let carrier := env.fst'.fst'.snd'
  let rows := env.fst'.snd'
  let samples := env.snd'
  let first := fine_moment_row_poly.comp (((rs.prod keys).prod rows).prod row)
  let cell := fiber_sample_lookup_poly.comp (samples.prod row.fst')
  let second := sparse_moment_row_poly.comp (((rs.prod carrier).prod rows).prod (row.fst'.prod cell))
  let yes := (optionSome B).comp (snd G B)
  exact (optionElimWithInput
    (body := fun (_ : ((((Ramps×List Int)×List Int)×GridRows)×FiberSampleTable)×(Int×Option ScoreRange)) b=>some b)
    first second yes).of_enc_eq (fun p=>by
      unfold hybridMomentRow
      change OB (match fineMomentRowCheck _ _ _ _ with
        | some b=>some b
        | none=>sparseMomentRow _ _ _ _ _) =
        OB ((fineMomentRowCheck p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.2 p.2).elim
          (sparseMomentRow p.1.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2.1 (fiberSampleLookup p.1.2 p.2.1)) some)
      cases fineMomentRowCheck p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.2 p.2 <;> rfl)

theorem hybrid_moment_table_poly :
    ComputableInPolyTime (fun p : ((Ramps×Nat)×GridRows)×ScoreRangeTable=>
      hybridMomentTable p.1.1.1 p.1.1.2 p.1.2 p.2) P OB := by
  let env := fst A Tab
  let table := snd A Tab
  let rs := env.fst'.fst'
  let cap := env.fst'.snd'
  let rows := env.snd'
  let keys := (map (fst I O)).comp table
  let vs := grid_fiber_vectors_poly.comp rows
  let radix := sparse_radix_poly.comp (joint_radius_poly.comp vs)
  let carrier := sparse_carrier_keys_poly.comp (((cap.prod keys).prod radix).prod vs)
  let samples := fiber_sample_run_poly.comp ((cap.prod keys).prod vs)
  let ctx := (((rs.prod keys).prod carrier).prod rows).prod samples
  let each := hybrid_moment_row_poly.comp ((ctx.comp (fst P Row)).prod (snd P Row))
  let all := mapWithInput (f := fun (p : ((Ramps×Nat)×GridRows)×ScoreRangeTable) row=>
    hybridMomentRow p.1.1.1 (p.2.map Prod.fst)
      (sparseCarrierKeys p.1.1.2 (p.2.map Prod.fst) (sparseRadix (jointRadius (gridFiberVectors p.1.2))) (gridFiberVectors p.1.2))
      p.1.2 (fiberSampleRun p.1.1.2 (p.2.map Prod.fst) (gridFiberVectors p.1.2)) row) table each
  exact (merge_decisions_poly.comp all).of_enc_eq (fun p=>rfl)

theorem hybrid_moment_check_poly :
    ComputableInPolyTime (fun p : ((Ramps×Nat)×Nat)×GridRows=>
      hybridMomentCheck p.1.1.1 p.1.1.2 p.1.2 p.2) H OB := by
  let env := fst (encPair (encPair R U) U) Es
  let rows := snd (encPair (encPair R U) U) Es
  let cap := env.fst'.snd'
  let first := capped_score_run_poly.comp (cap.prod (grid_fiber_vectors_poly.comp rows))
  let p := fst H Tab
  let data := (p.fst'.fst'.fst'.prod p.fst'.snd').prod p.snd'
  let body := hybrid_moment_table_poly.comp (data.prod (snd H Tab))
  exact (optionElimWithInput (body := fun (p : ((Ramps×Nat)×Nat)×GridRows) tab=>
    hybridMomentTable p.1.1.1 p.1.2 p.2 tab) first (const none) body).of_enc_eq (fun p=>by
      unfold hybridMomentCheck
      change OB ((cappedScoreRun p.1.1.2 (gridFiberVectors p.2)).bind (hybridMomentTable p.1.1.1 p.1.2 p.2)) =
        OB ((cappedScoreRun p.1.1.2 (gridFiberVectors p.2)).elim none (hybridMomentTable p.1.1.1 p.1.2 p.2))
      cases cappedScoreRun p.1.1.2 (gridFiberVectors p.2) <;> rfl)

#print axioms hybrid_moment_row_poly
#print axioms hybrid_moment_table_poly
#print axioms hybrid_moment_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

