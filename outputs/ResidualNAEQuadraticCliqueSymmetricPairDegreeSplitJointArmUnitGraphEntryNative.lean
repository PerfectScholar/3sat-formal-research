import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitGraphEntry
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitFiberNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelHeadNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev Shift := encPair R I
private abbrev J := encPair Shift I
private abbrev O := encOption V
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev URow := encPair I Vs
private abbrev UTab := encList URow
private abbrev OB := encOption B
private abbrev G := encPair J UTab
private abbrev A := encPair J Vs
private abbrev H := encPair Shift Vs

theorem unit_graph_check_poly :
    ComputableInPolyTime (fun p : ((Ramps×Int)×Int)×UnitFiberTable=>unitGraphCheck p.1.1.1 p.1.1.2 p.1.2 p.2) G B := by
  let env := fst (encPair G URow) V
  let interval := snd (encPair G URow) V
  let spec := env.fst'.fst'
  let row := env.snd'
  let line := spec.snd'.prod row.fst'
  let range := interval.fst'.prod (intBin_sub' interval.snd' (const 1))
  let args := (spec.fst'.prod line).prod range
  let each := head_graph_hull_poly.comp args
  have inner : ComputableInPolyTime (fun p : (((Ramps×Int)×Int)×UnitFiberTable)×(Int×List FieldInterval)=>
      p.2.2.all (fun i=>headGraphHull p.1.1.1.1 p.1.1.1.2 (p.1.1.2,p.2.1) (i.1,i.2-1)))
      (encPair G URow) B :=
    allWithInput (test := fun (p : (((Ramps×Int)×Int)×UnitFiberTable)×(Int×List FieldInterval)) (i : FieldInterval)=>
      headGraphHull p.1.1.1.1 p.1.1.1.2 (p.1.1.2,p.2.1) (i.1,i.2-1)) (snd G URow).snd' each
  exact allWithInput (test := fun (p : ((Ramps×Int)×Int)×UnitFiberTable) (row : Int×List FieldInterval)=>
    row.2.all (fun i=>headGraphHull p.1.1.1 p.1.1.2 (p.1.2,row.1) (i.1,i.2-1))) (snd J UTab) inner

theorem unit_parallel_graph_at_poly :
    ComputableInPolyTime (fun p : ((Ramps×Int)×Int)×List JointPoint=>unitParallelGraphAt p.1.1.1 p.1.1.2 p.1.2 p.2) A OB := by
  let env := fst J Vs
  let cap := parallel_cap_poly.comp (head_affine_lines_poly.comp env.fst')
  let pv := parallel_vectors_poly.comp (env.snd'.prod (snd J Vs))
  let first := capped_score_run_poly.comp (cap.prod pv)
  let frame := fst A Tab
  let keys := (map (fst I O)).comp (snd A Tab)
  let limit := binary_add' (joint_radius_poly.comp pv) (const 1)
  let budget := ((cap.comp frame).prod keys).prod (limit.comp frame)
  let run := bounded_unit_fiber_run_poly.comp (budget.prod (pv.comp frame))
  let p := fst (encPair A Tab) UTab
  let check := unit_graph_check_poly.comp (p.fst'.fst'.prod (snd (encPair A Tab) UTab))
  have body : ComputableInPolyTime (fun p : (((Ramps×Int)×Int)×List JointPoint)×ScoreRangeTable=>
    (boundedUnitFiberRun (((parallelCap (headAffineLines p.1.1.1.1 p.1.1.1.2),p.2.map Prod.fst),
      jointRadius (parallelVectors p.1.1.2 p.1.2)+1),parallelVectors p.1.1.2 p.1.2)).map
        (unitGraphCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2)) (encPair A Tab) OB :=
    (optionElimWithInput (body := fun (p : (((Ramps×Int)×Int)×List JointPoint)×ScoreRangeTable) data=>
      some (unitGraphCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2 data)) run (const none)
      ((optionSome B).comp check)).of_enc_eq (fun p=>by
      let st := boundedUnitFiberRun (((parallelCap (headAffineLines p.1.1.1.1 p.1.1.1.2),p.2.map Prod.fst),
        jointRadius (parallelVectors p.1.1.2 p.1.2)+1),parallelVectors p.1.1.2 p.1.2)
      change OB (st.map (unitGraphCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2)) =
        OB (st.elim none (fun data=>some (unitGraphCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2 data)))
      cases st <;> rfl)
  exact (optionElimWithInput (body := fun (p : ((Ramps×Int)×Int)×List JointPoint) table=>
    (boundedUnitFiberRun (((parallelCap (headAffineLines p.1.1.1 p.1.1.2),table.map Prod.fst),
      jointRadius (parallelVectors p.1.2 p.2)+1),parallelVectors p.1.2 p.2)).map
        (unitGraphCheck p.1.1.1 p.1.1.2 p.1.2)) first (const none) body).of_enc_eq (fun p=>by
    unfold unitParallelGraphAt
    simp
    cases cappedScoreRun _ _ <;> rfl)

theorem unit_parallel_head_graph_search_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×List JointPoint=>unitParallelHeadGraphSearch p.1.1 p.1.2 p.2) H OB := by
  let ls := head_affine_lines_poly.comp (fst Shift Vs)
  let cover := parallel_cover_check_poly.comp (ls.prod (snd Shift Vs))
  let p := fst H V
  let l := snd H V
  let each := unit_parallel_graph_at_poly.comp ((p.fst'.prod l.fst').prod p.snd')
  let search := first_head_decision_poly.comp (mapWithInput (f := fun (p : (Ramps×Int)×List JointPoint)
    (l : AffineValue)=>unitParallelGraphAt p.1.1 p.1.2 l.1 p.2) ls each)
  exact cover.ite search (const (encOut:=OB) (some false))

theorem unit_parallel_head_check_poly :
    ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>unitParallelHeadCheck p.1.1 p.1.2 p.2)
      (encPair (encPair R D) Ds) OB := by
  let p := fst (encPair R D) Ds
  have args : ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>
      ((p.1.1,p.1.2.2),jointHeadVectors p.1.1 p.1.2 p.2)) (encPair (encPair R D) Ds) H :=
    (p.fst'.prod p.snd'.snd').prod joint_head_vectors_poly
  exact (unit_parallel_head_graph_search_poly.comp args).of_enc_eq (fun p=>rfl)

#print axioms unit_graph_check_poly
#print axioms unit_parallel_graph_at_poly
#print axioms unit_parallel_head_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective


