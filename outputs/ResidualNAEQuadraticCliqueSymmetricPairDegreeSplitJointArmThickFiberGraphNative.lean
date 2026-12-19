import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFiberGraph
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDenseUnitStartNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPartialDenseGraphNative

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
private abbrev Ns := encList N
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev Shift := encPair R I
private abbrev J := encPair Shift I
private abbrev O := encOption V
private abbrev OS := encOption (encList I)
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev URow := encPair I Vs
private abbrev UTab := encList URow
private abbrev OT := encOption UTab
private abbrev OB := encOption B
private abbrev Obs := encList OB
private abbrev A := encPair (encPair J N) Vs
private abbrev G := encPair (encPair J N) UTab
private abbrev F := encPair (encPair (encPair Shift V) N) V
private abbrev H := encPair Shift Vs

theorem thick_fiber_cap_poly : ComputableInPolyTime thickFiberCap R U := by
  let m := length_list RR
  let n := unary_mul' (const (encOut:=U) 2) (unary_add' m (const 1))
  exact (unary_mul' n n).of_enc_eq (fun p=>by simp [thickFiberCap,pow_two])

abbrev ThickGraphRequest := (((Ramps×Int)×Int)×Nat)×List JointPoint

theorem thick_graph_prepare_poly :
    ComputableInPolyTime (fun p : ThickGraphRequest=>thickGraphPrepare p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) A OT := by
  let env := fst (encPair J N) Vs
  let radius := env.snd'
  let rsw := env.fst'.fst'
  let a := env.fst'.snd'
  let vs := snd (encPair J N) Vs
  let ls := head_affine_lines_poly.comp rsw
  let parallelCap := parallel_cap_poly.comp ls
  let cap := thick_fiber_cap_poly.comp rsw.fst'
  let pv := parallel_vectors_poly.comp (a.prod vs)
  let first := capped_score_run_poly.comp (parallelCap.prod pv)
  let frame := fst A Tab
  let keys := (map (fst I O)).comp (snd A Tab)
  let lim := binary_add' (binary_add' (joint_radius_poly.comp pv) radius) (const 1)
  let args := (((cap.comp frame).prod keys).prod (lim.comp frame)).prod (radius.comp frame)
  have body : ComputableInPolyTime (fun p : ThickGraphRequest×ScoreRangeTable=>
      let pv := parallelVectors p.1.1.1.2 p.1.2
      boundedUnitFiberRunRadius ((((thickFiberCap p.1.1.1.1.1,p.2.map Prod.fst),jointRadius pv+p.1.1.2+1),
        p.1.1.2),pv)) (encPair A Tab) OT := bounded_unit_fiber_run_radius_poly.comp (args.prod (pv.comp frame))
  exact (optionElimWithInput (body := fun (p : ThickGraphRequest) carrier=>
    let pv := parallelVectors p.1.1.2 p.2
    boundedUnitFiberRunRadius ((((thickFiberCap p.1.1.1.1,carrier.map Prod.fst),jointRadius pv+p.1.2+1),p.1.2),pv))
    first (const none) body).of_enc_eq (fun p=>by
    unfold thickGraphPrepare
    simp
    cases cappedScoreRun _ _ <;> rfl)

theorem eroded_range_poly :
    ComputableInPolyTime (fun p : Nat×FieldInterval=>erodedRange p.1 p.2) (encPair N V) V := by
  let r := intBin_natCast.comp (fst N V)
  let p := snd N V
  exact (intBin_add' p.fst' r).prod (intBin_sub' (intBin_sub' p.snd' (const 1)) r)

theorem thick_graph_component_poly :
    ComputableInPolyTime (fun p : (((Ramps×Int)×(Int×Int))×Nat)×FieldInterval=>
      thickGraphComponent p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) F OB := by
  let p := fst (encPair (encPair Shift V) N) V
  let range := eroded_range_poly.comp (p.snd'.prod (snd (encPair (encPair Shift V) N) V))
  let req := ((p.fst'.prod ((optionSome V).comp range)).prod (const (encOut:=OS) none))
  exact parallel_graph_fiber_poly.comp req

theorem thick_graph_table_poly :
    ComputableInPolyTime (fun p : (((Ramps×Int)×Int)×Nat)×UnitFiberTable=>
      thickGraphTableCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) G OB := by
  let env := fst (encPair G URow) V
  let spec := env.fst'.fst'
  let row := env.snd'
  let interval := snd (encPair G URow) V
  let args := ((spec.fst'.fst'.prod (spec.fst'.snd'.prod row.fst')).prod spec.snd').prod interval
  let each := thick_graph_component_poly.comp args
  have inner : ComputableInPolyTime (fun p : ((((Ramps×Int)×Int)×Nat)×UnitFiberTable)×(Int×List FieldInterval)=>
      p.2.2.map fun i=>thickGraphComponent p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.2.1 p.1.1.2 i)
      (encPair G URow) Obs :=
    mapWithInput (f := fun (p : ((((Ramps×Int)×Int)×Nat)×UnitFiberTable)×(Int×List FieldInterval)) (i : FieldInterval)=>
      thickGraphComponent p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.2.1 p.1.1.2 i) (snd G URow).snd' each
  let mapped := mapWithInput (f := fun (p : (((Ramps×Int)×Int)×Nat)×UnitFiberTable) (row : Int×List FieldInterval)=>
    row.2.map fun i=>thickGraphComponent p.1.1.1.1 p.1.1.1.2 p.1.1.2 row.1 p.1.2 i)
    (snd (encPair J N) UTab) inner
  exact (merge_decisions_poly.comp ((flatten OB).comp mapped)).of_enc_eq
    (fun p=>by simp [thickGraphTableCheck,List.flatMap_def])

theorem thick_parallel_graph_at_poly :
    ComputableInPolyTime (fun p : ThickGraphRequest=>thickParallelGraphAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) A OB := by
  let p := fst A UTab
  let check := thick_graph_table_poly.comp (p.fst'.prod (snd A UTab))
  exact (optionElimWithInput (body := fun (p : ThickGraphRequest) table=>
    thickGraphTableCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 table)
    thick_graph_prepare_poly (const none) check).of_enc_eq (fun p=>by
      unfold thickParallelGraphAt
      cases thickGraphPrepare _ _ _ _ _ <;> rfl)

theorem thick_graph_radii_poly : ComputableInPolyTime thickGraphRadii R Ns :=
  cons' (const 1) (map (fst N N))

theorem thick_parallel_head_graph_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×List JointPoint=>
      thickParallelHeadGraphSearch p.1.1 p.1.2 p.2) H OB := by
  let ls := head_affine_lines_poly.comp (fst Shift Vs)
  let cover := parallel_cover_check_poly.comp (ls.prod (snd Shift Vs))
  let env := fst (encPair H V) N
  let radius := snd (encPair H V) N
  let p := env.fst'
  let a := env.snd'.fst'
  let each := thick_parallel_graph_at_poly.comp (((p.fst'.prod a).prod radius).prod p.snd')
  let radii := thick_graph_radii_poly.comp (fst H V).fst'.fst'
  have inner : ComputableInPolyTime (fun p : ((Ramps×Int)×List JointPoint)×AffineValue=>
      (thickGraphRadii p.1.1.1).map (fun radius=>thickParallelGraphAt p.1.1.1 p.1.1.2 p.2.1 radius p.1.2))
      (encPair H V) Obs :=
    mapWithInput (f := fun (p : ((Ramps×Int)×List JointPoint)×AffineValue) (radius : Nat)=>
      thickParallelGraphAt p.1.1.1 p.1.1.2 p.2.1 radius p.1.2) radii each
  let mapped := mapWithInput (f := fun (p : (Ramps×Int)×List JointPoint) (l : AffineValue)=>
    (thickGraphRadii p.1.1).map fun radius=>thickParallelGraphAt p.1.1 p.1.2 l.1 radius p.2) ls inner
  let search := first_head_decision_poly.comp ((flatten OB).comp mapped)
  exact (cover.ite search (const (encOut:=OB) (some false))).of_enc_eq
    (fun p=>by simp [thickParallelHeadGraphSearch,List.flatMap_def])

theorem thick_parallel_head_check_poly :
    ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>thickParallelHeadCheck p.1.1 p.1.2 p.2)
      (encPair (encPair R D) Ds) OB := by
  let p := fst (encPair R D) Ds
  have args : ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>
      ((p.1.1,p.1.2.2),jointHeadVectors p.1.1 p.1.2 p.2)) (encPair (encPair R D) Ds) H :=
    (p.fst'.prod p.snd'.snd').prod joint_head_vectors_poly
  exact (thick_parallel_head_graph_poly.comp args).of_enc_eq (fun p=>rfl)

#print axioms thick_graph_prepare_poly
#print axioms thick_graph_table_poly
#print axioms thick_parallel_head_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
