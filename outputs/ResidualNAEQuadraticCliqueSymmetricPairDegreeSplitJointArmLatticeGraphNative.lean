import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmLatticeGraph
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmLatticeNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitFiberNative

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
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev URow := encPair I Vs
private abbrev UTab := encList URow
private abbrev OB := encOption B
private abbrev Obs := encList OB
private abbrev G := encPair (encPair J RR) UTab
private abbrev A := encPair (encPair J N) Vs
private abbrev H := encPair Shift Vs

theorem lattice_graph_table_poly :
    ComputableInPolyTime (fun p : (((Ramps×Int)×Int)×(Nat×Nat))×UnitFiberTable=>
      latticeGraphTableCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2) G B := by
  let env := fst (encPair G URow) V
  let interval := snd (encPair G URow) V
  let spec := env.fst'.fst'
  let row := env.snd'
  let rad := spec.snd'.snd'
  let key := rad.prod row.fst'
  let q := lattice_key_quotient_poly.comp key
  let r := lattice_key_residue_poly.comp key
  let line := spec.fst'.snd'.prod q
  let range := interval.fst'.prod (intBin_sub' interval.snd' (const 1))
  let args := ((spec.fst'.fst'.prod line).prod (spec.snd'.fst'.prod r)).prod range
  let each := lattice_head_hull_poly.comp args
  have inner : ComputableInPolyTime (fun p : ((((Ramps×Int)×Int)×(Nat×Nat))×UnitFiberTable)×(Int×List FieldInterval)=>
      p.2.2.all (fun i=>latticeHeadHull p.1.1.1.1.1 p.1.1.1.1.2
        (p.1.1.1.2,latticeKeyQuotient p.1.1.2.2 p.2.1) p.1.1.2.1
        (latticeKeyResidue p.1.1.2.2 p.2.1) (i.1,i.2-1))) (encPair G URow) B :=
    allWithInput (test := fun (p : ((((Ramps×Int)×Int)×(Nat×Nat))×UnitFiberTable)×(Int×List FieldInterval)) (i : FieldInterval)=>
      latticeHeadHull p.1.1.1.1.1 p.1.1.1.1.2 (p.1.1.1.2,latticeKeyQuotient p.1.1.2.2 p.2.1)
        p.1.1.2.1 (latticeKeyResidue p.1.1.2.2 p.2.1) (i.1,i.2-1))
      (snd G URow).snd' each
  exact allWithInput (test := fun (p : (((Ramps×Int)×Int)×(Nat×Nat))×UnitFiberTable) (row : Int×List FieldInterval)=>
    row.2.all (fun i=>latticeHeadHull p.1.1.1.1 p.1.1.1.2 (p.1.1.2,latticeKeyQuotient p.1.2.2 row.1)
      p.1.2.1 (latticeKeyResidue p.1.2.2 row.1) (i.1,i.2-1))) (snd (encPair J RR) UTab) inner

theorem lattice_graph_cap_poly :
    ComputableInPolyTime (fun p : List AffineValue×List JointPoint=>latticeGraphCap p.1 p.2)
      (encPair Vs Vs) U := by
  let cap := parallel_cap_poly.comp (fst Vs Vs)
  let n := (length_list V).comp (snd Vs Vs)
  let f := unary_add' (unary_mul' (const (encOut:=U) 2) n) (const 1)
  exact (unary_mul' cap (unary_mul' f f)).of_enc_eq (fun p=>by simp [latticeGraphCap,pow_two])

abbrev LatticeGraphRequest := (((Ramps×Int)×Int)×Nat)×List JointPoint

theorem lattice_parallel_graph_at_poly :
    ComputableInPolyTime (fun p : LatticeGraphRequest=>latticeParallelGraphAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) A OB := by
  let env := fst (encPair J N) Vs
  let d := env.snd'
  let rsw := env.fst'.fst'
  let a := env.fst'.snd'
  let vs := snd (encPair J N) Vs
  let ls := head_affine_lines_poly.comp rsw
  let cap := lattice_graph_cap_poly.comp (ls.prod vs)
  let pv := parallel_vectors_poly.comp (a.prod vs)
  let b := lattice_radius_poly.comp (d.prod pv)
  let packed := lattice_packed_vectors_poly.comp ((d.prod b).prod pv)
  let first := capped_score_run_poly.comp (cap.prod packed)
  let frame := fst A Tab
  let keys := (map (fst I O)).comp (snd A Tab)
  let limit := binary_add' (joint_radius_poly.comp packed) (const 1)
  let budget := ((cap.comp frame).prod keys).prod (limit.comp frame)
  let run := bounded_unit_fiber_run_poly.comp (budget.prod (packed.comp frame))
  let f := fst (encPair A Tab) UTab
  let input := f.fst'
  let spec := ((env.fst'.prod (d.prod b)).comp input)
  let check := lattice_graph_table_poly.comp (spec.prod (snd (encPair A Tab) UTab))
  have body : ComputableInPolyTime (fun p : LatticeGraphRequest×ScoreRangeTable=>
      let ls := headAffineLines p.1.1.1.1.1 p.1.1.1.1.2
      let cap := latticeGraphCap ls p.1.2
      let pv := parallelVectors p.1.1.1.2 p.1.2
      let b := latticeRadius p.1.1.2 pv
      let packed := latticePackedVectors p.1.1.2 b pv
      (boundedUnitFiberRun (((cap,p.2.map Prod.fst),jointRadius packed+1),packed)).map
        (latticeGraphTableCheck p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 b))
      (encPair A Tab) OB :=
    (optionElimWithInput (body := fun (p : LatticeGraphRequest×ScoreRangeTable) data=>
      some (latticeGraphTableCheck p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2
        (latticeRadius p.1.1.2 (parallelVectors p.1.1.1.2 p.1.2)) data))
      run (const none) ((optionSome B).comp check)).of_enc_eq (fun p=>by
        let cap := latticeGraphCap (headAffineLines p.1.1.1.1.1 p.1.1.1.1.2) p.1.2
        let pv := parallelVectors p.1.1.1.2 p.1.2
        let b := latticeRadius p.1.1.2 pv
        let packed := latticePackedVectors p.1.1.2 b pv
        let st := boundedUnitFiberRun (((cap,p.2.map Prod.fst),jointRadius packed+1),packed)
        let f := latticeGraphTableCheck p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 b
        change OB (st.map f)=OB (st.elim none (fun data=>some (f data)))
        cases st <;> rfl)
  have core := optionElimWithInput (body := fun (p : LatticeGraphRequest) table=>
      let ls := headAffineLines p.1.1.1.1 p.1.1.1.2
      let cap := latticeGraphCap ls p.2
      let pv := parallelVectors p.1.1.2 p.2
      let b := latticeRadius p.1.2 pv
      let packed := latticePackedVectors p.1.2 b pv
      (boundedUnitFiberRun (((cap,table.map Prod.fst),jointRadius packed+1),packed)).map
        (latticeGraphTableCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 b))
    first (const none) body
  exact ((beq d (const 0)).ite (const (encOut:=OB) none) core).of_enc_eq (fun p=>by
    unfold latticeParallelGraphAt
    simp
    split <;> rename_i h
    · simp
    · cases cappedScoreRun _ _ <;> rfl)

theorem lattice_scales_poly : ComputableInPolyTime latticeScales Vs Ns :=
  cons' (const 1) (map (intBin_natAbs.comp (fst I I)))

theorem lattice_parallel_head_graph_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×List JointPoint=>
      latticeParallelHeadGraphSearch p.1.1 p.1.2 p.2) H OB := by
  let ls := head_affine_lines_poly.comp (fst Shift Vs)
  let cover := parallel_cover_check_poly.comp (ls.prod (snd Shift Vs))
  let env := fst (encPair H V) N
  let d := snd (encPair H V) N
  let p := env.fst'
  let a := env.snd'.fst'
  let each := lattice_parallel_graph_at_poly.comp (((p.fst'.prod a).prod d).prod p.snd')
  let scales := lattice_scales_poly.comp (fst H V).snd'
  have inner : ComputableInPolyTime (fun p : ((Ramps×Int)×List JointPoint)×AffineValue=>
      (latticeScales p.1.2).map (fun d=>latticeParallelGraphAt p.1.1.1 p.1.1.2 p.2.1 d p.1.2))
      (encPair H V) Obs :=
    mapWithInput (f := fun (p : ((Ramps×Int)×List JointPoint)×AffineValue) (d : Nat)=>
      latticeParallelGraphAt p.1.1.1 p.1.1.2 p.2.1 d p.1.2) scales each
  let mapped := mapWithInput (f := fun (p : (Ramps×Int)×List JointPoint) (l : AffineValue)=>
    (latticeScales p.2).map fun d=>latticeParallelGraphAt p.1.1 p.1.2 l.1 d p.2) ls inner
  let search := first_head_decision_poly.comp ((flatten OB).comp mapped)
  exact (cover.ite search (const (encOut:=OB) (some false))).of_enc_eq
    (fun p=>by simp [latticeParallelHeadGraphSearch,List.flatMap_def])

theorem lattice_parallel_head_check_poly :
    ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>latticeParallelHeadCheck p.1.1 p.1.2 p.2)
      (encPair (encPair R D) Ds) OB := by
  let p := fst (encPair R D) Ds
  have args : ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>
      ((p.1.1,p.1.2.2),jointHeadVectors p.1.1 p.1.2 p.2)) (encPair (encPair R D) Ds) H :=
    (p.fst'.prod p.snd'.snd').prod joint_head_vectors_poly
  exact (lattice_parallel_head_graph_poly.comp args).of_enc_eq (fun p=>rfl)

#print axioms lattice_graph_table_poly
#print axioms lattice_parallel_graph_at_poly
#print axioms lattice_parallel_head_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
