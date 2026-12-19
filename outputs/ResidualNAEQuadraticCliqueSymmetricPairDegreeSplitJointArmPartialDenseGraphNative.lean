import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPartialDenseGraph
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPartialDenseZeroKeyNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDenseUnitStartNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmLatticeGraphNative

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
private abbrev OT := encOption UTab
private abbrev OB := encOption B
private abbrev Obs := encList OB
private abbrev Q := encPair U Vs
private abbrev A := encPair (encPair J N) Vs
private abbrev H := encPair Shift Vs

theorem partial_dense_interval_table_poly :
    ComputableInPolyTime (fun p : Nat×List JointPoint=>partialDenseIntervalTable p.1 p.2) Q OT := by
  let cap := fst U Vs
  let vs := snd U Vs
  let summary := partial_dense_zero_key_summary_poly.comp vs
  let first := capped_score_run_poly.comp (cap.prod summary.snd')
  let frame := fst Q Tab
  let keys := (map (fst I O)).comp (snd Q Tab)
  let limit := binary_add' (joint_radius_poly.comp vs) (const 1)
  let budget := ((cap.comp frame).prod keys).prod (limit.comp frame)
  let args := (budget.prod (summary.fst'.comp frame)).prod (summary.snd'.comp frame)
  have body : ComputableInPolyTime (fun p : (Nat×List JointPoint)×ScoreRangeTable=>
      boundedUnitFiberRunRadius ((((p.1.1,p.2.map Prod.fst),jointRadius p.1.2+1),
        (partialDenseZeroKeySummary p.1.2).1),(partialDenseZeroKeySummary p.1.2).2))
      (encPair Q Tab) OT := bounded_unit_fiber_run_radius_poly.comp args
  exact (optionElimWithInput (body := fun (p : Nat×List JointPoint) carrier=>
      boundedUnitFiberRunRadius ((((p.1,carrier.map Prod.fst),jointRadius p.2+1),
        (partialDenseZeroKeySummary p.2).1),(partialDenseZeroKeySummary p.2).2))
    first (const none) body).of_enc_eq (fun p=>by
      unfold partialDenseIntervalTable
      simp
      cases cappedScoreRun _ _ <;> rfl)

theorem partial_dense_lattice_graph_at_poly :
    ComputableInPolyTime (fun p : LatticeGraphRequest=>partialDenseLatticeGraphAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      A OB := by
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
  let run := partial_dense_interval_table_poly.comp (cap.prod packed)
  let p := fst A UTab
  let spec := (env.fst'.prod (d.prod b)).comp p
  let check := lattice_graph_table_poly.comp (spec.prod (snd A UTab))
  let core := optionElimWithInput (body := fun (p : LatticeGraphRequest) table=>
      some (latticeGraphTableCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2
        (latticeRadius p.1.2 (parallelVectors p.1.1.2 p.2)) table))
    run (const none) ((optionSome B).comp check)
  exact ((beq d (const 0)).ite (const (encOut:=OB) none) core).of_enc_eq (fun p=>by
    unfold partialDenseLatticeGraphAt
    simp
    split <;> rename_i h
    · simp
    · cases partialDenseIntervalTable _ _ <;> rfl)

theorem enhanced_lattice_graph_at_poly :
    ComputableInPolyTime (fun p : LatticeGraphRequest=>enhancedLatticeGraphAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      A OB := by
  exact (optionElimWithInput (body := fun (_ : LatticeGraphRequest) b=>some b)
    partial_dense_lattice_graph_at_poly lattice_parallel_graph_at_poly ((optionSome B).comp (snd A B))).of_enc_eq
    (fun p=>by unfold enhancedLatticeGraphAt; cases partialDenseLatticeGraphAt _ _ _ _ _ <;> rfl)

theorem enhanced_lattice_head_graph_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×List JointPoint=>
      enhancedLatticeHeadGraphSearch p.1.1 p.1.2 p.2) H OB := by
  let ls := head_affine_lines_poly.comp (fst Shift Vs)
  let cover := parallel_cover_check_poly.comp (ls.prod (snd Shift Vs))
  let env := fst (encPair H V) N
  let d := snd (encPair H V) N
  let p := env.fst'
  let a := env.snd'.fst'
  let each := enhanced_lattice_graph_at_poly.comp (((p.fst'.prod a).prod d).prod p.snd')
  let scales := lattice_scales_poly.comp (fst H V).snd'
  have inner : ComputableInPolyTime (fun p : ((Ramps×Int)×List JointPoint)×AffineValue=>
      (latticeScales p.1.2).map (fun d=>enhancedLatticeGraphAt p.1.1.1 p.1.1.2 p.2.1 d p.1.2))
      (encPair H V) Obs :=
    mapWithInput (f := fun (p : ((Ramps×Int)×List JointPoint)×AffineValue) (d : Nat)=>
      enhancedLatticeGraphAt p.1.1.1 p.1.1.2 p.2.1 d p.1.2) scales each
  let mapped := mapWithInput (f := fun (p : (Ramps×Int)×List JointPoint) (l : AffineValue)=>
    (latticeScales p.2).map fun d=>enhancedLatticeGraphAt p.1.1 p.1.2 l.1 d p.2) ls inner
  let search := first_head_decision_poly.comp ((flatten OB).comp mapped)
  exact (cover.ite search (const (encOut:=OB) (some false))).of_enc_eq
    (fun p=>by simp [enhancedLatticeHeadGraphSearch,List.flatMap_def])

theorem enhanced_lattice_head_check_poly :
    ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>enhancedLatticeHeadCheck p.1.1 p.1.2 p.2)
      (encPair (encPair R D) Ds) OB := by
  let p := fst (encPair R D) Ds
  have args : ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>
      ((p.1.1,p.1.2.2),jointHeadVectors p.1.1 p.1.2 p.2)) (encPair (encPair R D) Ds) H :=
    (p.fst'.prod p.snd'.snd').prod joint_head_vectors_poly
  exact (enhanced_lattice_head_graph_poly.comp args).of_enc_eq (fun p=>rfl)

#print axioms partial_dense_interval_table_poly
#print axioms partial_dense_lattice_graph_at_poly
#print axioms enhanced_lattice_head_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
