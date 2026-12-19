import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelHeadGraph
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParallelCoverNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseHeadCheckNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetHeadNative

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
private abbrev Is := encList I
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev Shift := encPair R I
private abbrev J := encPair Shift V
private abbrev O := encOption V
private abbrev OS := encOption Is
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev OT := encOption Tab
private abbrev OB := encOption B
private abbrev Obs := encList OB
private abbrev F := encPair (encPair J O) OS
private abbrev A := encPair (encPair Shift I) Vs
private abbrev H := encPair Shift Vs

theorem head_lower_anchor_poly :
    ComputableInPolyTime (fun p : Ramps×Int=>headLowerAnchor p.1 p.2) Shift I := by
  let sum := binary_sum.comp ((map (fst N N)).comp (fst R I))
  let abs := intBin_natAbs.comp (snd R I)
  exact intBin_neg.comp (intBin_natCast.comp (binary_add' (binary_add' sum abs) (const 1)))

theorem head_line_at_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×Int=>headLineAt p.1.1 p.1.2 p.2) (encPair Shift I) V := by
  let a := snd Shift I
  exact head_interval_line_poly.comp ((fst Shift I).prod (a.prod (intBin_add' a (const 1))))

theorem head_affine_lines_poly :
    ComputableInPolyTime (fun p : Ramps×Int=>headAffineLines p.1 p.2) Shift Vs := by
  let anchors := cons' head_lower_anchor_poly head_knots_poly
  exact mapWithInput (f := fun (p : Ramps×Int) (a : Int)=>headLineAt p.1 p.2 a)
    anchors head_line_at_poly

theorem head_graph_point_poly :
    ComputableInPolyTime (fun p : ((Ramps×Int)×AffineValue)×Int=>
      headGraphPoint p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair J I) B := by
  let ctx := fst J I
  let x := snd J I
  let rs := ctx.fst'.fst'
  let w := ctx.fst'.snd'
  let actual := patch_pair_value_poly.comp (rs.prod (w.prod x))
  let l := ctx.snd'
  let expected := intBin_add' (intBin_mul' l.fst' x) l.snd'
  exact beq actual expected

theorem head_graph_ends_poly :
    ComputableInPolyTime (fun p : ((Ramps×Int)×AffineValue)×ScoreRange=>
      headGraphEnds p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair J V) B := by
  let ctx := fst J V
  let range := snd J V
  let rs := ctx.fst'.fst'
  let w := ctx.fst'.snd'
  let l := ctx.snd'
  let lo := range.fst'
  let hi := range.snd'
  let leftActual := patch_pair_value_poly.comp (rs.prod (w.prod lo))
  let rightActual := patch_pair_value_poly.comp (rs.prod (w.prod hi))
  let leftExpected := intBin_add' (intBin_mul' l.fst' lo) l.snd'
  let rightExpected := intBin_add' (intBin_mul' l.fst' hi) l.snd'
  exact (bool_and' (beq leftActual leftExpected) (beq rightActual rightExpected)).of_enc_eq (fun p=>rfl)
theorem head_graph_hull_poly :
    ComputableInPolyTime (fun p : ((Ramps×Int)×AffineValue)×ScoreRange=>
      headGraphHull p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair J V) B := by
  let Q := encPair J V
  let ctx := fst Q I
  let k := snd Q I
  let range := ctx.snd'
  let within := bool_and' (intBin_le' range.fst' k) (intBin_le' k range.snd')
  let value := head_graph_point_poly.comp (ctx.fst'.prod k)
  have each : ComputableInPolyTime (fun p : (((Ramps×Int)×AffineValue)×ScoreRange)×Int=>
    if p.1.2.1≤p.2 ∧ p.2≤p.1.2.2 then headGraphPoint p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2 else true)
      (encPair Q I) B := (within.ite value (const true)).of_enc_eq (fun p=>by simp)
  let knots := head_knots_poly.comp (fst J V).fst'
  let all := allWithInput (test := fun (p : ((Ramps×Int)×AffineValue)×ScoreRange) (k : Int)=>
    if p.2.1≤k ∧ k≤p.2.2 then headGraphPoint p.1.1.1 p.1.1.2 p.1.2 k else true) knots each
  exact bool_and' head_graph_ends_poly all

theorem parallel_graph_fiber_poly :
    ComputableInPolyTime (fun p : (((Ramps×Int)×AffineValue)×Option ScoreRange)×FiberSamples=>
      parallelGraphFiber p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) F OB := by
  let p := fst F Is
  let ctx := p.fst'.fst'
  let list := snd F Is
  let each := head_graph_point_poly.comp ((ctx.comp (fst (encPair F Is) I)).prod (snd (encPair F Is) I))
  have all := allWithInput (test := fun (p : ((((Ramps×Int)×AffineValue)×Option ScoreRange)×FiberSamples)×List Int) (x : Int)=>
    headGraphPoint p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 x) list each
  let good := fst F V
  let range := snd F V
  let args := good.fst'.fst'.prod range
  let hull := head_graph_hull_poly.comp args
  let ends := head_graph_ends_poly.comp args
  have absent := optionElimWithInput (body := fun (p : (((Ramps×Int)×AffineValue)×Option ScoreRange)×FiberSamples) r=>
    if headGraphHull p.1.1.1.1 p.1.1.1.2 p.1.1.2 r then some true
    else if headGraphEnds p.1.1.1.1 p.1.1.1.2 p.1.1.2 r then none else some false)
    (fst (encPair J O) OS).snd' (const (encOut:=OB) (some true))
    (hull.ite (const (encOut:=OB) (some true)) (ends.ite (const none) (const (encOut:=OB) (some false))))
  have known : ComputableInPolyTime (fun p : ((((Ramps×Int)×AffineValue)×Option ScoreRange)×FiberSamples)×List Int=>
      some (p.2.all (headGraphPoint p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2))) (encPair F Is) OB :=
    (optionSome B).comp all
  exact (optionElimWithInput (body := fun (p : (((Ramps×Int)×AffineValue)×Option ScoreRange)×FiberSamples) xs=>
      some (xs.all (headGraphPoint p.1.1.1.1 p.1.1.1.2 p.1.1.2)))
    (snd (encPair J O) OS) absent known).of_enc_eq (fun p=>by
      cases p.2 <;> cases p.1.2 <;> simp [parallelGraphFiber])

theorem parallel_graph_at_poly :
    ComputableInPolyTime (fun p : ((Ramps×Int)×Int)×List JointPoint=>
      parallelGraphAt p.1.1.1 p.1.1.2 p.1.2 p.2) A OB := by
  let env := fst (encPair Shift I) Vs
  let ls := head_affine_lines_poly.comp env.fst'
  let cap := parallel_cap_poly.comp ls
  let pv := parallel_vectors_poly.comp (env.snd'.prod (snd (encPair Shift I) Vs))
  let first := capped_score_run_poly.comp (cap.prod pv)
  let frame := fst A Tab
  let tab := snd A Tab
  let keys := (map (fst I O)).comp tab
  let samples := fiber_sample_run_poly.comp (((cap.comp frame).prod keys).prod (pv.comp frame))
  let p := fst (encPair A Tab) Row
  let row := snd (encPair A Tab) Row
  let lookup := fiber_sample_lookup_poly.comp ((samples.comp p).prod row.fst')
  let ctx := p.fst'.fst'
  let graph := (ctx.fst'.prod (ctx.snd'.prod row.fst')).prod row.snd'
  let each := parallel_graph_fiber_poly.comp (graph.prod lookup)
  have mapped := mapWithInput (f := fun (p : (((Ramps×Int)×Int)×List JointPoint)×ScoreRangeTable)
      (row : Int×Option ScoreRange)=>
    parallelGraphFiber p.1.1.1.1 p.1.1.1.2 (p.1.1.2,row.1) row.2
      (fiberSampleLookup (fiberSampleRun (parallelCap (headAffineLines p.1.1.1.1 p.1.1.1.2))
        (p.2.map Prod.fst) (parallelVectors p.1.1.2 p.1.2)) row.1)) tab each
  have body : ComputableInPolyTime (fun p : (((Ramps×Int)×Int)×List JointPoint)×ScoreRangeTable=>
    mergeDecisions (p.2.map fun row=>parallelGraphFiber p.1.1.1.1 p.1.1.1.2 (p.1.1.2,row.1) row.2
      (fiberSampleLookup (fiberSampleRun (parallelCap (headAffineLines p.1.1.1.1 p.1.1.1.2))
        (p.2.map Prod.fst) (parallelVectors p.1.1.2 p.1.2)) row.1))) (encPair A Tab) OB :=
    merge_decisions_poly.comp mapped
  exact (optionElimWithInput (body := fun (p : ((Ramps×Int)×Int)×List JointPoint) table=>
    mergeDecisions (table.map fun row=>parallelGraphFiber p.1.1.1 p.1.1.2 (p.1.2,row.1) row.2
      (fiberSampleLookup (fiberSampleRun (parallelCap (headAffineLines p.1.1.1 p.1.1.2))
        (table.map Prod.fst) (parallelVectors p.1.2 p.2)) row.1)))
    first (const none) body).of_enc_eq (fun p=>by
    unfold parallelGraphAt
    simp
    cases cappedScoreRun _ _ <;> rfl)

theorem parallel_head_graph_search_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×List JointPoint=>
      parallelHeadGraphSearch p.1.1 p.1.2 p.2) H OB := by
  let ls := head_affine_lines_poly.comp (fst Shift Vs)
  let cover := parallel_cover_check_poly.comp (ls.prod (snd Shift Vs))
  let p := fst H V
  let l := snd H V
  let each := parallel_graph_at_poly.comp ((p.fst'.prod l.fst').prod p.snd')
  let search := first_head_decision_poly.comp (mapWithInput (f := fun (p : (Ramps×Int)×List JointPoint)
    (l : AffineValue)=>parallelGraphAt p.1.1 p.1.2 l.1 p.2) ls each)
  exact cover.ite search (const (encOut:=OB) (some false))

theorem joint_head_vectors_poly :
    ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>jointHeadVectors p.1.1 p.1.2 p.2)
      (encPair (encPair R D) Ds) Vs := by
  let Q := encPair (encPair R D) Ds
  let p := (fst Q D).fst'
  let w := (snd Q D).snd'
  let value := patch_pair_value_poly.comp (p.fst'.prod (p.snd'.snd'.prod w))
  exact mapWithInput (f := fun (p : (Ramps×(Nat×Int))×Charges) (e : Nat×Int)=>
    (e.2,patchPairValue p.1.1 p.1.2.2 e.2)) (snd (encPair R D) Ds) (w.prod value)

theorem parallel_head_check_poly :
    ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>parallelHeadCheck p.1.1 p.1.2 p.2)
      (encPair (encPair R D) Ds) OB := by
  let p := fst (encPair R D) Ds
  have args : ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>
      ((p.1.1,p.1.2.2),jointHeadVectors p.1.1 p.1.2 p.2)) (encPair (encPair R D) Ds) H :=
    (p.fst'.prod p.snd'.snd').prod joint_head_vectors_poly
  exact (parallel_head_graph_search_poly.comp args).of_enc_eq (fun p=>rfl)

#print axioms head_affine_lines_poly
#print axioms parallel_graph_at_poly
#print axioms parallel_head_graph_search_poly
#print axioms parallel_head_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective


