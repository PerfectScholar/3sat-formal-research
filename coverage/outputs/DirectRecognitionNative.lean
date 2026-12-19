import DirectCoverageRunner
import ResidualSemanticSupportChoiceLearningNative
import ResidualConflictTransversalNative

/-! Bit-cost certification for the unchanged direct-graph entry. -/
namespace CanonicalResidual.Coverage.DirectRecognition

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth SemanticSupport ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit

set_option maxHeartbeats 2000000

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encVertex
private abbrev S := encPair V L
private abbrev SS := encList S
private abbrev E := encPair V V
private abbrev ES := encList E
private abbrev VS := encList V
private abbrev B := encList VS
private abbrev G := encInstance V
private abbrev Q := ClassRelaxation.encInput
private abbrev O := encOption encBool

private theorem edgesFrom_poly : ComputableInPolyTime
    (fun p : (CNF Nat × List Site) × Site =>
      (p.1.2.filter fun y => (p.2.1.1 < y.1.1) &&
        !ChoicePath.compatible p.1.1 p.2.2 y.2).map fun y => (p.2.1,y.1))
    (encPair (encPair C SS) S) ES := by
  let I := encPair (encPair C SS) S
  let left := fst I S
  let x := left.snd'
  let y := snd I S
  have conflict := ChoicePath.compatible_poly.comp (left.fst'.fst'.prod (x.snd'.prod y.snd'))
  have test := bool_and' (unary_lt' x.fst'.fst' y.fst'.fst') (bool_not.comp conflict)
  have filtered := filterWithInput
    (test := fun (p : (CNF Nat × List Site) × Site) y =>
      (p.2.1.1 < y.1.1) && !ChoicePath.compatible p.1.1 p.2.2 y.2)
    (fst (encPair C SS) S).snd' test
  exact mapWithInput (f := fun (p : (CNF Nat × List Site) × Site) y => (p.2.1,y.1))
    filtered (x.fst'.prod y.fst')

theorem graphWith_poly : ComputableInPolyTime
    (fun p : CNF Nat × CNF Nat => graphWith p.1 p.2) (encPair C C) G := by
  have edges := flatMapWithInput
    (f := fun (p : CNF Nat × List Site) x =>
      (p.2.filter fun y => (x.1.1 < y.1.1) &&
        !ChoicePath.compatible p.1 x.2 y.2).map fun y => (x.1,y.1))
    (snd C SS) edgesFrom_poly
  let rows := snd C C
  exact (computableInPolyTime_blocks.comp rows).prod
    (edges.comp ((fst C C).prod (computableInPolyTime_sites.comp rows)))

theorem directGraph_poly : ComputableInPolyTime directGraph C G := by
  have trim : ComputableInPolyTime
      (fun ctx : CNF Nat × CNF Nat => PinnedChoices.trim ctx.1 [] ctx.2) (encPair C C) C :=
    PinnedChoices.trim_poly.comp
    (((fst C C).prod (const (encOut := R) ([] : Clause Nat))).prod (snd C C))
  have onCtx : ComputableInPolyTime
      (fun ctx : CNF Nat × CNF Nat => graphWith ctx.1 (PinnedChoices.trim ctx.1 [] ctx.2))
      (encPair C C) G := graphWith_poly.comp ((fst C C).prod trim)
  unfold directGraph
  exact onCtx.comp ChoiceLearning.context_poly

private theorem blockedBase_poly : ComputableInPolyTime blockedBase C encBool :=
  BinaryAffine.blocked_poly.comp (ChoiceLearning.context_poly.fst'.prod (const []))

private theorem vertices_poly : ComputableInPolyTime
    (fun g : Instance Vertex => g.1.flatten) G VS :=
  (flatten V).comp (fst B ES)

private theorem adjacentB_poly : ComputableInPolyTime
    (fun p : (Instance Vertex × Vertex) × Vertex => adjacentB p.1.1 p.1.2 p.2)
    (encPair (encPair G V) V) encBool := by
  let p := fst (encPair G V) V
  let w := snd (encPair G V) V
  let v := p.snd'
  let edges := p.fst'.snd'
  exact bool_or' (contains edges (v.prod w)) (contains edges (w.prod v))

private theorem near_poly : ComputableInPolyTime
    (fun p : Instance Vertex × Vertex => near p.1 p.2) (encPair G V) VS :=
  filterWithInput (test := fun (p : Instance Vertex × Vertex) w => adjacentB p.1 p.2 w)
    (vertices_poly.comp (fst G V)) adjacentB_poly

private theorem close_poly : ComputableInPolyTime
    (fun p : Instance Vertex × List Vertex => close p.1 p.2) (encPair G VS) VS := by
  let t := snd G VS
  have ns := flatMapWithInput (f := fun (p : Instance Vertex × List Vertex) v => near p.1 v)
    t (near_poly.comp ((fst (encPair G VS) V).fst'.prod (snd (encPair G VS) V)))
  exact (AutarkyProfile.dedup_poly V).comp (listAppend' t ns)

private theorem radius2_poly : ComputableInPolyTime
    (fun p : Instance Vertex × Vertex => radius2 p.1 p.2) (encPair G V) VS := by
  let g := fst G V
  have seed := cons' (snd G V) (const [])
  exact close_poly.comp (g.prod (close_poly.comp (g.prod seed)))

private theorem radius3_poly : ComputableInPolyTime
    (fun p : Instance Vertex × Vertex => radius3 p.1 p.2) (encPair G V) VS :=
  close_poly.comp ((fst G V).prod radius2_poly)

private theorem endpoints_poly : ComputableInPolyTime hasEndpoints G encBool := by
  let live := vertices_poly.comp (fst G E)
  let edge := snd G E
  exact allWithInput (test := fun (g : Instance Vertex) e =>
    g.1.flatten.contains e.1 && g.1.flatten.contains e.2) (snd B ES)
    (bool_and' (contains live edge.fst') (contains live edge.snd'))

private theorem nodup_poly : ComputableInPolyTime
    (fun s : List Vertex => decide s.Nodup) VS encBool := by
  apply (distinct_poly V).of_enc_eq
  intro s
  congr 1
  exact Bool.eq_iff_iff.mpr (by
    simp only [distinctList, decide_eq_true_eq, beq_iff_eq, List.nodup_iff_length_dedup_eq])

theorem check_poly : ComputableInPolyTime check G encBool := by
  have width := allWithInput (test := fun (_ : Instance Vertex) row => decide (row.length ≤ 3))
    (fst B ES) (unary_le' ((length_list V).comp (snd G VS)) (const 3))
  have ok := allWithInput (test := fun (g : Instance Vertex) v =>
    decide ((near g v).length ≤ 2) && decide ((radius3 g v).length ≤ 3)) vertices_poly
    (bool_and' (unary_le' ((length_list V).comp near_poly) (const 2))
      (unary_le' ((length_list V).comp radius3_poly) (const 3)))
  exact bool_and' (bool_and' (bool_and' width (nodup_poly.comp vertices_poly)) endpoints_poly) ok

private theorem pickLabel_poly : ComputableInPolyTime
    (fun p : Instance Vertex × Vertex => pickLabel p.1 p.2) (encPair G V) V := by
  let found := findWithInput (test := fun (p : Instance Vertex × Vertex) w =>
    (radius2 p.1 p.2).contains w) (vertices_poly.comp (fst G V))
    (contains (radius2_poly.comp (fst (encPair G V) V)) (snd (encPair G V) V))
  apply (optionElimWithInput (body := fun (_ : Instance Vertex × Vertex) (w : Vertex) => w)
    found (snd G V) (snd (encPair G V) V)).of_enc_eq
  intro p
  simp only [pickLabel, Function.comp_apply]
  cases p.1.1.flatten.find? (fun w => (radius2 p.1 p.2).contains w) <;> rfl

private theorem tagged_poly : ComputableInPolyTime tagged G Q := by
  have labels := mapWithInput (f := fun (g : Instance Vertex) v => (v,Sum.inr (pickLabel g v)))
    vertices_poly ((snd G V).prod ((sumInr encNat V).comp pickLabel_poly))
  exact (id' (encIn := G)).prod labels

theorem recognize_poly : ComputableInPolyTime recognize G (encOption Q) :=
  check_poly.ite ((optionSome Q).comp tagged_poly) (const none)

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) C O := by
  have useCore : ComputableInPolyTime
      (fun f => (recognize (directGraph f)).bind (HallProbe.Induced.solveTrim cap)) C O := by
    apply (optionElimWithInput (body := fun (_ : CNF Nat) (q : Input) => HallProbe.Induced.solveTrim cap q)
      (recognize_poly.comp directGraph_poly) (const none)
      ((HallProbe.Induced.solveTrim_poly cap).comp (snd C Q))).of_enc_eq
    intro f
    simp only [Function.comp_apply]
    cases recognize (directGraph f) <;> rfl
  unfold solve
  exact blockedBase_poly.ite (const (some false)) useCore

theorem normalizedSolve_poly (cap : Nat) : ComputableInPolyTime (normalizedSolve cap) C O :=
  (solve_poly cap).comp (ChoiceLearning.prepareThree_poly 1)

end CanonicalResidual.Coverage.DirectRecognition

#print axioms CanonicalResidual.Coverage.DirectRecognition.normalizedSolve_poly

