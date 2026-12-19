import ResidualConditionalHornGroupedClosure
import ResidualSemanticSupportFloodClosureNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 4300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev G := encPair R C
private abbrev Gs := encList G
private abbrev Q := encPair C (encPair Gs C)

private theorem take_two_poly : ComputableInPolyTime (fun r : Row => r.take 2) R R :=
  listTakeWithInput id' (const (encOut := U) 2)

private theorem item_two_poly : ComputableInPolyTime (fun r => item r 2) R L :=
  listGetDWithInput id' (const (encOut := U) 2) (0,false)

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem layouts_poly : ComputableInPolyTime layouts C C :=
  flatMapWithInput (f := fun (_ : Rows) r => arrangements r) id' (arrangements_poly.comp (snd C R))

private theorem heads_poly : ComputableInPolyTime heads C C :=
  (AutarkyProfile.dedup_poly R).comp (map take_two_poly)

private theorem tail_pins_poly : ComputableInPolyTime (fun p : Rows × Row => tailPins p.1 p.2)
    (encPair C R) R := by
  let data := fst (encPair C R) R
  let row := snd (encPair C R) R
  let matching := beq (take_two_poly.comp row) data.snd'
  let groupRows := filterWithInput (test := fun (p : Rows × Row) r => r.take 2 == p.2) (fst C R) matching
  exact (AutarkyProfile.dedup_poly L).comp ((map item_two_poly).comp groupRows)

attribute [local irreducible] tailPins in
private theorem pins_poly : ComputableInPolyTime (fun p : Rows × Row => pins p.1 p.2)
    (encPair C R) R :=
  (AutarkyProfile.dedup_poly L).comp (listAppend' ((map flip_poly).comp (snd C R)) tail_pins_poly)

private theorem units_poly : ComputableInPolyTime PinSummary.ClauseHull.Formula.unitPins R C :=
  map (cons' (id' (encIn := L)) (const []))

private theorem cofactor_poly : ComputableInPolyTime (fun p : Rows × Row => cofactor p.1 p.2)
    (encPair C R) C :=
  listAppend' (units_poly.comp (snd C R)) (binary_poly.comp SemanticSupport.FloodClosure.restrictList_poly)

attribute [local irreducible] cofactor pins in
private theorem group_poly : ComputableInPolyTime (fun p : Rows × Rows × Row => group p.1 p.2.1 p.2.2)
    (encPair C (encPair C R)) G :=
  (snd C (encPair C R)).snd'.prod
    (cofactor_poly.comp ((fst C (encPair C R)).prod (pins_poly.comp (snd C (encPair C R)))))

attribute [local irreducible] group heads layouts binary in
theorem prepare_poly : ComputableInPolyTime prepare C Q := by
  let input := encPair C C
  let lr := snd C C
  let keys := heads_poly.comp lr
  let seed := binary_poly.comp (fst C C)
  let ctx := fst input R
  let item := snd input R
  let payload := ctx.fst'.prod (ctx.snd'.prod item)
  have jobs : ComputableInPolyTime (fun p : Rows × Rows => (heads p.2).map (group p.1 p.2))
      input Gs :=
    mapWithInput (f := fun (p : Rows × Rows) h => group p.1 p.2 h) keys (group_poly.comp payload)
  let book := (AutarkyProfile.dedup_poly R).comp (listAppend' seed keys)
  exact (seed.prod (jobs.prod book)).comp (id'.prod layouts_poly)

private theorem initial_poly : ComputableInPolyTime initial Q C :=
  filterWithInput (test := fun (p : Plan) r => p.1.contains r)
    (snd C (encPair Gs C)).snd' (contains (fst Q R).fst' (snd Q R))

private theorem rejects_poly : ComputableInPolyTime (fun p : Group × Rows => rejects p.1 p.2)
    (encPair G C) B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp
    (listAppend' (fst G C).snd' (snd G C)))

attribute [local irreducible] rejects in
private theorem marked_poly : ComputableInPolyTime (fun p : Plan × Rows => marked p.1 p.2)
    (encPair Q C) C := by
  let ctx := fst (encPair Q C) G
  let g := snd (encPair Q C) G
  let tested := rejects_poly.comp (g.prod ctx.snd')
  let ready := filterWithInput (test := fun (p : Plan × Rows) g => rejects g p.2)
    (fst Q C).snd'.fst' tested
  exact (map (fst R C)).comp ready

attribute [local irreducible] marked in
private theorem step_poly : ComputableInPolyTime (fun p : Plan × Rows => step p.1 p.2)
    (encPair Q C) C := by
  let input := encPair Q C
  let data := encPair C (encPair C C)
  let ctx := fst data R
  let r := snd data R
  let state := ctx.snd'
  let keep := bool_or' (contains state.fst' r) (contains state.snd' r)
  let program := filterWithInput (test := fun (p : Rows × Rows × Rows) r => accepts p.2.1 p.2.2 r)
    (fst C (encPair C C)) keep
  exact program.comp ((fst Q C).snd'.snd'.prod ((snd Q C).prod marked_poly))

attribute [local irreducible] step initial in
theorem close_poly : ComputableInPolyTime close Q C := by
  let book := (snd C (encPair Gs C)).snd'
  let fuel := (length_list R).comp book
  have body : ComputableInPolyTime (fun p : Plan => (step p)^[p.2.2.length] (initial p)) Q C :=
    iterateWith (par := id) (step := step) id' fuel initial_poly step_poly
      book.polyBounded_length (fun p k _ => length_encList_sublist R (after_sublist p k))
  exact body

attribute [local irreducible] prepare close finish in
theorem attempt_poly : ComputableInPolyTime attempt C O :=
  (computableInPolyTime_all_length_le 3).ite
    (finish_poly.comp (id'.prod (close_poly.comp prepare_poly))) (const none)

attribute [local irreducible] attempt FusionClosure.solve in
theorem solve_poly : ComputableInPolyTime solve C O :=
  orElse_poly attempt_poly FusionClosure.solve_poly

#print axioms cofactor_poly
#print axioms marked_poly
#print axioms prepare_poly
#print axioms close_poly
#print axioms attempt_poly
#print axioms solve_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped
