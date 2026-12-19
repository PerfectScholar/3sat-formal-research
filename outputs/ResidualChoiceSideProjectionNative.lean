import ResidualChoiceSideProjection
import ResidualChoiceBipartiteNative

/-! Charge the shape check, shared-blocker scan, fixed-depth product, and binary decision. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev V := encList encNat
private abbrev H := encList V
private abbrev E := encPair encNat encNat
private abbrev ES := encList E
private abbrev P := encPair ES (encPair H H)
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev X := encPair V ES

private theorem flatten_poly : ComputableInPolyTime (List.flatten (α := Nat)) H V := by
  simpa only [List.flatMap_id'] using
    (flatMapWithInput (f := fun (_ : Rows) r => r) (id' (encIn := H)) (snd H V))

private theorem leftNames_poly : ComputableInPolyTime
    (fun p : Choices => p.2.1.flatten) P V :=
  flatten_poly.comp (snd ES (encPair H H)).fst'

private theorem rightNames_poly : ComputableInPolyTime
    (fun p : Choices => p.2.2.flatten) P V :=
  flatten_poly.comp (snd ES (encPair H H)).snd'

theorem shape_poly : ComputableInPolyTime shape P encBool := by
  have disjoint : ComputableInPolyTime
      (fun p : Choices => p.2.1.flatten.all fun x => !p.2.2.flatten.contains x) P encBool :=
    allWithInput leftNames_poly
      (bool_not.comp (contains (rightNames_poly.comp (fst P encNat)) (snd P encNat)))
  have cross : ComputableInPolyTime
      (fun p : Choices => p.1.all fun e => p.2.1.flatten.contains e.1 && p.2.2.flatten.contains e.2)
      P encBool := by
    let p := fst P E
    let e := snd P E
    exact allWithInput (fst ES (encPair H H))
      (bool_and' (contains (leftNames_poly.comp p) e.fst') (contains (rightNames_poly.comp p) e.snd'))
  have bounded : ComputableInPolyTime
      (fun p : Choices => p.2.2.all fun r => decide (r.length ≤ 3)) P encBool :=
    allWithInput (snd ES (encPair H H)).snd'
      (unary_le' ((length_list encNat).comp (snd P V)) (const 3))
  exact bool_and' (bool_and' disjoint cross) bounded

private theorem common_poly : ComputableInPolyTime
    (fun p : Choices × Nat => common p.1 p.2) (encPair P encNat) encBool := by
  let withName := encPair P encNat
  let withRow := encPair withName V
  let original := (fst withRow encNat).fst'
  let src := original.fst'.fst'
  let x := original.snd'
  let y := snd withRow encNat
  have allBlocked : ComputableInPolyTime
      (fun q : (Choices × Nat) × Row => q.2.all fun y => q.1.1.1.contains (q.1.2,y))
      withRow encBool :=
    allWithInput (snd withName V) (contains src (x.prod y))
  exact anyWithInput (fst P encNat).snd'.snd' allBlocked

theorem units_poly : ComputableInPolyTime units P V :=
  filterWithInput (test := common) leftNames_poly common_poly

private theorem keep_poly : ComputableInPolyTime
    (fun p : Row × Rows => keep p.1 p.2) (encPair V H) H := by
  let base := encPair V H
  let per := encPair base V
  have narrow : ComputableInPolyTime (fun p : (Row × Rows) × Row =>
      p.2.filter fun x => !p.1.1.contains x) per V :=
    filterWithInput (snd base V) (bool_not.comp
      (contains (fst per encNat).fst'.fst' (snd per encNat)))
  exact mapWithInput (snd V H) narrow

private theorem blockers_poly : ComputableInPolyTime
    (fun p : (Row × Edges) × Nat => blockers p.1.1 p.1.2 p.2)
    (encPair X encNat) V := by
  let base := encPair X encNat
  let original := fst base encNat
  let x := snd base encNat
  exact filterWithInput (fst X encNat).fst'
    (contains original.fst'.snd' (x.prod original.snd'))

private theorem prepend_poly : ComputableInPolyTime
    (fun p : Row × Rows => prepend p.1 p.2) (encPair V H) H := by
  let base := encPair V H
  let per := encPair base encNat
  have add : ComputableInPolyTime
      (fun p : (Row × Rows) × Nat => p.1.2.map (p.2 :: ·)) per H :=
    mapWithInput (fst base encNat).snd'
      (cons' (fst per V).snd' (snd per V))
  exact flatMapWithInput (fst V H) add

private theorem tuples_poly (k : Nat) : ComputableInPolyTime
    (fun p : (Row × Edges) × Row => tuples p.1.1 p.1.2 k p.2) (encPair X V) H := by
  let arr := snd X V
  let empty := (listIsEmpty' encNat).comp arr
  induction k with
  | zero =>
    exact (empty.ite (const [[]]) (const [])).of_enc_eq (fun ⟨_,r⟩ => by cases r <;> rfl)
  | succ k ih =>
    let ctx := fst X V
    let head := listHeadDWithInput arr (const 0)
    let tail := (listTail encNat).comp arr
    let heads := blockers_poly.comp (ctx.prod head)
    let rest := ih.comp (ctx.prod tail)
    exact (empty.ite (const [[]]) (prepend_poly.comp (heads.prod rest))).of_enc_eq
      (fun ⟨_,r⟩ => by cases r <;> rfl)

private theorem forbidden_poly : ComputableInPolyTime
    (fun p : (Row × Edges) × Rows => forbidden p.1.1 p.1.2 p.2)
    (encPair X H) H := by
  let input := encPair X H
  let table := snd X H
  let per := (tuples_poly 3).comp ((fst input V).fst'.prod (snd input V))
  exact flatMapWithInput table ((map (AutarkyProfile.dedup_poly encNat)).comp per)

private theorem fixedSign_poly (b : Bool) :
    ComputableInPolyTime (fun rs : Rows => rs.map (List.map (·,b))) H C :=
  map (map (id'.prod (const b)))

set_option maxHeartbeats 700000 in
theorem project_poly : ComputableInPolyTime project P C := by
  let menus := snd ES (encPair H H)
  let live := keep_poly.comp (units_poly.prod menus.fst')
  let seen := flatten_poly.comp live
  let forbiddenRows := forbidden_poly.comp ((seen.prod (fst ES (encPair H H))).prod menus.snd')
  let pinned := (map (cons' (id' (encIn := encNat)) (const []))).comp units_poly
  exact listAppend' (listAppend' ((fixedSign_poly true).comp live) ((fixedSign_poly false).comp pinned))
    ((fixedSign_poly false).comp forbiddenRows)

theorem narrow_poly : ComputableInPolyTime narrow C encBool :=
  allWithInput (id' (encIn := C)) (unary_le' ((length_list L).comp (snd C R)) (const 2))

theorem run_poly : ComputableInPolyTime run P (encOption encBool) := by
  let attempt := narrow_poly.ite ((optionSome encBool).comp TwoSAT.computableInPolyTime_solve) (const none)
  exact shape_poly.ite (attempt.comp project_poly) (const none)

theorem invert_poly : ComputableInPolyTime invert C C :=
  map (map ((fst encNat encBool).prod (bool_not.comp (snd encNat encBool))))

private abbrev G := ConflictTransversal.encInstance encNat

private theorem starts_poly :
    ComputableInPolyTime (fun p : Row × Row => starts p.1 p.2) (encPair V V) encBool := by
  exact allWithInput (snd V V) (bool_not.comp
    (contains (fst (encPair V V) encNat).fst' (snd (encPair V V) encNat)))

theorem splitGraph_poly : ComputableInPolyTime splitGraph G P := by
  let input := encPair H ES
  let edges := snd H ES
  let rows := fst H ES
  let sinks := (map (snd encNat encNat)).comp edges
  have guard : ComputableInPolyTime
      (fun p : ConflictTransversal.Instance Nat × Row => starts (p.1.2.map Prod.snd) p.2)
      (encPair input V) encBool :=
    starts_poly.comp ((sinks.comp (fst input V)).prod (snd input V))
  let left := filterWithInput (test := fun (g : ConflictTransversal.Instance Nat) r =>
    starts (g.2.map Prod.snd) r) rows guard
  let right := filterWithInput (test := fun (g : ConflictTransversal.Instance Nat) r =>
    !starts (g.2.map Prod.snd) r) rows (bool_not.comp guard)
  exact edges.prod (left.prod right)

theorem tryCNF_poly : ComputableInPolyTime tryCNF C (encOption encBool) :=
  optionElimWithInput (body := fun (_ : CNF Nat) g => run (splitGraph g))
    (ConflictTransversal.decode_poly.comp invert_poly) (const none)
    (run_poly.comp (splitGraph_poly.comp (snd C G)))

theorem solveCNF_poly : ComputableInPolyTime solveCNF C (encOption encBool) :=
  ChoiceBipartite.solve_poly.optionIsSome.ite (const (some true)) tryCNF_poly

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection
