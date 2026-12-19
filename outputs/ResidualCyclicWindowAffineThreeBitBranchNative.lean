import ResidualCyclicWindowAffineThreeBitBranchSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ThreeBitBranch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open TwoTerminal (Names)
open TernaryMixedRelation (Point Table points encPoint encTable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 3100000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encList N
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev S := encPair G F
private abbrev A := encPair E (encPair E E)
private abbrev Y := encPair N (encPair N N)
private abbrev O := encOption B
private abbrev Q := encOption S
private abbrev AY := encOption Y
private abbrev C := encPair S K
private abbrev H := encPair K A
private abbrev J := encPair C A
private abbrev T := encPair H encTable
private abbrev D := encPair J encTable
private abbrev Report := encPair encPoint O
private abbrev ReportList := encList Report

private theorem bindPoly {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}
    {value : α → Option β} {body : α → β → Option γ}
    (read : ComputableInPolyTime value ea (encOption eb))
    (run : ComputableInPolyTime (fun p : α × β => body p.1 p.2) (encPair ea eb) (encOption ec)) :
    ComputableInPolyTime (fun a => (value a).bind (body a)) ea (encOption ec) :=
  (optionElimWithInput read (const none) run).of_enc_eq (fun a => by cases value a <;> rfl)

private theorem pack_poly : ComputableInPolyTime pack G (encOption A) := by
  let hd := headD (encA := E) (encL := encList E) Pair.pad
  let tl := tail (encA := E) (encL := encList E)
  let ready := decide_eq' (length_list E) (const (encOut := U) 3)
  let built := (optionSome A).comp (hd.prod ((hd.comp tl).prod (hd.comp (tl.comp tl))))
  exact (ready.ite built (const none)).of_enc_eq (fun rs => by
    simp only [pack,Function.comp_apply]
    by_cases h : rs.length = 3 <;> simp [h])

attribute [local irreducible] pack AffineRelativeBasis.select CutStream.cutBoard in
theorem axes_poly : ComputableInPolyTime (fun s : Rows × Names => axes s.1 s.2) (encPair G K) (encOption A) :=
  pack_poly.comp (AffineRelativeBasis.select_poly.comp (CutStream.cutBoard_poly.prod (fst G K)))

attribute [local irreducible] OneBitBranch.pin in
theorem pins_poly :
    ComputableInPolyTime (fun a : (Names × Axes) × Point => pins a.1.1 a.1.2 a.2)
      (encPair H encPoint) G := by
  let q := fst H encPoint
  let w := snd H encPoint
  let p := q.snd'
  let x := OneBitBranch.pin_poly.comp ((q.fst'.prod p.fst').prod w.fst')
  let y := OneBitBranch.pin_poly.comp ((q.fst'.prod p.snd'.fst').prod w.snd'.fst')
  let z := OneBitBranch.pin_poly.comp ((q.fst'.prod p.snd'.snd').prod w.snd'.snd')
  exact cons' x (cons' y (cons' z (const (encOut := G) [])))

private theorem local_poly :
    ComputableInPolyTime (fun q : State × Names => TwoBitContraction.localBase q.1 q.2) C S := by
  let g := snd S K
  let s := fst S K
  exact (Marginal.projectTo_poly.comp (s.fst'.prod g)).prod (TwoTerminal.localRows_poly.comp (s.snd'.prod g))

attribute [local irreducible] Component.solvePieces TwoBitContraction.localBase pins in
theorem replies_poly (cap : Nat) :
    ComputableInPolyTime (fun q : (State × Names) × Axes => replies cap q.1.1 q.1.2 q.2) J ReportList := by
  let frame := fst C A
  let prepared := (local_poly.comp frame).prod (frame.snd'.prod (snd C A))
  let context := encPair S H
  let source := fst context encPoint
  let word := snd context encPoint
  let b := source.fst'
  let rowsFor := pins_poly.comp (source.snd'.prod word)
  let check := (Component.solvePieces_poly cap).comp ((listAppend' b.fst' rowsFor).prod b.snd')
  let table := mapWithInput (f := fun (q : State × (Names × Axes)) w =>
    (w,Component.solvePieces cap (query q.1 q.2.1 q.2.2 w))) (const (encOut := encTable) points) (word.prod check)
  exact table.comp prepared

attribute [local irreducible] TwoBitContraction.rim in
theorem outside_poly :
    ComputableInPolyTime (fun q : Names × Axes => outsidePorts q.1 q.2) H AY := by
  let ns := fst K A
  let p := snd K A
  let x := TwoBitContraction.rim_poly.comp (ns.prod p.fst')
  let y := TwoBitContraction.rim_poly.comp (ns.prod p.snd'.fst')
  let z := TwoBitContraction.rim_poly.comp (ns.prod p.snd'.snd')
  let single {f} (l : ComputableInPolyTime f H K) := decide_eq' ((length_list N).comp l) (const (encOut := U) 1)
  let head {f} (l : ComputableInPolyTime f H K) := (headD (encA := N) (encL := K) 0).comp l
  let enough := bool_and' (bool_and' (single x) (single y)) (single z)
  exact enough.ite ((optionSome Y).comp ((head x).prod ((head y).prod (head z)))) (const none)

theorem reuse_poly : ComputableInPolyTime reusePorts K AY := by
  let x := headD (encA := N) (encL := K) 0
  let tl := tail (encA := N) (encL := K)
  let y := x.comp tl
  let z := y.comp tl
  let ne {f g} (a : ComputableInPolyTime f K N) (b : ComputableInPolyTime g K N) := bool_not.comp (beq a b)
  let enough := bool_and' (bool_and' (bool_and' (unary_le' (const 3) (length_list N)) (ne x y)) (ne x z)) (ne y z)
  exact enough.ite ((optionSome Y).comp (x.prod (y.prod z))) (const none)

attribute [local irreducible] TwoBitContraction.rim in
private theorem wire_poly :
    ComputableInPolyTime (fun a : (Names × Eqn) × Nat => TwoBitContraction.readout a.1.1 a.1.2 a.2)
      (encPair (encPair K E) N) E := by
  let q := fst (encPair K E) N
  exact encAffineEquation_mk_polyTime N (cons' (snd (encPair K E) N) (TwoBitContraction.rim_poly.comp q))
    (encAffineEquation_rhs_polyTime N q.snd')

attribute [local irreducible] TwoBitContraction.readout in
theorem readouts_poly :
    ComputableInPolyTime (fun a : (Names × Axes) × Ports => readouts a.1.1 a.1.2 a.2) (encPair H Y) G := by
  let q := fst H Y
  let p := q.snd'
  let v := snd H Y
  let x := wire_poly.comp ((q.fst'.prod p.fst').prod v.fst')
  let y := wire_poly.comp ((q.fst'.prod p.snd'.fst').prod v.snd'.fst')
  let z := wire_poly.comp ((q.fst'.prod p.snd'.snd').prod v.snd'.snd')
  exact cons' x (cons' y (cons' z (const (encOut := G) [])))

attribute [local irreducible] flip in
theorem translate_poly :
    ComputableInPolyTime (fun q : Axes × Table => translate q.1 q.2) (encPair A encTable) encTable := by
  let q := fst (encPair A encTable) encPoint
  let a := q.fst'
  let bits := (encAffineEquation_rhs_polyTime N a.fst').prod
    ((encAffineEquation_rhs_polyTime N a.snd'.fst').prod (encAffineEquation_rhs_polyTime N a.snd'.snd'))
  have signed : ComputableInPolyTime (fun x : Point × Point => flip x.1 x.2) (encPair encPoint encPoint) encPoint :=
    ComputableInPolyTime.of_finite _
  let label := signed.comp (bits.prod (snd (encPair A encTable) encPoint))
  exact filterWithInput (test := fun (q : Axes × Table) w => q.2.contains (flip (signs q.1) w))
    (const (encOut := encTable) points) (contains q.snd' label)

attribute [local irreducible] outsidePorts reusePorts Encoding.compile translate readouts in
theorem render_poly :
    ComputableInPolyTime (fun q : (Names × Axes) × Table => render q.1.1 q.1.2 q.2) T Q := by
  let frame := fst H encTable
  let arg := fst T Y
  let v := snd T Y
  let t := arg.snd'
  let direct := Encoding.compile_poly.comp (v.prod (translate_poly.comp (arg.fst'.snd'.prod t)))
  let compiled := Encoding.compile_poly.comp (v.prod t)
  let summary := snd (encPair T Y) S
  let ties := readouts_poly.comp (((fst (encPair T Y) S).fst'.fst').prod (fst (encPair T Y) S).snd')
  let result := (listAppend' ties summary.fst').prod summary.snd'
  let recycled := optionMapWithInput (f := fun (q : ((Names × Axes) × Table) × Ports) s =>
    aliasSummary q.1.1.1 q.1.1.2 q.2 s) compiled result
  let general := bindPoly (body := fun (q : (Names × Axes) × Table) v =>
    (Encoding.compile v q.2).map (aliasSummary q.1.1 q.1.2 v)) (reuse_poly.comp frame.fst') recycled
  let both := optionElimWithInput (body := fun (q : (Names × Axes) × Table) v =>
    Encoding.compile v (translate q.1.2 q.2)) (outside_poly.comp frame) general direct
  exact both.of_enc_eq fun q => by
    dsimp only [Function.comp_apply,render]
    cases outsidePorts q.1.1 q.1.2 <;> rfl

private theorem clauseSubset_poly : ComputableInPolyTime WidthThreeProjection.subsumes (encPair R R) B := by
  let q := fst (encPair R R) L
  let lit := snd (encPair R R) L
  exact allWithInput (test := fun (q : Clause Nat × Clause Nat) l => q.2.contains l) (fst R R)
    (contains q.snd' lit)

attribute [local irreducible] WidthThreeProjection.subsumes in
theorem prune_poly :
    ComputableInPolyTime (fun q : CNF Nat × CNF Nat => prune q.1 q.2) (encPair F F) F := by
  let q := fst (encPair F F) R
  let row := snd (encPair F F) R
  let base := encPair (encPair F F) R
  let old := snd base R
  let test := clauseSubset_poly.comp (old.prod (row.comp (fst base R)))
  let subsumed := anyWithInput (test := fun (q : (CNF Nat × CNF Nat) × Clause Nat) c =>
    WidthThreeProjection.subsumes (c,q.2)) q.fst' test
  exact filterWithInput (test := fun (q : CNF Nat × CNF Nat) r =>
    !(q.1.any fun c => WidthThreeProjection.subsumes (c,r))) (snd F F) (bool_not.comp subsumed)

attribute [local irreducible] prune AffineRows.project TwoTerminal.outsideRows in
theorem replace_poly :
    ComputableInPolyTime (fun q : (State × Names) × State => replace q.1.1 q.1.2 q.2)
      (encPair C S) S := by
  let input := fst C S
  let summary := snd C S
  let after := AffineRows.project_poly.comp (input.fst'.fst'.prod input.snd')
  let outside := TwoTerminal.outsideRows_poly.comp (input.fst'.snd'.prod input.snd')
  let fresh := prune_poly.comp (outside.prod summary.snd')
  exact (listAppend' after summary.fst').prod (listAppend' outside fresh)

private theorem shrink_poly :
    ComputableInPolyTime (fun s : State × State => TwoBitContraction.shrink s.1 s.2) (encPair S S) Q := by
  let next := snd S S
  let count := length_list R
  let test := unary_lt' (count.comp next.snd') (count.comp (fst S S).snd')
  exact (test.ite ((optionSome S).comp next) (const none)).of_enc_eq (fun p => by
    simp only [TwoBitContraction.shrink,Function.comp_apply]
    by_cases h : p.2.2.length < p.1.2.length <;> simp [h])

attribute [local irreducible] render replace TwoBitContraction.shrink in
private theorem finish_poly :
    ComputableInPolyTime (fun a : ((State × Names) × Axes) × Table => finish a.1.1.1 a.1.1.2 a.1.2 a.2)
      D Q := by
  let k := fst J encTable
  let scope := k.fst'.snd'.prod k.snd'
  let arm := render_poly.comp (scope.prod (snd J encTable))
  let arg := fst D S
  let source := arg.fst'.fst'
  let next := replace_poly.comp (source.prod (snd D S))
  exact bindPoly (body := fun (a : ((State × Names) × Axes) × Table) summary =>
    TwoBitContraction.shrink a.1.1.1 (replace a.1.1.1 a.1.1.2 summary)) arm
      (shrink_poly.comp (source.fst'.prod next))

attribute [local irreducible] replies finish Encoding.admitted Encoding.complete in
private theorem atAxes_poly (cap : Nat) :
    ComputableInPolyTime (fun a : (State × Names) × Axes => atAxes cap a.1.1 a.1.2 a.2) J Q := by
  let f := fst J ReportList
  let r := snd J ReportList
  let test := Encoding.complete_poly.comp r
  let done := finish_poly.comp (f.prod (Encoding.admitted_poly.comp r))
  exact (test.ite done (const (encOut := Q) none)).comp (id'.prod (replies_poly cap))

attribute [local irreducible] axes atAxes TwoTerminal.localRows in
theorem offer_poly (cap : Nat) :
    ComputableInPolyTime (fun a : State × Names => offer cap a.1 a.2) C Q := by
  let s := fst S K
  let g := snd S K
  let absent := (listIsEmpty' R).comp (TwoTerminal.localRows_poly.comp (s.snd'.prod g))
  let trial := bindPoly (body := fun (a : State × Names) p => atAxes cap a.1 a.2 p)
    (axes_poly.comp (s.fst'.prod g)) (atAxes_poly cap)
  exact absent.ite (const none) trial

attribute [local irreducible] offer Marginal.layout in
theorem pick_poly (cap : Nat) : ComputableInPolyTime (pick cap) S Q :=
  findSome_poly Marginal.layout_poly (offer_poly cap)

attribute [local irreducible] BranchClosure.solveResidual BranchClosure.run pick in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O :=
  (BranchClosure.solveResidual_poly cap).comp
    ((optionGetDWithInput (pick_poly cap) (id' (encIn := S))).comp (BranchClosure.run_poly cap).fst')

attribute [local irreducible] solveResidual Orientation.reduced in
private theorem branch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch cap p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) O :=
  (solveResidual_poly cap).comp Orientation.reduced_poly

attribute [local irreducible] branch Orientation.recognized Orientation.merge in
private theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  have merge : ComputableInPolyTime Orientation.merge (encPair O O) O := ComputableInPolyTime.of_finite _
  have header : ComputableInPolyTime Boundary.header S U :=
    unary_div' (unary_sub' ((length_list R).comp (snd G F)) (const 2)) (const 3)
  let n := fst U G
  let rows := snd U G
  let scan (t : Bool) := (branch_poly cap).comp ((n.prod (const (encOut := B) t)).prod rows)
  exact Orientation.recognized_poly.ite ((merge.comp ((scan false).prod (scan true))).comp
    (header.prod (fst G F))) (const none)

attribute [local irreducible] attempt BranchClosure.tryCNF TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly cap).comp TwoEdgePaths.image_poly)
    (BranchClosure.tryCNF_poly cap)

#print axioms axes_poly
#print axioms replies_poly
#print axioms render_poly
#print axioms prune_poly
#print axioms offer_poly
#print axioms pick_poly
#print axioms solveResidual_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ThreeBitBranch
