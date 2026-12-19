import ResidualCyclicWindowAffineExteriorGateSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ExteriorGate

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open TwoTerminal (Names)
open ThreeBitBranch (Axes)
open TernaryMixedRelation (Point Table points indices toggle encCoordinate encPoint encTable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2900000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encList N
private abbrev F := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev A := encPair AffineRows.encEqn (encPair AffineRows.encEqn AffineRows.encEqn)
private abbrev O := encOption B
private abbrev AnswerEnc := encOption O
private abbrev Q := encOption S
private abbrev C := encPair S K
private abbrev H := encPair K A
private abbrev J := encPair C A
private abbrev T := encTable
private abbrev TT := encPair T T
private abbrev D := encPair J T
private abbrev E := encPair H T
private abbrev Cell := encPair encPoint AnswerEnc
private abbrev ReportList := encList Cell
private abbrev V := encPair TernaryMixedRelation.Lift.encNaming B

private theorem bindPoly {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}
    {value : α → Option β} {body : α → β → Option γ}
    (read : ComputableInPolyTime value ea (encOption eb))
    (run : ComputableInPolyTime (fun p : α × β => body p.1 p.2) (encPair ea eb) (encOption ec)) :
    ComputableInPolyTime (fun a => (value a).bind (body a)) ea (encOption ec) :=
  (optionElimWithInput read (const none) run).of_enc_eq (fun a => by cases value a <;> rfl)

private theorem unitEquations_poly : ComputableInPolyTime unitEquations F G := by
  have once : ComputableInPolyTime (fun l : Literal Nat => (⟨[l.1],l.2⟩ : AffineRows.Eqn)) L AffineRows.encEqn :=
    encAffineEquation_mk_polyTime N (cons' (fst N B) (const (encOut := K) [])) (snd N B)
  exact (map once).comp ChainMatching.Layout.units_poly

attribute [local irreducible] Marginal.projectTo unitEquations TwoTerminal.localRows TwoTerminal.outsideRows in
theorem prepare_poly : ComputableInPolyTime (fun q : State × Names => prepare q.1 q.2) C S := by
  let s := fst S K
  let g := snd S K
  let scope := s.snd'.prod g
  let units := unitEquations_poly.comp (TwoTerminal.outsideRows_poly.comp scope)
  let equations := listAppend' s.fst' units
  exact (Marginal.projectTo_poly.comp (equations.prod g)).prod
    (TwoTerminal.localRows_poly.comp scope)

attribute [local irreducible] XORSAT.solve Component.solvePieces in
theorem trial_poly (cap : Nat) : ComputableInPolyTime (trial cap) S AnswerEnc := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst G F)
  exact live.ite ((optionSome O).comp (Component.solvePieces_poly cap)) (const (encOut := AnswerEnc) none)

attribute [local irreducible] prepare trial ThreeBitBranch.pins in
theorem report_poly (cap : Nat) :
    ComputableInPolyTime (fun q : (State × Names) × Axes => report cap q.1.1 q.1.2 q.2) J ReportList := by
  let frame := fst C A
  let prepared := (prepare_poly.comp frame).prod (frame.snd'.prod (snd C A))
  let context := encPair S H
  let localInput := fst context encPoint
  let word := snd context encPoint
  let b := localInput.fst'
  let equations := ThreeBitBranch.pins_poly.comp (localInput.snd'.prod word)
  let check := (trial_poly cap).comp ((listAppend' b.fst' equations).prod b.snd')
  exact (mapWithInput (f := fun (q : State × (Names × Axes)) w =>
    (w,trial cap (ThreeBitBranch.query q.1 q.2.1 q.2.2 w)))
    (const (encOut := T) points) (word.prod check)).comp prepared

private theorem complete_poly : ComputableInPolyTime complete ReportList B := by
  have ready_poly : ComputableInPolyTime ready AnswerEnc B := ComputableInPolyTime.of_finite _
  have test : ComputableInPolyTime (fun p : Reports × (Point × Answer) => ready p.2.2)
      (encPair ReportList Cell) B := ready_poly.comp (snd ReportList Cell).snd'
  exact allWithInput (test := fun (_ : Reports) (r : Point × Answer) => ready r.2) (id' (encIn := ReportList)) test

private theorem cells_poly (b : Bool) :
    ComputableInPolyTime (fun rs => cells rs b) ReportList T := by
  let selected := filterWithInput (test := fun (_ : Reports) p => p.2 == some (some b))
    (id' (encIn := ReportList)) (beq (snd ReportList Cell).snd' (const (encOut := AnswerEnc) (some (some b))))
  exact (map (fst encPoint AnswerEnc)).comp selected

attribute [local irreducible] toggle in
theorem binaryHull_poly : ComputableInPolyTime binaryHull T T := by
  let arg := encPair T encPoint
  let q := fst arg encCoordinate
  let i := snd arg encCoordinate
  let next := TernaryMixedRelation.toggle_poly.comp (q.snd'.prod i)
  let each := allWithInput (test := fun (p : Table × Point) k => p.1.contains (toggle p.2 k))
    (const (encOut := encList encCoordinate) indices) (contains q.fst' next)
  let own := contains (fst T encPoint) (snd T encPoint)
  exact filterWithInput (test := fun (yes : Table) w => yes.contains w || indices.all (fun i => yes.contains (toggle w i)))
    (const (encOut := T) points) (bool_or' own each)

attribute [local irreducible] binaryHull in
theorem completion_poly : ComputableInPolyTime (fun p : Table × Table => completion p.1 p.2) TT T := by
  let frame := encPair TT T
  let prep := id'.prod (binaryHull_poly.comp (fst T T))
  let yes := (fst TT T).fst'
  let no := (fst TT T).snd'
  let hull := snd TT T
  let appears := anyWithInput (test := fun (q : (Table × Table) × Table) p => q.2.contains p) no
    (contains (fst frame encPoint).snd' (snd frame encPoint))
  exact (((listIsEmpty' encPoint).comp no).ite (const (encOut := T) points)
    (appears.ite yes hull)).comp prep

private theorem table_poly : ComputableInPolyTime table ReportList T :=
  completion_poly.comp ((cells_poly true).prod (cells_poly false))

attribute [local irreducible] ThreeBitBranch.render LiftedBranch.choose LiftedBranch.compiled in
private theorem render_poly :
    ComputableInPolyTime (fun q : (Names × Axes) × Table => render q.1.1 q.1.2 q.2) E Q := by
  let chosen := LiftedBranch.choose_poly.comp (fst H T)
  let lifted := optionMapWithInput (f := fun (q : (Names × Axes) × Table) k =>
    LiftedBranch.compiled q.1.1 q.1.2 q.2 k) chosen LiftedBranch.compiled_poly
  let first := ThreeBitBranch.render_poly
  let out := optionElimWithInput (body := fun (_ : (Names × Axes) × Table) (s : State) => some s)
    first lifted ((optionSome S).comp (snd E S))
  let decideRender := ((listIsEmpty' encPoint).comp (snd H T)).ite
    (const (encOut := Q) (some ([⟨[],true⟩],[]))) out
  exact decideRender.of_enc_eq fun q => by
    dsimp only [Function.comp_apply,render]
    cases ThreeBitBranch.render q.1.1 q.1.2 q.2 <;> rfl

attribute [local irreducible] render ThreeBitBranch.replace BranchClosure.normalized BranchClosure.names LiftedBranch.accept in
private theorem finish_poly :
    ComputableInPolyTime (fun a : ((State × Names) × Axes) × Table => finish a.1.1.1 a.1.1.2 a.1.2 a.2) D Q := by
  let frame := fst J T
  let area := frame.fst'.snd'.prod frame.snd'
  let select := render_poly.comp (area.prod (snd J T))
  let carry := fst D S
  let input := carry.fst'.fst'
  let raw := ThreeBitBranch.replace_poly.comp (input.prod (snd D S))
  let norm := BranchClosure.normalized_poly.comp ((BranchClosure.names_poly.comp raw).prod raw)
  exact bindPoly (body := fun (a : ((State × Names) × Axes) × Table) summary =>
    let raw := ThreeBitBranch.replace a.1.1.1 a.1.1.2 summary
    LiftedBranch.accept a.1.1.1 (BranchClosure.normalized (BranchClosure.names raw) raw)) select
    (LiftedBranch.accept_poly.comp (input.fst'.prod norm))

attribute [local irreducible] complete table report finish in
private theorem atAxes_poly (cap : Nat) :
    ComputableInPolyTime (fun a : (State × Names) × Axes => atAxes cap a.1.1 a.1.2 a.2) J Q := by
  let q := fst J ReportList
  let r := snd J ReportList
  let yes := finish_poly.comp (q.prod (table_poly.comp r))
  exact (((complete_poly.comp r).ite yes (const (encOut := Q) none))).comp (id'.prod (report_poly cap))

attribute [local irreducible] ThreeBitBranch.axes atAxes TwoTerminal.localRows in
theorem offer_poly (cap : Nat) :
    ComputableInPolyTime (fun a : State × Names => offer cap a.1 a.2) C Q := by
  let s := fst S K
  let g := snd S K
  let absent := (listIsEmpty' R).comp (TwoTerminal.localRows_poly.comp (s.snd'.prod g))
  let yes := bindPoly (body := fun (a : State × Names) p => atAxes cap a.1 a.2 p)
    (ThreeBitBranch.axes_poly.comp (s.fst'.prod g)) (atAxes_poly cap)
  exact absent.ite (const none) yes

attribute [local irreducible] offer Marginal.layout in
theorem pick_poly (cap : Nat) : ComputableInPolyTime (pick cap) S Q :=
  findSome_poly Marginal.layout_poly (offer_poly cap)

attribute [local irreducible] pick LiftedBranch.solveResidual in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O :=
  (LiftedBranch.solveResidual_poly cap).comp (optionGetDWithInput (pick_poly cap) id')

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

attribute [local irreducible] attempt LiftedBranch.tryCNF TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  BinaryTorsoPath.Mixed.orElse_poly ((attempt_poly cap).comp TwoEdgePaths.image_poly) (LiftedBranch.tryCNF_poly cap)

#print axioms prepare_poly
#print axioms trial_poly
#print axioms report_poly
#print axioms binaryHull_poly
#print axioms completion_poly
#print axioms offer_poly
#print axioms pick_poly
#print axioms solveResidual_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ExteriorGate
