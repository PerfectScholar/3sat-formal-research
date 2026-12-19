import ResidualCyclicWindowAffineTwoBitContractionSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.TwoBitContraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open TwoTerminal (Names)
open Pair (Axes Word)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encList N
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev R := BatchBinary.encRow
private abbrev S := encPair G F
private abbrev A := encPair E E
private abbrev W := encPair B B
private abbrev T := encPair B (encPair B (encPair B B))
private abbrev O := encOption B
private abbrev V := encPair O (encPair O (encPair O O))
private abbrev Y := encPair N N
private abbrev Q := encOption S
private abbrev C := encPair S K
private abbrev J := encPair C A
private abbrev L := encPair J T
private abbrev D := encPair L Y
private abbrev RF := encPair (encList B) B
private abbrev CF := encList W

private theorem bindPoly {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}
    {value : α → Option β} {body : α → β → Option γ}
    (read : ComputableInPolyTime value ea (encOption eb))
    (run : ComputableInPolyTime (fun p : α × β => body p.1 p.2) (encPair ea eb) (encOption ec)) :
    ComputableInPolyTime (fun a => (value a).bind (body a)) ea (encOption ec) :=
  (optionElimWithInput read (const none) run).of_enc_eq (fun a => by cases value a <;> rfl)

private theorem name_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Bool => name p.1 p.2)
    (encPair Y B) N :=
  (snd Y B).ite (fst Y B).snd' (fst Y B).fst'

private theorem row_poly : ComputableInPolyTime (fun p : (Nat × Nat) × RowForm => row p.1 p.2)
    (encPair Y RF) E := by
  let q := encPair Y RF
  let vals := mapWithInput (f := fun (p : (Nat × Nat) × RowForm) b => name p.1 b) (snd Y RF).fst'
    (name_poly.comp ((fst q B).fst'.prod (snd q B)))
  exact encAffineEquation_mk_polyTime N vals (snd Y RF).snd'

private theorem clause_poly : ComputableInPolyTime (fun p : (Nat × Nat) × ClauseForm => clause p.1 p.2)
    (encPair Y CF) R := by
  let cb := snd (encPair Y CF) W
  let names := name_poly.comp ((fst (encPair Y CF) W).fst'.prod cb.fst')
  exact mapWithInput (f := fun (p : (Nat × Nat) × ClauseForm) (b : Bool × Bool) => (name p.1 b.1,b.2))
    (snd Y CF) (names.prod cb.snd')

theorem menu_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Table => menu p.1 p.2)
    (encPair Y T) S := by
  have form : ComputableInPolyTime template T (encPair (encList RF) (encList CF)) :=
    ComputableInPolyTime.of_finite _
  let chosen := form.comp (snd Y T)
  let rowJob := (fst (encPair Y T) RF).fst'.prod (snd (encPair Y T) RF)
  let clauseJob := (fst (encPair Y T) CF).fst'.prod (snd (encPair Y T) CF)
  exact (mapWithInput (f := fun (p : (Nat × Nat) × Table) r => row p.1 r)
    chosen.fst' (row_poly.comp rowJob)).prod
    (mapWithInput (f := fun (p : (Nat × Nat) × Table) c => clause p.1 c)
      chosen.snd' (clause_poly.comp clauseJob))

theorem rim_poly : ComputableInPolyTime (fun p : Names × Eqn => rim p.1 p.2) (encPair K E) K := by
  let frame := encPair K E
  let vars := encAffineEquation_vars_polyTime N (snd K E)
  let has := contains (fst frame N).fst' (snd frame N)
  exact filterWithInput (test := fun (p : Names × Eqn) v => !p.1.contains v) vars (bool_not.comp has)

private theorem readout_poly :
    ComputableInPolyTime (fun p : (Names × Eqn) × Nat => readout p.1.1 p.1.2 p.2)
      (encPair (encPair K E) N) E := by
  let arg := fst (encPair K E) N
  let bit := encAffineEquation_rhs_polyTime N arg.snd'
  exact encAffineEquation_mk_polyTime N (cons' (snd (encPair K E) N) (rim_poly.comp arg)) bit

private theorem localBase_poly :
    ComputableInPolyTime (fun p : State × Names => localBase p.1 p.2) C S := by
  let s := fst S K
  let g := snd S K
  exact (Marginal.projectTo_poly.comp (s.fst'.prod g)).prod
    (TwoTerminal.localRows_poly.comp (s.snd'.prod g))

attribute [local irreducible] localBase CutStream.pins Component.solvePieces in
theorem replies_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (State × Names) × Axes => replies cap p.1.1 p.1.2 p.2) J V := by
  let a := fst C A
  let prep := (localBase_poly.comp a).prod (a.snd'.prod (snd C A))
  let base := fst S (encPair K A)
  let scope := snd S (encPair K A)
  let ask (w : Word) := CutStream.pins_poly.comp (scope.prod (const (encOut := W) w))
  let solve (w : Word) := (Component.solvePieces_poly cap).comp ((listAppend' base.fst' (ask w)).prod base.snd')
  let table := (solve (false,false)).prod ((solve (false,true)).prod ((solve (true,false)).prod (solve (true,true))))
  exact table.comp prep

private theorem readoutPair_poly :
    ComputableInPolyTime (fun p : ((State × Names) × Axes) × Table => exteriorPair p.1.1.2 p.1.2)
      L (encOption Y) := by
  let arg := fst J T
  let g := arg.fst'.snd'
  let ax := arg.snd'
  let left := rim_poly.comp (g.prod ax.fst')
  let right := rim_poly.comp (g.prod ax.snd')
  let single {f} (q : ComputableInPolyTime f L K) := decide_eq' ((length_list N).comp q) (const 1)
  let make {f} (q : ComputableInPolyTime f L K) := (headD (encA := N) (encL := K) 0).comp q
  let out := (bool_and' (single left) (single right)).ite
    ((optionSome Y).comp ((make left).prod (make right))) (const none)
  have singletons (l r : Names) :
      (match l,r with | [x],[y] => some (x,y) | _,_ => none) =
      (if decide (l.length = 1) && decide (r.length = 1) then some (l.headD 0,r.headD 0) else none) := by
    rcases l with _ | ⟨x,_ | ⟨x',xs⟩⟩ <;> rcases r with _ | ⟨y,_ | ⟨y',ys⟩⟩ <;> rfl
  exact out.of_enc_eq (fun a => congrArg (encOption Y)
    (singletons (rim a.1.1.2 a.1.2.1) (rim a.1.1.2 a.1.2.2)))

theorem reuse_poly : ComputableInPolyTime reuse K (encOption Y) := by
  let x := headD (encA := N) (encL := K) 0
  let y := x.comp (tail (encA := N) (encL := K))
  let guard := bool_and' (unary_le' (const 2) (length_list N)) (bool_not.comp (beq x y))
  exact guard.ite ((optionSome Y).comp (x.prod y)) (const none)

attribute [local irreducible] AffineRows.project in
private theorem project_input_poly :
    ComputableInPolyTime (fun p : (((State × Names) × Axes) × Table) × (Nat × Nat) =>
      AffineRows.project p.1.1.1.1.1 p.1.1.1.2) D G := by
  let src := (fst L Y).fst'.fst'
  exact AffineRows.project_poly.comp (src.fst'.fst'.prod src.snd')

private theorem outside_input_poly :
    ComputableInPolyTime (fun p : (((State × Names) × Axes) × Table) × (Nat × Nat) =>
      TwoTerminal.outsideRows p.1.1.1.1.2 p.1.1.1.2) D F := by
  let src := (fst L Y).fst'.fst'
  exact TwoTerminal.outsideRows_poly.comp (src.fst'.snd'.prod src.snd')

attribute [local irreducible] AffineRows.project menu readout TwoTerminal.outsideRows in
private theorem contract_poly :
    ComputableInPolyTime (fun p : (((State × Names) × Axes) × Table) × (Nat × Nat) =>
      contract p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2 p.1.2) D S := by
  let frame := fst L Y
  let g := frame.fst'.fst'.snd'
  let ax := frame.fst'.snd'
  let y := snd L Y
  let left := readout_poly.comp ((g.prod ax.fst').prod y.fst')
  let right := readout_poly.comp ((g.prod ax.snd').prod y.snd')
  let out := cons' left (cons' right (const (encOut := G) []))
  let m := menu_poly.comp (y.prod frame.snd')
  exact (listAppend' (listAppend' project_input_poly out) m.fst').prod
    (listAppend' outside_input_poly m.snd')

attribute [local irreducible] AffineRows.project menu TwoTerminal.outsideRows shift in
private theorem contractDirect_poly :
    ComputableInPolyTime (fun p : (((State × Names) × Axes) × Table) × (Nat × Nat) =>
      contractDirect p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2 p.1.2) D S := by
  let frame := fst L Y
  let ax := frame.fst'.snd'
  let rhs := (encAffineEquation_rhs_polyTime N ax.fst').prod (encAffineEquation_rhs_polyTime N ax.snd')
  have flip : ComputableInPolyTime (fun p : Word × Table => shift p.1 p.2) (encPair W T) T :=
    ComputableInPolyTime.of_finite _
  let m := menu_poly.comp ((snd L Y).prod (flip.comp (rhs.prod frame.snd')))
  exact (listAppend' project_input_poly m.fst').prod (listAppend' outside_input_poly m.snd')

attribute [local irreducible] contract contractDirect exteriorPair reuse in
theorem render_poly :
    ComputableInPolyTime (fun p : ((State × Names) × Axes) × Table =>
      render p.1.1.1 p.1.1.2 p.1.2 p.2) L Q := by
  let scope := (fst J T).fst'.snd'
  let taken := (reuse_poly.comp scope)
  let renamed := optionMapWithInput (f := fun (p : ((State × Names) × Axes) × Table) xy =>
    contract p.1.1.1 p.1.1.2 p.1.2 xy p.2) taken contract_poly
  let direct := (optionSome S).comp contractDirect_poly
  let out := optionElimWithInput (body := fun (p : ((State × Names) × Axes) × Table) xy =>
    some (contractDirect p.1.1.1 p.1.1.2 p.1.2 xy p.2))
    readoutPair_poly renamed direct
  exact out.of_enc_eq (fun a => by
    dsimp only [render,Function.comp_apply]
    cases exteriorPair a.1.1.2 a.1.2 <;> rfl)

private theorem shrink_poly : ComputableInPolyTime (fun p : State × State => shrink p.1 p.2)
    (encPair S S) Q := by
  let next := snd S S
  let count := length_list R
  let test := unary_lt' (count.comp next.snd') (count.comp (fst S S).snd')
  exact (test.ite ((optionSome S).comp next) (const none)).of_enc_eq (fun p => by
    simp only [shrink,Function.comp_apply]
    by_cases h : p.2.2.length < p.1.2.length <;> simp [h])

attribute [local irreducible] CutStream.axes complete replies render shrink in
theorem offer_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × Names => offer cap p.1 p.2) C Q := by
  let s := (fst J T).fst'.fst'
  let pass := bindPoly (body := fun (p : ((State × Names) × Axes) × Table) out => shrink p.1.1.1 out)
    render_poly (shrink_poly.comp ((s.comp (fst L S)).prod (snd L S)))
  have fully : ComputableInPolyTime complete V (encOption T) := ComputableInPolyTime.of_finite _
  let atAxis := bindPoly (body := fun (p : (State × Names) × Axes) t => finish p.1.1 p.1.2 p.2 t)
    (fully.comp (replies_poly cap)) pass
  exact bindPoly (body := fun (p : State × Names) axes => atAxes cap p.1 p.2 axes)
    (CutStream.axes_poly.comp ((fst S K).fst'.prod (snd S K))) atAxis

attribute [local irreducible] offer Marginal.layout in
theorem pick_poly (cap : Nat) : ComputableInPolyTime (pick cap) S Q :=
  findSome_poly Marginal.layout_poly (offer_poly cap)

attribute [local irreducible] LeafContraction.close LeafContraction.solveResidual pick in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O := by
  let reduced := optionGetDWithInput (pick_poly cap) (id' (encIn := S))
  exact (LeafContraction.solveResidual_poly cap).comp
    (reduced.comp (LeafContraction.close_poly cap).fst')

attribute [local irreducible] solveResidual Orientation.reduced in
private theorem branch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch cap p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) O :=
  (solveResidual_poly cap).comp Orientation.reduced_poly

attribute [local irreducible] branch Orientation.recognized Orientation.merge in
private theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  have merge : ComputableInPolyTime Orientation.merge (encPair O O) O :=
    ComputableInPolyTime.of_finite _
  have header : ComputableInPolyTime Boundary.header S U :=
    unary_div' (unary_sub' ((length_list R).comp (snd G F)) (const 2)) (const 3)
  let n := fst U G
  let rows := snd U G
  let scan (t : Bool) := (branch_poly cap).comp ((n.prod (const (encOut := B) t)).prod rows)
  exact Orientation.recognized_poly.ite ((merge.comp ((scan false).prod (scan true))).comp
    (header.prod (fst G F))) (const none)

attribute [local irreducible] attempt LeafContraction.solveMixed TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (LeafContraction.solveMixed_poly cap)).comp
    TwoEdgePaths.image_poly

#print axioms menu_poly
#print axioms rim_poly
#print axioms replies_poly
#print axioms render_poly
#print axioms offer_poly
#print axioms pick_poly
#print axioms solveResidual_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.TwoBitContraction
