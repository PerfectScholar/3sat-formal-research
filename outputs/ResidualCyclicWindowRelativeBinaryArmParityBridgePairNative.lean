
import ResidualCyclicWindowRelativeBinaryArmParityBridgePairSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Pair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 670000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev F := encCNF
private abbrev R := BatchBinary.encRow
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev A := encPair E E
private abbrev O := encOption B
private abbrev W := encPair B B
private abbrev M := encPair B (encPair B (encPair B B))
private abbrev T := encPair O (encPair O (encPair O O))
private abbrev Cut := encPair S G
private abbrev Chosen := encPair S A
private abbrev Piece := encPair Chosen K
private abbrev Work := encPair Chosen Ks
private abbrev Job := encPair (encPair U B) G

private theorem marks_poly : ComputableInPolyTime marks K F := by
  let v := id' (encIn := N)
  let no := v.prod (const (encOut := B) false)
  let yes := v.prod (const (encOut := B) true)
  exact map (cons' no (cons' yes (const (encOut := R) [])))

private theorem cutNames_poly : ComputableInPolyTime cutNames G K := by
  let one := encAffineEquation_vars_polyTime N (snd G E)
  unfold cutNames
  exact flatMapWithInput (f := fun (_ : Rows) e => e.vars) id' one

attribute [local irreducible] marks cutNames in
theorem strip_poly : ComputableInPolyTime (fun p : State × Rows => strip p.1 p.2) Cut S := by
  let q := fst S G
  let e := snd Cut E
  let requested := (fst Cut E).snd'
  let keep := bool_not.comp (contains requested e)
  let rest := filterWithInput (test := fun (p : State × Rows) e => !p.2.contains e) q.fst' keep
  let marks := marks_poly.comp (cutNames_poly.comp (snd S G))
  unfold strip
  exact rest.prod (listAppend' q.snd' marks)

theorem pack_poly : ComputableInPolyTime pack G (encOption A) := by
  let listEnc := encList E
  let count := length_list E
  let short := unary_le' count (const (encOut := U) 2)
  let first := headD (encA := E) (encL := listEnc) pad
  let next := listGetDWithInput (id' (encIn := listEnc)) (const (encOut := U) 1) pad
  let accepted := (optionSome A).comp (first.prod next)
  exact (short.ite accepted (const none)).of_enc_eq (fun es => by
    rcases es with _ | ⟨e,_ | ⟨f,_ | ⟨h,tail⟩⟩⟩ <;> rfl)

private theorem mask_poly : ComputableInPolyTime (fun p : Eqn × Names => mask p.1 p.2) (encPair E K) K := by
  let arg := encPair E K
  let vs := encAffineEquation_vars_polyTime N (fst E K)
  let ns := (fst arg N).snd'
  let v := snd arg N
  unfold mask
  exact filterWithInput (test := fun (p : Eqn × Names) v => p.2.contains v) vs (contains ns v)

private theorem ask_poly : ComputableInPolyTime
    (fun p : ((State × Axes) × Names) × Word => ask p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair Piece W) S := by
  let input := fst Piece W
  let bit := snd Piece W
  let scope := input.snd'
  let axes := input.fst'.snd'
  let q := input.fst'.fst'
  let left := mask_poly.comp (axes.fst'.prod scope)
  let right := mask_poly.comp (axes.snd'.prod scope)
  let le := encAffineEquation_mk_polyTime N left bit.fst'
  let re := encAffineEquation_mk_polyTime N right bit.snd'
  unfold ask
  exact (cons' le (cons' re q.fst')).prod q.snd'

attribute [local irreducible] ask Component.solvePieces Joint.packet in
theorem localReply_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (State × Axes) × Names => localReply cap p.1.1 p.1.2 p.2)
      Piece T := by
  let input := fst Chosen K
  let scope := snd Chosen K
  let packet := Joint.packet_poly.comp (input.fst'.prod scope)
  let request := (packet.prod input.snd').prod scope
  let query (w : Word) := ask_poly.comp (request.prod (const (encOut := W) w))
  let solve (w : Word) := (Component.solvePieces_poly cap).comp (query w)
  unfold localReply tabulate
  exact (solve (false,false)).prod ((solve (false,true)).prod
    ((solve (true,false)).prod (solve (true,true))))

private theorem convolution_poly : ComputableInPolyTime
    (fun p : Menu × Menu => convolve p.1 p.2) (encPair M M) M := ComputableInPolyTime.of_finite _

attribute [local irreducible] convolve in
theorem aggregate_poly : ComputableInPolyTime aggregate (encList M) M := by
  let encMenus := encList M
  let arg := fst (encPair encMenus M) M
  let next := snd (encPair encMenus M) M
  let step := convolution_poly.comp (arg.snd'.prod next)
  have bound : ∀ m : Menu, (M m).length ≤ 100 := by decide
  unfold aggregate
  refine foldlWithInput_of_bounded_growth (encA := M) (encL := encMenus) (encB := M)
    (list := id) (step := fun (_ : List Menu) p x => convolve p x)
    (growth := fun _ => 100) (const init)
    ⟨id',step,inferInstance,inferInstance⟩ ⟨PolyBounded.const 100,?_⟩
  intro _ p x _
  exact (bound (convolve p x)).trans (Nat.le_add_left _ _)

private theorem read_poly : ComputableInPolyTime (fun p : Menu × Word => read p.1 p.2)
    (encPair M W) B := ComputableInPolyTime.of_finite _

private theorem lower_poly : ComputableInPolyTime lower T M := ComputableInPolyTime.of_finite _
private theorem upper_poly : ComputableInPolyTime upper T M := ComputableInPolyTime.of_finite _

attribute [local irreducible] read lower upper aggregate in
theorem verdict_poly : ComputableInPolyTime (fun p : Word × List Replies => verdict p.1 p.2)
    (encPair W (encList T)) O := by
  let aim := fst W (encList T)
  let rs := snd W (encList T)
  let low := read_poly.comp ((aggregate_poly.comp ((map lower_poly).comp rs)).prod aim)
  let high := read_poly.comp ((aggregate_poly.comp ((map upper_poly).comp rs)).prod aim)
  unfold verdict
  exact low.ite (const (some true)) (high.ite (const none) (const (some false)))

attribute [local irreducible] Joint.nullary XORSAT.solve in
private theorem constant_poly : ComputableInPolyTime constantOK S B := by
  let q := Joint.nullary_poly
  unfold constantOK
  exact bool_and' (XORSAT.computableInPolyTime_solve.comp q.fst') ((listIsEmpty' R).comp q.snd')

attribute [local irreducible] mask in
private theorem touches_poly : ComputableInPolyTime (fun p : Axes × Names => touches p.1 p.2)
    (encPair A K) B := by
  let p := fst A K
  let g := snd A K
  let left := mask_poly.comp (p.fst'.prod g)
  let right := mask_poly.comp (p.snd'.prod g)
  let nonempty := bool_not.comp (listIsEmpty' N)
  unfold touches
  exact bool_or' (nonempty.comp left) (nonempty.comp right)

attribute [local irreducible] touches in
private theorem count_poly : ComputableInPolyTime (fun p : Axes × List Names => supportCount p.1 p.2)
    (encPair A Ks) U := by
  let g := snd (encPair A Ks) K
  let first := (fst (encPair A Ks) K).fst'
  let test := touches_poly.comp (first.prod g)
  have filtered := filterWithInput (test := fun (p : Axes × List Names) g => touches p.1 g) (snd A Ks) test
  unfold supportCount
  exact (length_list K).comp filtered

attribute [local irreducible] Joint.groups supportCount constantOK localReply verdict in
theorem runAxes_poly (cap : Nat) : ComputableInPolyTime (fun p : State × Axes => runAxes cap p.1 p.2)
    Chosen O := by
  let base := fst Chosen Ks
  let gs := snd Chosen Ks
  let enough := unary_le' (const (encOut := U) 2) (count_poly.comp (base.snd'.prod gs))
  let constant := constant_poly.comp base.fst'
  let inScope := fst Work K
  let g := snd Work K
  let inp := inScope.fst'.prod g
  have replies := mapWithInput (f := fun (p : (State × Axes) × List Names) g => localReply cap p.1.1 p.1.2 g)
    gs ((localReply_poly cap).comp inp)
  let axes := base.snd'
  let aim := (encAffineEquation_rhs_polyTime N axes.fst').prod
    (encAffineEquation_rhs_polyTime N axes.snd')
  let result := verdict_poly.comp (aim.prod replies)
  let data := id'.prod (Joint.groups_poly.comp (fst S A))
  let machine := (enough.ite (constant.ite result (const (some false))) (const none)).comp data
  unfold runAxes
  exact machine.of_enc_eq (fun _ => by simp only [Function.comp_apply,decide_eq_true_eq,target])

attribute [local irreducible] strip pack AffineRelativeBasis.select runAxes in
theorem tryRows_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × Rows => tryRows cap p.1 p.2) Cut O := by
  let prepared := strip_poly.prod (snd S G)
  let basis := AffineRelativeBasis.select_poly.comp ((fst S G).fst'.prod (snd S G))
  let choices := pack_poly.comp basis
  let args := fst (encPair S G) A
  let own := snd (encPair S G) A
  let run := (runAxes_poly cap).comp (args.fst'.prod own)
  let execute := optionElimWithInput (body := fun (p : State × Rows) axes => runAxes cap p.1 axes)
    choices (const (encOut := O) none) run
  unfold tryRows Pair.basis
  exact (execute.comp prepared).of_enc_eq (fun p => by
    dsimp only [Function.comp_apply]
    cases pack (AffineRelativeBasis.select (strip p.1 p.2).1 p.2) <;> rfl)

private theorem candidates_poly : ComputableInPolyTime candidates G (encList G) := by
  let V := encPair E U
  let q := fst G V
  let x := snd G V
  let tail := listDropWithInput q (unary_add' x.snd' (const 1))
  let left := (fst (encPair G V) E).snd'.fst'
  let right := snd (encPair G V) E
  let row := cons' left (cons' right (const (encOut := G) []))
  let each := mapWithInput (f := fun (p : Rows × (Eqn × Nat)) e => [p.2.1,e]) tail row
  unfold candidates
  exact flatMapWithInput (f := fun (g : Rows) (e,i) => (g.drop (i+1)).map (fun f => [e,f])) (zipIdx E) each

private theorem rowOrder_poly : ComputableInPolyTime rowOrder G G := by
  let vars := encAffineEquation_vars_polyTime N (id' (encIn := E))
  let width := (length_list N).comp vars
  have short : ComputableInPolyTime shortRow E B := unary_le' width (const 2)
  unfold rowOrder
  exact listAppend' (filter short) (filter (bool_not.comp short))

attribute [local irreducible] Joint.normalized AffineRelativeBasis.select in
private theorem sparse_poly : ComputableInPolyTime sparse S S := by
  let chosen := AffineRelativeBasis.select_poly.comp
    ((const (encOut := G) []).prod (fst G F))
  exact (chosen.prod (snd G F)).comp Joint.normalized_poly

attribute [local irreducible] sparse candidates rowOrder tryRows in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O := by
  let proposals := candidates_poly.comp (rowOrder_poly.comp (fst G F))
  have scan : ComputableInPolyTime
      (fun s : State => (candidates (rowOrder s.1)).findSome? (tryRows cap s)) S O :=
    findSome_poly proposals (tryRows_poly cap)
  unfold solveResidual
  exact scan.comp sparse_poly

attribute [local irreducible] solveResidual reduced in
theorem branch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch cap p.1.1 p.1.2 p.2) Job O := by
  unfold branch
  exact (solveResidual_poly cap).comp Orientation.reduced_poly

private theorem header_poly : ComputableInPolyTime Boundary.header S U :=
  unary_div' (unary_sub' ((length_list R).comp (snd G F)) (const 2)) (const 3)

private theorem merge_poly : ComputableInPolyTime merge (encPair O O) O := ComputableInPolyTime.of_finite _

attribute [local irreducible] recognized Boundary.header branch merge in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  let n := fst U G
  let rows := snd U G
  let scan (phase : Bool) := (branch_poly cap).comp ((n.prod (const (encOut := B) phase)).prod rows)
  let run := merge_poly.comp ((scan false).prod (scan true))
  let machine := recognized_poly.ite (run.comp (header_poly.prod (fst G F))) (const none)
  exact machine.of_enc_eq (fun s => by rw [attempt_eq_merge]; rfl)

attribute [local irreducible] Bridge.attempt attempt Component.solveMixed in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (Bridge.attempt_poly cap)
    (BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (Component.solveMixed_poly cap))

attribute [local irreducible] solveMixed TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp TwoEdgePaths.image_poly

#print axioms strip_poly
#print axioms pack_poly
#print axioms localReply_poly
#print axioms aggregate_poly
#print axioms verdict_poly
#print axioms runAxes_poly
#print axioms tryRows_poly
#print axioms sparse_poly
#print axioms solveResidual_poly
#print axioms attempt_poly
#print axioms solveMixed_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Pair
