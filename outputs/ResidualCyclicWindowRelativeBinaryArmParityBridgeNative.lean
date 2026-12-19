
import ResidualCyclicWindowRelativeBinaryArmParityBridgeSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 750000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev E := AffineRows.encEqn
private abbrev B := encBool
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev R := BatchBinary.encRow
private abbrev O := encOption B
private abbrev M := encPair B B
private abbrev ReplyEnc := encPair O O
private abbrev Probe := encPair S E
private abbrev Local := encPair Probe K
private abbrev Work := encPair (encPair E S) Ks
private abbrev Job := encPair (encPair U B) G

private theorem marks_poly : ComputableInPolyTime marks K F := by
  let v := id' (encIn := N)
  let no := v.prod (const (encOut := B) false)
  let yes := v.prod (const (encOut := B) true)
  have row : ComputableInPolyTime (fun v : Nat => [(v,false),(v,true)]) N R :=
    cons' no (cons' yes (const (encOut := R) []))
  exact map row

attribute [local irreducible] marks in
theorem without_poly : ComputableInPolyTime (fun p : State × Eqn => without p.1 p.2) Probe S := by
  let src := fst S E
  let eqn := snd S E
  let pair := fst Probe E
  let candidate := snd Probe E
  let notSame := bool_not.comp (candidate.decide_eq' pair.snd')
  have keep : ComputableInPolyTime
      (fun p : (State × Eqn) × Eqn => decide (p.2 ≠ p.1.2)) (encPair Probe E) B := by
    exact notSame.of_enc_eq (fun _ => by simp only [_root_.decide_not,Function.comp_apply])
  let rows := filterWithInput (test := fun (p : State × Eqn) e => decide (e ≠ p.2)) src.fst' keep
  let names := encAffineEquation_vars_polyTime N eqn
  unfold without
  exact rows.prod (listAppend' src.snd' (marks_poly.comp names))

private theorem mask_poly : ComputableInPolyTime (fun p : Eqn × Names => mask p.1 p.2)
    (encPair E K) K := by
  let p := encPair E K
  let vs := encAffineEquation_vars_polyTime N (fst E K)
  let bound := (fst p N).snd'
  let v := snd p N
  unfold mask
  exact filterWithInput (test := fun (p : Eqn × Names) v => p.2.contains v) vs (contains bound v)

private theorem ask_poly : ComputableInPolyTime (fun p : State × (Names × Bool) => ask p.1 p.2.1 p.2.2)
    (encPair S (encPair K B)) S := by
  let s := fst S (encPair K B)
  let v := snd S (encPair K B)
  let eqn := encAffineEquation_mk_polyTime N v.fst' v.snd'
  unfold ask
  exact (cons' eqn s.fst').prod s.snd'

attribute [local irreducible] ask Joint.packet mask Component.solvePieces in
theorem localReply_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (State × Eqn) × Names => localReply cap p.1.1 p.1.2 p.2)
      Local ReplyEnc := by
  let conf := fst Probe K
  let names := snd Probe K
  let state := Joint.packet_poly.comp (conf.fst'.prod names)
  let support := mask_poly.comp (conf.snd'.prod names)
  let call (b : Bool) := (Component.solvePieces_poly cap).comp
    (ask_poly.comp (state.prod (support.prod (const (encOut := B) b))))
  unfold localReply
  exact (call false).prod (call true)

private theorem convolve_poly : ComputableInPolyTime (fun p : Menu × Menu => convolve p.1 p.2)
    (encPair M M) M := ComputableInPolyTime.of_finite _

attribute [local irreducible] convolve in
theorem aggregate_poly : ComputableInPolyTime aggregate (encList M) M := by
  let encMenus := encList M
  let arg := fst (encPair encMenus M) M
  let next := snd (encPair encMenus M) M
  let step := convolve_poly.comp (arg.snd'.prod next)
  have bound : ∀ m : Menu, (M m).length ≤ 100 := by decide
  unfold aggregate
  refine foldlWithInput_of_bounded_growth (encA := M) (encL := encMenus) (encB := M)
    (list := id) (step := fun (_ : List Menu) p x => convolve p x)
    (growth := fun _ => 100) (const singletonZero)
    ⟨id',step,inferInstance,inferInstance⟩ ⟨PolyBounded.const 100,?_⟩
  intro _ p x _
  exact (bound (convolve p x)).trans (Nat.le_add_left _ _)

private theorem reads_poly : ComputableInPolyTime (fun p : Menu × Bool => reads p.1 p.2)
    (encPair M B) B := ComputableInPolyTime.of_finite _

private theorem lower_poly : ComputableInPolyTime lower ReplyEnc M := ComputableInPolyTime.of_finite _
private theorem upper_poly : ComputableInPolyTime upper ReplyEnc M := ComputableInPolyTime.of_finite _

attribute [local irreducible] reads aggregate lower upper in
theorem verdict_poly : ComputableInPolyTime (fun p : Bool × List Reply => verdict p.1 p.2)
    (encPair B (encList ReplyEnc)) O := by
  let reports := snd B (encList ReplyEnc)
  let want := fst B (encList ReplyEnc)
  let low := reads_poly.comp ((aggregate_poly.comp ((map lower_poly).comp reports)).prod want)
  let high := reads_poly.comp ((aggregate_poly.comp ((map upper_poly).comp reports)).prod want)
  unfold verdict
  exact low.ite (const (some true)) (high.ite (const none) (const (some false)))

attribute [local irreducible] Joint.nullary XORSAT.solve in
private theorem constant_poly : ComputableInPolyTime constantOK S B := by
  let q := Joint.nullary_poly
  unfold constantOK
  exact bool_and' (XORSAT.computableInPolyTime_solve.comp q.fst') ((listIsEmpty' R).comp q.snd')

attribute [local irreducible] mask in
private theorem count_poly : ComputableInPolyTime (fun p : Eqn × List Names => supportCount p.1 p.2)
    (encPair E Ks) U := by
  let arg := fst (encPair E Ks) K
  let g := snd (encPair E Ks) K
  let maskAt := mask_poly.comp (arg.fst'.prod g)
  let nonempty := bool_not.comp ((listIsEmpty' N).comp maskAt)
  let selected := filterWithInput (test := fun (p : Eqn × List Names) g => !(mask p.1 g).isEmpty)
    (snd E Ks) nonempty
  unfold supportCount
  exact (length_list K).comp selected

attribute [local irreducible] without Joint.groups supportCount constantOK verdict localReply in
theorem tryRow_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × Eqn => tryRow cap p.1 p.2) Probe O := by
  let q := without_poly
  let grouped := Joint.groups_poly.comp q
  let payload : ComputableInPolyTime (fun p : State × Eqn =>
      ((p.2,without p.1 p.2),Joint.groups (without p.1 p.2))) Probe Work :=
    ((snd S E).prod q).prod grouped
  let both := encPair E S
  let first := fst both Ks
  let gs := snd both Ks
  let enough := unary_le' (const (encOut := U) 2) (count_poly.comp (first.fst'.prod gs))
  let constant := constant_poly.comp first.snd'
  let base := fst Work K
  let choice := snd Work K
  let card := localReply_poly cap
  let test := card.comp ((base.fst'.snd'.prod base.fst'.fst').prod choice)
  let reports := mapWithInput (f := fun (p : (Eqn × State) × List Names) g => localReply cap p.1.2 p.1.1 g)
    gs test
  let rhs := encAffineEquation_rhs_polyTime N first.fst'
  let answer := verdict_poly.comp (rhs.prod reports)
  unfold tryRow
  let program := ((enough.ite (constant.ite answer (const (some false))) (const none)).comp payload)
  exact program.of_enc_eq (fun _ => by simp only [Function.comp_apply,decide_eq_true_eq])

private theorem shortRow_poly : ComputableInPolyTime shortRow E B := by
  let width := (length_list N).comp (encAffineEquation_vars_polyTime N (id' (encIn := E)))
  unfold shortRow
  exact unary_le' width (const 2)

private theorem rowOrder_poly : ComputableInPolyTime rowOrder G G := by
  unfold rowOrder
  exact listAppend' (filter shortRow_poly) (filter (bool_not.comp shortRow_poly))

attribute [local irreducible] tryRow Joint.normalized rowOrder in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O := by
  have scan : ComputableInPolyTime (fun s : State => (rowOrder s.1).findSome? (tryRow cap s)) S O :=
    findSome_poly (rowOrder_poly.comp (fst G F)) (tryRow_poly cap)
  unfold solveResidual
  exact scan.comp Joint.normalized_poly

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
  let askBranch (phase : Bool) := (branch_poly cap).comp ((n.prod (const (encOut := B) phase)).prod rows)
  let run := merge_poly.comp ((askBranch false).prod (askBranch true))
  let machine := recognized_poly.ite (run.comp (header_poly.prod (fst G F))) (const none)
  exact machine.of_enc_eq (fun s => by rw [attempt_eq_merge]; rfl)

attribute [local irreducible] attempt Component.solveMixed in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (Component.solveMixed_poly cap)

attribute [local irreducible] solveMixed TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp TwoEdgePaths.image_poly

#print axioms without_poly
#print axioms localReply_poly
#print axioms aggregate_poly
#print axioms verdict_poly
#print axioms tryRow_poly
#print axioms solveResidual_poly
#print axioms attempt_poly
#print axioms solveMixed_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
