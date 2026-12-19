import ModThreeMixedExclusiveChoice
import ModThreeMixedPairFeedbackNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.ExclusiveChoice

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryFrameMonomials.SharedProjection (clauseCheck_poly)
open CoordinateMasks (coordinateTable_poly)
open Signatures (Trace encTrace prepare_poly)
open PinSummary.ExteriorScope
open Relative.Feedback (State setup)
open Relative.Feedback (State setup)

set_option maxHeartbeats 1700000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev E := encElem
private abbrev Rs := encRow
private abbrev S := encSystem
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList N
private abbrev D := encList V
private abbrev A := GuardImplicationTable.encOracle
private abbrev T := encPair C C
private abbrev Base := encPair U S
private abbrev GroupCode := encPair Base (encPair A C)
private abbrev FinishCode := encPair U (encPair S T)
private abbrev InputCode := encPair U (encPair S C)
private abbrev TraceCode := encPair U (encPair encTrace C)
private abbrev O := encOption B

private theorem exclude_pair_poly : ComputableInPolyTime (fun p : Nat × Nat => ([(p.1,false),(p.2,false)] : Clause Nat))
    (encPair N N) R := by
  let left := (fst N N).prod (const (encOut := B) false)
  let right := (snd N N).prod (const (encOut := B) false)
  exact cons' left (cons' right (const []))

theorem check_poly : ComputableInPolyTime (fun p : Oracle × Scope => check p.1 p.2) (encPair A V) B := by
  let q := encPair A V
  let outer := encPair q N
  let ctx := fst outer N
  let j := snd outer N
  let i := ctx.snd'
  let clause := exclude_pair_poly.comp (i.prod j)
  let query := clauseCheck_poly.comp (ctx.fst'.fst'.prod clause)
  have each : ComputableInPolyTime (fun p : (Oracle × Scope) × Nat => p.1.2.all (fun j =>
      (p.2 == j) || BinaryFrameMonomials.SharedProjection.clauseCheck p.1.1 [(p.2,false),(j,false)])) outer B :=
    allWithInput (test := fun (p : (Oracle × Scope) × Nat) j =>
      (p.2 == j) || BinaryFrameMonomials.SharedProjection.clauseCheck p.1.1 [(p.2,false),(j,false)])
      (fst q N).snd' (bool_or' (beq i j) query)
  exact allWithInput (test := fun (p : Oracle × Scope) i => p.2.all (fun j =>
    (i == j) || BinaryFrameMonomials.SharedProjection.clauseCheck p.1 [(i,false),(j,false)]))
    (snd A V) each

theorem labels_poly : ComputableInPolyTime labels D V :=
  (AutarkyProfile.dedup_poly N).comp (ComputableInPolyTime.flatten N)

theorem intersection_poly : ComputableInPolyTime (fun p : Scope × Demands => intersection p.1 p.2) (encPair V D) V := by
  let q := encPair V D
  let outer := encPair q N
  have keep : ComputableInPolyTime (fun p : (Scope × Demands) × Nat => p.1.2.all (fun v => v.contains p.2)) outer B :=
    allWithInput (test := fun (p : (Scope × Demands) × Nat) v => v.contains p.2)
      (fst q N).snd' (contains (snd outer V) (fst outer V).snd')
  exact filterWithInput (test := fun (p : Scope × Demands) i => p.2.all (fun v => v.contains i)) (fst V D) keep

attribute [local irreducible] labels intersection check in
theorem compress_poly : ComputableInPolyTime (fun p : Oracle × Demands => compress p.1 p.2) (encPair A D) (encOption V) := by
  let demand := snd A D
  let ports := labels_poly.comp demand
  let verified := check_poly.comp ((fst A D).prod ports)
  let choices := intersection_poly.comp (ports.prod demand)
  exact verified.ite ((optionSome V).comp choices) (const none)

theorem accept_poly : ComputableInPolyTime (fun p : Oracle × Scope => accept p.1 p.2) (encPair A V) B := by
  let q := encPair A V
  let lit := (snd q N).prod (const (encOut := B) false)
  let unit := cons' lit (const (encOut := R) [])
  let query := clauseCheck_poly.comp ((fst q N).fst'.prod unit)
  exact anyWithInput (test := fun (p : Oracle × Scope) i =>
    !BinaryFrameMonomials.SharedProjection.clauseCheck p.1 [(i,false)]) (snd A V) (bool_not.comp query)

theorem ports_poly : ComputableInPolyTime ports Rs V :=
  (map (unary_to_binary.comp (snd E U))).comp CoordinateMasks.activeSupport_poly

theorem selector_poly : ComputableInPolyTime isSelector Rs B := by
  let t := encPair E U
  have support : ComputableInPolyTime (fun r : Row => (CoordinateMasks.active r.coeffs 0).all
      (fun p => p.1 == 1)) Rs B :=
    allWithInput (test := fun (_ : Row) (p : F × Nat) => p.1 == 1) CoordinateMasks.activeSupport_poly
      (beq (snd Rs t).fst' (const (encOut := E) 1))
  exact bool_and' (beq rowRhs_poly (const (encOut := E) 0)) support

private theorem scopeFor_poly : ComputableInPolyTime (fun p : (Nat × System) × Clause Nat => scopeFor p.1.1 p.1.2 p.2)
    (encPair Base R) V := by
  let q := encPair Base R
  let args := ((fst q L).fst').prod (snd q L)
  exact flatMapWithInput (f := fun (p : (Nat × System) × Clause Nat) l => ports (literal p.1.1 p.1.2 l))
    (snd Base R) (ports_poly.comp (literal_poly.comp args))

private theorem usable_poly : ComputableInPolyTime (fun p : (Nat × System) × Clause Nat => usable p.1.1 p.1.2 p.2)
    (encPair Base R) B := by
  let q := encPair Base R
  let source := snd Base R
  let arg := ((fst q L).fst').prod (snd q L)
  have allViews : ComputableInPolyTime (fun p : (Nat × System) × Clause Nat => p.2.all
      (fun l => isSelector (literal p.1.1 p.1.2 l))) q B :=
    allWithInput (test := fun (p : (Nat × System) × Clause Nat) l => isSelector (literal p.1.1 p.1.2 l))
      source (selector_poly.comp (literal_poly.comp arg))
  exact bool_and' (unary_le' ((length_list L).comp source) (const 2)) allViews

attribute [local irreducible] scopeFor in
theorem scopes_poly : ComputableInPolyTime (fun p : (Nat × System) × CNF Nat => scopes p.1.1 p.1.2 p.2)
    (encPair Base C) D := by
  let q := encPair Base C
  exact mapWithInput (f := fun (p : (Nat × System) × CNF Nat) d => scopeFor p.1.1 p.1.2 d)
    (snd Base C) (scopeFor_poly.comp ((fst q R).fst'.prod (snd q R)))

attribute [local irreducible] compress scopes usable in
theorem group_poly : ComputableInPolyTime (fun p : (Nat × System) × Oracle × CNF Nat => group p.1.1 p.1.2 p.2.1 p.2.2)
    GroupCode (encOption V) := by
  let data := snd Base (encPair A C)
  let input := (fst Base (encPair A C)).prod data.snd'
  let k := fst GroupCode R
  let row := snd GroupCode R
  have supported : ComputableInPolyTime (fun p : (Nat × System) × Oracle × CNF Nat => p.2.2.all
      (fun d => usable p.1.1 p.1.2 d)) GroupCode B :=
    allWithInput (test := fun (p : (Nat × System) × Oracle × CNF Nat) d => usable p.1.1 p.1.2 d)
      data.snd' (usable_poly.comp (k.fst'.prod row))
  exact supported.ite (compress_poly.comp (data.fst'.prod (scopes_poly.comp input))) (const none)

attribute [local irreducible] group accept in
private theorem finishGroup_poly : ComputableInPolyTime (fun p : (Nat × System) × Oracle × CNF Nat =>
    (group p.1.1 p.1.2 p.2.1 p.2.2).map (accept p.2.1)) GroupCode O :=
  optionMapWithInput (f := fun (p : (Nat × System) × Oracle × CNF Nat) v => accept p.2.1 v) group_poly
    (accept_poly.comp ((fst GroupCode V).snd'.fst'.prod (snd GroupCode V)))

attribute [local irreducible] group GuardImplicationTable.build accept in
theorem finish_poly : ComputableInPolyTime (fun p : Nat × System × State => finish p.1 p.2.1 p.2.2) FinishCode O := by
  let data := snd U (encPair S T)
  let board := data.fst'
  let state := data.snd'
  let n := fst U (encPair S T)
  have checkRow : ComputableInPolyTime PairMasks.available Rs B :=
    unary_le' ((length_list (encPair E U)).comp CoordinateMasks.activeSupport_poly) (const 2)
  have thin : ComputableInPolyTime (fun b : System => b.all PairMasks.available) S B :=
    allWithInput (test := fun (_ : System) r => PairMasks.available r) id' (checkRow.comp (snd S Rs))
  let known := listAppend' (PairMasks.Contract.core_poly.comp board) state.fst'
  let direct := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp known)
  let oracle := GuardImplicationTable.build_poly.comp known
  let viaChoice := finishGroup_poly.comp ((n.prod board).prod (oracle.prod state.snd'))
  let empty := (listIsEmpty' R).comp state.snd'
  exact (thin.comp board).ite (empty.ite direct viaChoice) (const none)

attribute [local irreducible] setup finish PairHull.FeedbackPairs.close AliasResolution.rewriteSide in
theorem firstPass_poly : ComputableInPolyTime (fun p : Nat × System × CNF Nat => firstPass p.1 p.2.1 p.2.2)
    InputCode O := by
  let n := fst U (encPair S C)
  let data := snd U (encPair S C)
  let args := n.prod data.fst'
  let f := AliasResolution.rewrite_poly.comp (args.prod data.snd')
  let cfg := Relative.Feedback.setup_poly.comp args
  let settled := PairHull.FeedbackPairs.close_poly.comp (cfg.prod f)
  exact finish_poly.comp (n.prod (data.fst'.prod settled))

private theorem orElse_elim (first old : Option Bool) : (first.orElse fun _ => old) = first.elim old some := by
  cases first <;> rfl

attribute [local irreducible] firstPass PairHull.FeedbackPairs.verdict in
theorem verdict_poly : ComputableInPolyTime (fun p : Nat × Trace × CNF Nat => verdict p.1 p.2.1 p.2.2)
    TraceCode O := by
  let n := fst U (encPair encTrace C)
  let tail := snd U (encPair encTrace C)
  let base := coordinateTable_poly.comp (n.prod tail.fst')
  let first := firstPass_poly.comp (n.prod (base.prod tail.snd'))
  have run := optionElimWithInput (body := fun (_ : Nat × Trace × CNF Nat) b => some b)
    first PairHull.FeedbackPairs.verdict_poly ((optionSome B).comp (snd TraceCode B))
  exact run.of_enc_eq fun p => by
    let a := firstPass p.1 (CoordinateMasks.coordinates p.1 p.2.1) p.2.2
    let b := PairHull.FeedbackPairs.verdict p.1 p.2.1 p.2.2
    change O (a.orElse fun _ => b) = O (a.elim b some)
    exact congrArg O (orElse_elim a b)

attribute [local irreducible] verdict in
theorem solve_poly : ComputableInPolyTime solve encProblem O := by
  let sys := fst encInput C
  let side := snd encInput C
  let prepared := prepare_poly.comp sys
  let test := bool_and' (Split.input_checks_poly.comp sys)
    (checkSide_poly.comp ((encInput_width_polyTime sys).prod side))
  let ctx := fst encProblem encTrace
  let n := encInput_width_polyTime (sys.comp ctx)
  let traceIn := n.prod ((snd encProblem encTrace).prod (side.comp ctx))
  have run : ComputableInPolyTime (fun p : Problem × Trace => verdict p.1.1.width p.2 p.1.2)
      (encPair encProblem encTrace) O := verdict_poly.comp traceIn
  exact test.ite (optionElimWithInput (body := fun (q : Problem) ps => verdict q.1.width ps q.2)
    prepared (const (some false)) run) (const none)

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.ExclusiveChoice

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def solveExclusive (q : Dominance.Input) : Option Bool := ModThreeDense.MixedMasks.Relative.ExclusiveChoice.solve (problem q)

theorem solveExclusive_exact {q : Dominance.Input} {b : Bool} (hit : solveExclusive q = some b) :
    b = true ↔ ∃ a : Name → Bool,Models q a :=
  (ModThreeDense.MixedMasks.Relative.ExclusiveChoice.solve_exact hit).trans (problem_exact q)

theorem solveExclusive_source_exact {cs : List Glue.Cell} {b : Bool}
    (hit : solveExclusive (Dominance.compile cs) = some b) :
    b = true ↔ ∃ a : Nat → Bool,Glue.accepts cs a :=
  (solveExclusive_exact hit).trans (Dominance.compile_exact cs)

theorem solveExclusive_poly : ComputableInPolyTime solveExclusive Dominance.encInput (encOption encBool) :=
  ModThreeDense.MixedMasks.Relative.ExclusiveChoice.solve_poly.comp problem_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed
