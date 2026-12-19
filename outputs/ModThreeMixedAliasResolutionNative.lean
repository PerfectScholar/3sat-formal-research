import ModThreeMixedAliasResolution
import ModThreeMixedFeedbackNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.AliasResolution

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CoordinateMasks (coordinateTable_poly)
open Signatures (Trace encTrace prepare_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 900000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev S := encSystem
private abbrev R := encRow
private abbrev L := BatchBinary.encLit
private abbrev D := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair L L
private abbrev Ps := encList P
private abbrev K := encPair R R
private abbrev Ks := encList K
private abbrev V := encPair L K
private abbrev Vs := encList V
private abbrev E := encPair D Vs
private abbrev Es := encList E
private abbrev Base := encPair U S
private abbrev Local := encPair Base D
private abbrev Q := encPair Base C
private abbrev TraceCode := encPair U (encPair encTrace C)
private abbrev O := encOption encBool

theorem orientations_poly : ComputableInPolyTime orientations D Ps := by
  let first := listGetDWithInput (id' (encIn := D)) (const 0) ((0,false) : Literal Nat)
  let second := listGetDWithInput (id' (encIn := D)) (const 1) ((0,false) : Literal Nat)
  let twos := cons' (first.prod second) (cons' (second.prod first) (const []))
  let exactTwo := beq (length_list L) (const (encOut := U) 2)
  apply (exactTwo.ite twos (const [])).of_enc_eq
  intro c
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,ds⟩⟩⟩ <;> rfl

attribute [local irreducible] orientations literal in
theorem views_poly : ComputableInPolyTime (fun p : (Nat × System) × Clause Nat => views p.1.1 p.1.2 p.2)
    Local Vs := by
  let source := fst Local P
  let lit := snd Local P
  let left := literal_poly.comp (source.fst'.prod lit.fst')
  let right := literal_poly.comp (source.fst'.prod lit.snd')
  exact mapWithInput (f := fun (p : (Nat × System) × Clause Nat) (q : Literal Nat × Literal Nat) =>
    (q.1,literal p.1.1 p.1.2 q.1,literal p.1.1 p.1.2 q.2))
    (orientations_poly.comp (snd Base D)) (lit.fst'.prod (left.prod right))

attribute [local irreducible] views in
theorem describe_poly : ComputableInPolyTime (fun p : (Nat × System) × CNF Nat => describe p.1.1 p.1.2 p.2)
    Q Es := by
  let source := fst Q D
  let row := snd Q D
  exact mapWithInput (f := fun (p : (Nat × System) × CNF Nat) (c : Clause Nat) => (c,views p.1.1 p.1.2 c))
    (snd Base C) (row.prod (views_poly.comp (source.fst'.prod row)))

theorem index_poly : ComputableInPolyTime index Es Ks := by
  have read : ComputableInPolyTime (fun p : List Entry × Entry => p.2.2.map Prod.snd)
      (encPair Es E) Ks := (map (snd L K)).comp (snd Es E).snd'
  exact flatMapWithInput (f := fun (_ : List Entry) (e : Entry) => e.2.map Prod.snd) (id' (encIn := Es)) read

theorem same_poly : ComputableInPolyTime (fun p : Row × Row => same p.1 p.2) (encPair R R) B := by
  let r := fst R R
  let s := snd R R
  exact bool_and' (beq (rowCoeffs_poly.comp r) (rowCoeffs_poly.comp s))
    (beq (rowRhs_poly.comp r) (rowRhs_poly.comp s))

theorem compatible_poly : ComputableInPolyTime (fun p : Keys × Keys => compatible p.1 p.2) (encPair K K) B := by
  let r := fst K K
  let s := snd K K
  exact bool_and' (same_poly.comp (r.fst'.prod s.fst'))
    (same_poly.comp ((not_poly.comp r.snd').prod s.snd'))

attribute [local irreducible] compatible in
theorem pick_poly : ComputableInPolyTime (fun p : List Keys × List View => pick p.1 p.2)
    (encPair Ks Vs) (encOption L) := by
  let query := encPair Ks Vs
  let ctx := encPair query V
  let kv := fst ctx K
  let row := snd ctx K
  have has : ComputableInPolyTime (fun p : (List Keys × List View) × View => p.1.1.any (compatible p.2.2)) ctx B :=
    anyWithInput (test := fun (p : (List Keys × List View) × View) k => compatible p.2.2 k)
      (fst query V).fst' (compatible_poly.comp (kv.snd'.snd'.prod row))
  let offer := has.ite ((optionSome L).comp (snd query V).fst') (const none)
  exact findSome_poly (encA := V) (encO := L)
    (offer := fun (p : List Keys × List View) v => if p.1.any (compatible v.2) then some v.1 else none)
    (snd Ks Vs) offer

attribute [local irreducible] pick in
theorem replace_poly : ComputableInPolyTime (fun p : List Keys × Entry => replace p.1 p.2) (encPair Ks E) D := by
  let q := encPair Ks E
  let offered := pick_poly.comp ((fst Ks E).prod (snd Ks E).snd')
  exact optionElimWithInput (body := fun (_ : List Keys × Entry) l => [l]) offered (snd Ks E).fst'
    (cons' (snd q L) (const []))

attribute [local irreducible] index replace in
theorem install_poly : ComputableInPolyTime install Es C := by
  let x := fst (encPair Ks Es) E
  let entry := snd (encPair Ks Es) E
  have use : ComputableInPolyTime (fun p : List Keys × List Entry => p.2.map (replace p.1)) (encPair Ks Es) C :=
    mapWithInput (f := fun (p : List Keys × List Entry) e => replace p.1 e) (snd Ks Es)
      (replace_poly.comp (x.fst'.prod entry))
  exact use.comp (index_poly.prod id')

attribute [local irreducible] install describe in
theorem rewrite_poly : ComputableInPolyTime (fun p : (Nat × System) × CNF Nat => rewriteSide p.1.1 p.1.2 p.2)
    Q C := install_poly.comp describe_poly

private theorem orElse_elim (first old : Option Bool) : (first.orElse fun _ => old) = first.elim old some := by
  cases first <;> rfl

attribute [local irreducible] rewriteSide Relative.Feedback.verdict in
theorem verdict_poly : ComputableInPolyTime (fun p : Nat × Trace × CNF Nat => verdict p.1 p.2.1 p.2.2)
    TraceCode O := by
  let n := fst U (encPair encTrace C)
  let tail := snd U (encPair encTrace C)
  let base := coordinateTable_poly.comp (n.prod tail.fst')
  let news := rewrite_poly.comp ((n.prod base).prod tail.snd')
  let first := Relative.Feedback.verdict_poly.comp (n.prod (tail.fst'.prod news))
  have run := optionElimWithInput (body := fun (_ : Nat × Trace × CNF Nat) b => some b)
    first Relative.Feedback.verdict_poly ((optionSome B).comp (snd TraceCode B))
  exact run.of_enc_eq fun p => by
    let base := CoordinateMasks.coordinates p.1 p.2.1
    let first := Relative.Feedback.verdict p.1 p.2.1 (rewriteSide p.1 base p.2.2)
    let old := Relative.Feedback.verdict p.1 p.2.1 p.2.2
    change O (first.orElse fun _ => old) = O (first.elim old some)
    exact congrArg O (orElse_elim first old)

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

end CanonicalResidual.ModThreeDense.MixedMasks.AliasResolution

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def solveAliases (q : Dominance.Input) : Option Bool := ModThreeDense.MixedMasks.AliasResolution.solve (problem q)

theorem solveAliases_exact {q : Dominance.Input} {b : Bool} (hit : solveAliases q = some b) :
    b = true ↔ ∃ a : Name → Bool,Models q a :=
  (ModThreeDense.MixedMasks.AliasResolution.solve_exact hit).trans (problem_exact q)

theorem solveAliases_source_exact {cs : List Glue.Cell} {b : Bool}
    (hit : solveAliases (Dominance.compile cs) = some b) :
    b = true ↔ ∃ a : Nat → Bool,Glue.accepts cs a :=
  (solveAliases_exact hit).trans (Dominance.compile_exact cs)

theorem solveAliases_poly : ComputableInPolyTime solveAliases Dominance.encInput (encOption encBool) :=
  ModThreeDense.MixedMasks.AliasResolution.solve_poly.comp problem_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed
