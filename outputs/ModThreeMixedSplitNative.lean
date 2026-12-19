import ModThreeMixedSplit
import ModThreeResidueDominanceMixedNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Split

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CoordinateMasks (coordinateTable_poly)
open PairMasks (available)
open Signatures (Trace encTrace prepare_poly)

set_option maxHeartbeats 10000000
set_option maxRecDepth 23500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev N := encNat
private abbrev E := encElem
private abbrev L := encPair N B
private abbrev C := encList L
private abbrev CN := encCNF
private abbrev BS := encList CN
private abbrev S := encSystem
private abbrev R := encRow
private abbrev I := encPair S C
private abbrev Q := encPair U (encPair S C)
private abbrev FormInput := encPair U (encPair S CN)
private abbrev TraceInput := encPair U (encPair encTrace CN)
private abbrev O := encOption B

theorem fetch_poly : ComputableInPolyTime (fun p : System × Literal Nat => fetch p.1 p.2) (encPair S L) R :=
  listGetD_binary (encA := R) ⟨[],0⟩ (fst S L) (snd S L).fst'

private theorem demand_poly : ComputableInPolyTime (fun p : Row × Bool => demand p.1 p.2) (encPair R B) R := by
  have add : ComputableInPolyTime (fun t : F × Bool => t.1 + if t.2 then 1 else 2) (encPair E B) E :=
    .of_finite _
  let r := fst R B
  exact encRow_mk_polyTime (rowCoeffs_poly.comp r) (add.comp ((rowRhs_poly.comp r).prod (snd R B)))

private theorem guard_poly : ComputableInPolyTime (fun p : System × Clause Nat => guard p.1 p.2) I CN := by
  let context := fst I L
  let entry := snd I L
  exact flatMapWithInput (f := fun (p : System × Clause Nat) l => PairMasks.rowsFor (fetch p.1 l))
    (snd S C) (PairMasks.rowsFor_poly.comp (fetch_poly.comp (context.fst'.prod entry)))

theorem banks_poly : ComputableInPolyTime (fun p : System × Clause Nat => banks p.1 p.2) I BS := by
  let context := fst I L
  let entry := snd I L
  let read := fetch_poly.comp (context.fst'.prod entry)
  let want := PairMasks.rowsFor_poly.comp (demand_poly.comp (read.prod entry.snd'))
  exact mapWithInput
    (f := fun (p : System × Clause Nat) l => guard p.1 p.2 ++ PairMasks.rowsFor (demand (fetch p.1 l) l.2))
    (snd S C) (listAppend' (guard_poly.comp context) want)

theorem ready_poly : ComputableInPolyTime (fun p : System × Clause Nat => ready p.1 p.2) I B := by
  let context := fst I L
  let entry := snd I L
  let size := unary_to_binary.comp ((length_list R).comp context.fst')
  let support := (length_list (encPair E U)).comp CoordinateMasks.activeSupport_poly
  let arity := unary_le' support (const (encOut := U) 2)
  let test := bool_and' (binary_lt' entry.fst' size) (arity.comp (fetch_poly.comp (context.fst'.prod entry)))
  have every : ComputableInPolyTime (fun p : System × Clause Nat =>
      p.2.all (fun l => Decidable.decide (l.1 < p.1.length) && available (fetch p.1 l))) I B :=
    allWithInput (test := fun (p : System × Clause Nat) l =>
      Decidable.decide (l.1 < p.1.length) && available (fetch p.1 l))
      (snd S C) test
  exact bool_and' (unary_le' ((length_list L).comp (snd S C)) (const 2)) every

theorem plan_poly : ComputableInPolyTime (fun p : System × Clause Nat => plan p.1 p.2) I (encOption CN) :=
  ready_poly.ite (BinaryBankHull.summary_poly.comp banks_poly) (const none)

theorem compile_poly :
    ComputableInPolyTime (fun p : Nat × System × Clause Nat => compile p.1 p.2.1 p.2.2) Q S := by
  let n := fst U (encPair S C)
  let data := snd U (encPair S C)
  let usePlan := plan_poly.comp data
  have bake : ComputableInPolyTime
      (fun p : (Nat × System × Clause Nat) × CNF Nat => p.2.map (PairMasks.Bucket.Sweep.row p.1.1))
      (encPair Q CN) S :=
    mapWithInput
      (f := fun (p : (Nat × System × Clause Nat) × CNF Nat) (c : Clause Nat) =>
        PairMasks.Bucket.Sweep.row p.1.1 c)
      (snd Q CN)
      (PairMasks.Bucket.Sweep.row_poly.comp
        ((n.comp (fst (encPair Q CN) C).fst').prod (snd (encPair Q CN) C)))
  have fallback : ComputableInPolyTime
      (fun p : Nat × System × Clause Nat => [ModThreeDense.MixedMasks.clause p.1 p.2.1 p.2.2]) Q S :=
    cons' (clause_poly.comp ((n.prod data.fst').prod data.snd')) (const [])
  exact optionElimWithInput
    (body := fun (p : Nat × System × Clause Nat) g => g.map (PairMasks.Bucket.Sweep.row p.1))
      usePlan fallback bake

theorem forms_poly :
    ComputableInPolyTime (fun p : Nat × System × CNF Nat => forms p.1 p.2.1 p.2.2) FormInput S := by
  let context := fst FormInput C
  let c := snd FormInput C
  let prepare := context.fst'.prod (context.snd'.fst'.prod c)
  have tail := flatMapWithInput (f := fun (p : Nat × System × CNF Nat) c => compile p.1 p.2.1 c)
    (snd U (encPair S CN)).snd' (compile_poly.comp prepare)
  exact listAppend' (snd U (encPair S CN)).fst' tail

private theorem verdict_on_base_poly : ComputableInPolyTime
    (fun p : Nat × System × CNF Nat =>
      (PairMasks.Contract.verdict p.1 (forms p.1 p.2.1 p.2.2)).orElse fun _ =>
        PairMasks.Contract.verdict p.1 (p.2.1 ++ p.2.2.map (clause p.1 p.2.1))) FormInput O := by
  let n := fst U (encPair S CN)
  let base := (snd U (encPair S CN)).fst'
  let f := (snd U (encPair S CN)).snd'
  let first := PairMasks.Contract.verdict_poly.comp (n.prod forms_poly)
  let ctx := fst FormInput C
  let read := snd FormInput C
  let plain := mapWithInput (f := fun (p : Nat × System × CNF Nat) c => clause p.1 p.2.1 c)
    f (clause_poly.comp ((ctx.fst'.prod ctx.snd'.fst').prod read))
  let fallback := PairMasks.Contract.verdict_poly.comp (n.prod (listAppend' base plain))
  have joined := optionElimWithInput (body := fun (_ : Nat × System × CNF Nat) b => some b)
    first fallback ((optionSome B).comp (snd FormInput B))
  exact joined.of_enc_eq fun p => by
    cases h : PairMasks.Contract.verdict p.1 (forms p.1 p.2.1 p.2.2) <;> simp [h]

theorem verdict_poly : ComputableInPolyTime
    (fun p : Nat × Trace × CNF Nat => verdict p.1 p.2.1 p.2.2) TraceInput O := by
  let n := fst U (encPair encTrace CN)
  let tail := snd U (encPair encTrace CN)
  exact verdict_on_base_poly.comp (n.prod ((coordinateTable_poly.comp (n.prod tail.fst')).prod tail.snd'))

theorem input_checks_poly : ComputableInPolyTime ModThreeDense.checks encInput B := by
  let width := encInput_width_polyTime (fst encInput R)
  let len := (length_list E).comp (rowCoeffs_poly.comp (snd encInput R))
  exact allWithInput (test := fun (q : Input) (r : Row) => r.coeffs.length == q.width)
    (encInput_rows_polyTime (id' (encIn := encInput))) (beq len width)

theorem solve_poly : ComputableInPolyTime solve encProblem O := by
  let sys := fst encInput CN
  let side := snd encInput CN
  let prepared := prepare_poly.comp sys
  let test := bool_and' (input_checks_poly.comp sys)
    (checkSide_poly.comp ((encInput_width_polyTime sys).prod side))
  let ctx := fst encProblem encTrace
  let n := encInput_width_polyTime (sys.comp ctx)
  let traceIn := n.prod ((snd encProblem encTrace).prod (side.comp ctx))
  have eval : ComputableInPolyTime (fun p : Problem × Trace => verdict p.1.1.width p.2 p.1.2)
      (encPair encProblem encTrace) O := verdict_poly.comp traceIn
  exact test.ite (optionElimWithInput (body := fun (q : Problem) ps => verdict q.1.width ps q.2)
    prepared (const (some false)) eval) (const none)

end CanonicalResidual.ModThreeDense.MixedMasks.Split

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def solveSplit (q : Dominance.Input) : Option Bool := ModThreeDense.MixedMasks.Split.solve (problem q)

theorem solveSplit_exact {q : Dominance.Input} {b : Bool} (hit : solveSplit q = some b) :
    b = true ↔ ∃ a : Name → Bool,Models q a :=
  (ModThreeDense.MixedMasks.Split.solve_exact hit).trans (problem_exact q)

theorem solveSplit_source_exact {cs : List Glue.Cell} {b : Bool}
    (hit : solveSplit (Dominance.compile cs) = some b) :
    b = true ↔ ∃ a : Nat → Bool,Glue.accepts cs a :=
  (solveSplit_exact hit).trans (Dominance.compile_exact cs)

theorem solveSplit_poly : ComputableInPolyTime solveSplit Dominance.encInput (encOption encBool) :=
  ModThreeDense.MixedMasks.Split.solve_poly.comp problem_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed
