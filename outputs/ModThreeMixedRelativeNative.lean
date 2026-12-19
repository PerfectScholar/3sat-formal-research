import ModThreeMixedRelative
import ModThreeMixedSplitNative
import ResidualBinaryFrameSharedProjectionNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CoordinateMasks (coordinateTable_poly)
open Signatures (Trace encTrace prepare_poly)
open PinSummary.ExteriorScope
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_poly)
open BinaryBankHull (Banks names)

set_option maxHeartbeats 10000000
set_option maxRecDepth 23500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev V := encList encNat
private abbrev Q := GuardImplicationTable.encOracle
private abbrev S := encSystem
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Fm := encList C
private abbrev Local := encPair S R
private abbrev Query := encPair Q Local
private abbrev Bake := encPair U Query
private abbrev Base := encPair U (encPair S C)
private abbrev Shared := encPair U (encPair Q (encPair S C))
private abbrev TraceInput := encPair U (encPair encTrace C)
private abbrev O := encOption B

theorem project_poly : ComputableInPolyTime (fun p : Oracle × List Nat => project p.1 p.2) (encPair Q V) C := by
  let arg := fst (encPair Q V) R
  let row := snd (encPair Q V) R
  exact filterWithInput (test := fun (p : Oracle × List Nat) r => clauseCheck p.1 r)
    (GuardPrivate.catalog_poly.comp (snd Q V)) (clauseCheck_poly.comp (arg.fst'.prod row))

private theorem prefix_poly : ComputableInPolyTime (fun p : CNF Nat × Banks => p.2.map (p.1 ++ ·))
    (encPair C Fm) Fm := by
  exact mapWithInput (f := fun (p : CNF Nat × Banks) g => p.1 ++ g) (snd C Fm)
    (listAppend' (fst (encPair C Fm) C).fst' (snd (encPair C Fm) C))

theorem frame_poly : ComputableInPolyTime (fun p : Oracle × Banks => frame p.1 p.2) (encPair Q Fm) Fm :=
  prefix_poly.comp ((project_poly.comp ((fst Q Fm).prod (BinaryBankHull.names_poly.comp (snd Q Fm)))).prod (snd Q Fm))

theorem plan_poly : ComputableInPolyTime (fun p : Oracle × System × Clause Nat => plan p.1 p.2.1 p.2.2)
    Query (encOption C) := by
  let input := snd Q Local
  exact (Split.ready_poly.comp input).ite
    (BinaryBankHull.summary_poly.comp (frame_poly.comp ((fst Q Local).prod (Split.banks_poly.comp input))))
    (const none)

theorem compile_poly : ComputableInPolyTime (fun p : Nat × Oracle × System × Clause Nat =>
    compile p.1 p.2.1 p.2.2.1 p.2.2.2) Bake S := by
  let first := fst Bake C
  let found := snd Bake C
  let n := fst U Query
  let data := (snd U Query).snd'
  let rowInput := fst (encPair Bake C) R
  let row := snd (encPair Bake C) R
  have output := mapWithInput (f := fun (p : (Nat × Oracle × System × Clause Nat) × CNF Nat) d =>
    PairMasks.Bucket.Sweep.row p.1.1 d) found
    (PairMasks.Bucket.Sweep.row_poly.comp ((n.comp (first.comp rowInput)).prod row))
  exact optionElimWithInput (body := fun (p : Nat × Oracle × System × Clause Nat) g =>
    g.map (PairMasks.Bucket.Sweep.row p.1)) (plan_poly.comp (snd U Query))
    (Split.compile_poly.comp (n.prod data)) output

private def withTable (p : Nat × Oracle × System × CNF Nat) : System :=
  p.2.2.1 ++ p.2.2.2.flatMap (compile p.1 p.2.1 p.2.2.1)

private theorem withTable_poly : ComputableInPolyTime withTable Shared S := by
  let arg := fst Shared R
  let row := snd Shared R
  let prepared := arg.fst'.prod (arg.snd'.fst'.prod (arg.snd'.snd'.fst'.prod row))
  let input := (snd U (encPair Q (encPair S C))).snd'
  exact listAppend' input.fst' (flatMapWithInput
    (f := fun (p : Nat × Oracle × System × CNF Nat) c => compile p.1 p.2.1 p.2.2.1 c)
    input.snd' (compile_poly.comp prepared))

theorem forms_poly : ComputableInPolyTime (fun p : Nat × System × CNF Nat => forms p.1 p.2.1 p.2.2) Base S := by
  let tail := snd U (encPair S C)
  let table := GuardImplicationTable.build_poly.comp (PairMasks.Contract.core_poly.comp tail.fst')
  exact withTable_poly.comp ((fst U (encPair S C)).prod (table.prod tail))

theorem verdict_poly : ComputableInPolyTime (fun p : Nat × Trace × CNF Nat => verdict p.1 p.2.1 p.2.2)
    TraceInput O := by
  let n := fst U (encPair encTrace C)
  let tail := snd U (encPair encTrace C)
  let base := coordinateTable_poly.comp (n.prod tail.fst')
  let first := PairMasks.Contract.verdict_poly.comp (n.prod (forms_poly.comp (n.prod (base.prod tail.snd'))))
  have run := optionElimWithInput (body := fun (_ : Nat × Trace × CNF Nat) b => some b)
    first Split.verdict_poly ((optionSome B).comp (snd TraceInput B))
  exact run.of_enc_eq fun p => by
    unfold verdict
    cases h : PairMasks.Contract.verdict p.1 (forms p.1 (CoordinateMasks.coordinates p.1 p.2.1) p.2.2) <;> simp [h]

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

end CanonicalResidual.ModThreeDense.MixedMasks.Relative

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def solveRelative (q : Dominance.Input) : Option Bool := ModThreeDense.MixedMasks.Relative.solve (problem q)

theorem solveRelative_exact {q : Dominance.Input} {b : Bool} (hit : solveRelative q = some b) :
    b = true ↔ ∃ a : Name → Bool,Models q a :=
  (ModThreeDense.MixedMasks.Relative.solve_exact hit).trans (problem_exact q)

theorem solveRelative_source_exact {cs : List Glue.Cell} {b : Bool}
    (hit : solveRelative (Dominance.compile cs) = some b) :
    b = true ↔ ∃ a : Nat → Bool,Glue.accepts cs a :=
  (solveRelative_exact hit).trans (Dominance.compile_exact cs)

theorem solveRelative_poly : ComputableInPolyTime solveRelative Dominance.encInput (encOption encBool) :=
  ModThreeDense.MixedMasks.Relative.solve_poly.comp problem_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed
