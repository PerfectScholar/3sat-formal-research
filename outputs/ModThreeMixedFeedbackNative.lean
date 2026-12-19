import ModThreeMixedFeedback
import ModThreeMixedRelativeNative

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CoordinateMasks (coordinateTable_poly)
open Signatures (Trace encTrace prepare_poly)
open PinSummary.ExteriorScope

set_option maxHeartbeats 10000000
set_option maxRecDepth 23500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev S := encSystem
private abbrev O := encOption encBool
private abbrev A := GuardImplicationTable.encOracle
private abbrev P := encPair C (encPair S C)
private abbrev T := encPair C C
private abbrev J := encPair P T
private abbrev Op := encOption C
private abbrev E := encPair R Op
private abbrev Es := encList E
private abbrev Q := encPair P C
private abbrev Emit := encPair U (encPair S T)
private abbrev InputCode := encPair U (encPair S C)
private abbrev TraceCode := encPair U (encPair encTrace C)

private theorem names_poly : ComputableInPolyTime List.range U (encList encNat) := by
  have range : ComputableInPolyTime List.range U (encList U) :=
    (unary_range' (id' (encIn := U))).of_enc_eq (fun _ => by simp)
  exact ((map unary_to_binary).comp range).of_enc_eq (fun _ => by simp)

theorem setup_poly : ComputableInPolyTime (fun p : Nat × System => setup p.1 p.2) (encPair U S) P := by
  let board := snd U S
  exact ((GuardPrivate.catalog_poly.comp names_poly).comp (fst U S)).prod
    (board.prod (PairMasks.Contract.core_poly.comp board))

private theorem report_on_table : ComputableInPolyTime (fun p : Oracle × System × CNF Nat =>
    p.2.2.map fun c => (c,Relative.plan p.1 p.2.1 c)) (encPair A (encPair S C)) Es := by
  let src := fst (encPair A (encPair S C)) R
  let row := snd (encPair A (encPair S C)) R
  let plan := Relative.plan_poly.comp (src.fst'.prod (src.snd'.fst'.prod row))
  exact mapWithInput (f := fun (p : Oracle × System × CNF Nat) c => (c,Relative.plan p.1 p.2.1 c))
    (snd A (encPair S C)).snd' (row.prod plan)

theorem report_poly : ComputableInPolyTime (fun p : Setup × State => report p.1 p.2) J Es := by
  let cfg := fst P T
  let st := snd P T
  let oracle := GuardImplicationTable.build_poly.comp (listAppend' cfg.snd'.snd' st.fst')
  exact report_on_table.comp (oracle.prod (cfg.snd'.fst'.prod st.snd'))

private theorem isNone_poly : ComputableInPolyTime (fun p : Option (CNF Nat) => p.isNone) Op B := by
  apply (optionElimWithInput (body := fun (_ : Option (CNF Nat)) (_ : CNF Nat) => false)
    (id' (encIn := Op)) (const true) (const false)).of_enc_eq
  intro p
  cases p <;> rfl

theorem pending_poly : ComputableInPolyTime pending Es C :=
  (map (fst R Op)).comp (filter (isNone_poly.comp (snd R Op)))

theorem grants_poly : ComputableInPolyTime grants Es C := by
  have item : ComputableInPolyTime (fun p : List Report × Report => p.2.2.getD ([] : CNF Nat))
      (encPair Es E) C := optionGetDWithInput (snd Es E).snd' (const ([] : CNF Nat))
  exact flatMapWithInput (f := fun (_ : List Report) (p : Report) => p.2.getD ([] : CNF Nat))
    (id' (encIn := Es)) item

theorem absorb_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat × CNF Nat => absorb p.1 p.2.1 p.2.2)
    (encPair C T) C := by
  let p := fst (encPair C T) R
  let row := snd (encPair C T) R
  exact filterWithInput (test := fun (p : CNF Nat × CNF Nat × CNF Nat) r => p.2.1.contains r || p.2.2.contains r)
    (fst C T) (bool_or' (contains p.snd'.fst' row) (contains p.snd'.snd' row))

private theorem install_poly : ComputableInPolyTime (fun p : (Setup × State) × List Report =>
    let todo := pending p.2
    if todo.length < p.1.2.2.length then (absorb p.1.1.1 p.1.2.1 (grants p.2),todo) else p.1.2)
    (encPair J Es) T := by
  let src := fst J Es
  let rs := snd J Es
  let old := src.snd'
  let todo := pending_poly.comp rs
  let count := length_list R
  let less := unary_lt' (count.comp todo) (count.comp old.snd')
  let store := absorb_poly.comp (src.fst'.fst'.prod (old.fst'.prod (grants_poly.comp rs)))
  apply (less.ite (store.prod todo) old).of_enc_eq
  intro p
  by_cases smaller : (pending p.2).length < p.1.2.2.length <;> simp [smaller]

theorem step_poly : ComputableInPolyTime (fun p : Setup × State => step p.1 p.2) J T :=
  install_poly.comp ((id' (encIn := J)).prod report_poly)

theorem state_bits (q : Setup × CNF Nat) (k : Nat) : (T ((step q.1)^[k] ([],q.2))).length ≤ (Q q).length := by
  have shape := round_shape q.1 q.2 k
  have card := (length_encList_sublist R shape.1).trans (length_le_encPair_left C (encPair S C) q.1)
  have todo := length_encList_sublist R shape.2
  rw [length_encPair,length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 card) 1) todo

theorem close_poly : ComputableInPolyTime (fun p : Setup × CNF Nat => close p.1 p.2) Q T :=
  iterateWith (par := Prod.fst) (step := step) (fst P C) ((length_list R).comp (snd P C))
    ((const ([] : CNF Nat)).prod (snd P C)) step_poly PolyBounded.self (fun p n _ => state_bits p n)

attribute [local irreducible] close step report setup

private theorem emit_poly : ComputableInPolyTime (fun p : Nat × System × State => emit p.1 p.2.1 p.2.2) Emit S := by
  let ctx := fst Emit R
  let row := snd Emit R
  let tail := snd U (encPair S T)
  let learned := mapWithInput (f := fun (p : Nat × System × State) r => PairMasks.Bucket.Sweep.row p.1 r)
    tail.snd'.fst' (PairMasks.Bucket.Sweep.row_poly.comp (ctx.fst'.prod row))
  let residual := mapWithInput (f := fun (p : Nat × System × State) r => clause p.1 p.2.1 r)
    tail.snd'.snd' (clause_poly.comp ((ctx.fst'.prod ctx.snd'.fst').prod row))
  exact listAppend' (listAppend' tail.fst' learned) residual

theorem forms_poly : ComputableInPolyTime (fun p : Nat × System × CNF Nat => forms p.1 p.2.1 p.2.2)
    InputCode S := by
  let width := fst U (encPair S C)
  let data := snd U (encPair S C)
  let cfg := setup_poly.comp (width.prod data.fst')
  exact emit_poly.comp (width.prod (data.fst'.prod (close_poly.comp (cfg.prod data.snd'))))

theorem finish_poly : ComputableInPolyTime (fun p : Nat × System × State => finish p.1 p.2.1 p.2.2)
    Emit O := by
  let data := snd U (encPair S T)
  let board := data.fst'
  let s := data.snd'
  have rowCheck : ComputableInPolyTime PairMasks.available encRow B :=
    unary_le' ((length_list (encPair encElem U)).comp CoordinateMasks.activeSupport_poly) (const 2)
  have short : ComputableInPolyTime (fun rs : System => rs.all PairMasks.available) S B :=
    allWithInput (test := fun (_ : System) r => PairMasks.available r) id' (rowCheck.comp (snd S encRow))
  let ready := bool_and' ((listIsEmpty' R).comp s.snd') (short.comp board)
  let binary := listAppend' (PairMasks.Contract.core_poly.comp board) s.fst'
  let direct := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp binary)
  exact ready.ite direct (PairMasks.Contract.verdict_poly.comp ((fst U (encPair S T)).prod emit_poly))

theorem firstPass_poly : ComputableInPolyTime (fun p : Nat × System × CNF Nat => firstPass p.1 p.2.1 p.2.2)
    InputCode O := by
  let n := fst U (encPair S C)
  let data := snd U (encPair S C)
  let cfg := setup_poly.comp (n.prod data.fst')
  exact finish_poly.comp (n.prod (data.fst'.prod (close_poly.comp (cfg.prod data.snd'))))

attribute [local irreducible] firstPass Relative.verdict in
theorem verdict_poly : ComputableInPolyTime (fun p : Nat × Trace × CNF Nat => verdict p.1 p.2.1 p.2.2)
    TraceCode O := by
  let n := fst U (encPair encTrace C)
  let tail := snd U (encPair encTrace C)
  let base := coordinateTable_poly.comp (n.prod tail.fst')
  let first := firstPass_poly.comp (n.prod (base.prod tail.snd'))
  have run := optionElimWithInput (body := fun (_ : Nat × Trace × CNF Nat) b => some b)
    first Relative.verdict_poly ((optionSome B).comp (snd TraceCode B))
  exact run.of_enc_eq fun p => by
    change O ((firstPass p.1 (CoordinateMasks.coordinates p.1 p.2.1) p.2.2).orElse
      (fun _ => Relative.verdict p.1 p.2.1 p.2.2)) =
        O ((firstPass p.1 (CoordinateMasks.coordinates p.1 p.2.1) p.2.2).elim
          (Relative.verdict p.1 p.2.1 p.2.2) some)
    cases firstPass p.1 (CoordinateMasks.coordinates p.1 p.2.1) p.2.2 <;> rfl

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

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.Feedback

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def solveFeedback (q : Dominance.Input) : Option Bool := ModThreeDense.MixedMasks.Relative.Feedback.solve (problem q)

theorem solveFeedback_exact {q : Dominance.Input} {b : Bool} (hit : solveFeedback q = some b) :
    b = true ↔ ∃ a : Name → Bool,Models q a :=
  (ModThreeDense.MixedMasks.Relative.Feedback.solve_exact hit).trans (problem_exact q)

theorem solveFeedback_source_exact {cs : List Glue.Cell} {b : Bool}
    (hit : solveFeedback (Dominance.compile cs) = some b) :
    b = true ↔ ∃ a : Nat → Bool,Glue.accepts cs a :=
  (solveFeedback_exact hit).trans (Dominance.compile_exact cs)

theorem solveFeedback_poly : ComputableInPolyTime solveFeedback Dominance.encInput (encOption encBool) :=
  ModThreeDense.MixedMasks.Relative.Feedback.solve_poly.comp problem_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed
