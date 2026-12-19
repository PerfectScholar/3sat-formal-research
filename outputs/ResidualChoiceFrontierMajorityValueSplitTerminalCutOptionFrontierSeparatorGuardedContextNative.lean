import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGuardedContext

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GuardedContext

open SignedSharing (Form Triple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1700000

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev E := encPair N N
private abbrev F := SignedSharing.encForm
private abbrev T := SignedSharing.encTriple
private abbrev Q := encPair F E
private abbrev D := encPair E (encPair K (encPair F (encList F)))
private abbrev G := encOption encCNF
private abbrev O := encOption B
private abbrev A := encPair U D
private abbrev X := encPair U (encPair Q K)
private abbrev Y := encPair A encCNF
private abbrev Input := Nat × (Query × List Nat)

attribute [local irreducible] short shortBodies wideBodies seed expand run compile Binary.compilePiece
  PatternGuard.compilePiece GroundRows.rowFormula GroundContext.formReport Shared.layout boundaryNames

theorem short_poly : ComputableInPolyTime (fun p : Shared.Layout × Form => short p.1 p.2) (encPair D F) B := by
  let readScope := Binary.scope_poly.comp ((fst D F).snd'.fst'.prod (snd D F))
  have size := unary_le' ((length_list N).comp readScope) (const 2)
  exact size.of_enc_eq (fun _ => by unfold short; rfl)

theorem shortBodies_poly : ComputableInPolyTime shortBodies D (encList F) := by
  let bodies := (snd E (encPair K (encPair F (encList F)))).snd'.snd'
  exact (filterWithInput (test := short) bodies short_poly).of_enc_eq (fun _ => by unfold shortBodies; rfl)

theorem wideBodies_poly : ComputableInPolyTime wideBodies D (encList F) := by
  let bodies := (snd E (encPair K (encPair F (encList F)))).snd'.snd'
  exact (filterWithInput (test := fun d f => !short d f) bodies
    (bool_not.comp short_poly)).of_enc_eq (fun _ => by unfold wideBodies; rfl)

theorem seed_poly : ComputableInPolyTime (fun p : Nat × Shared.Layout => seed p.1 p.2) A G := by
  let d := snd U D
  let p := fst A F
  let args := p.fst'.prod (p.snd'.fst'.prod (p.snd'.snd'.fst'.prod (snd A F)))
  have reports := mapWithInput (f := fun (p : Nat × Shared.Layout) f => Binary.compilePiece p.1 p.2.1 p.2.2.1 f)
    (shortBodies_poly.comp d) (Binary.compilePiece_poly.comp args)
  exact (Binary.assemble_poly.comp (d.fst'.prod reports)).of_enc_eq (fun _ => by unfold seed; rfl)

theorem expand_poly : ComputableInPolyTime
    (fun p : (Nat × Shared.Layout) × CNF Nat => expand p.1.1 p.1.2 p.2) Y G := by
  let param := fst A encCNF
  let d := param.snd'
  let base := snd A encCNF
  let raw := (fst Y T).fst'.snd'.fst'
  let ground := (optionSome encCNF).comp (GroundRows.rowFormula_poly.comp (raw.prod (snd Y T)))
  have around := mapWithInput (f := fun (p : (Nat × Shared.Layout) × CNF Nat) t =>
    some (GroundRows.rowFormula p.1.2.1 t)) d.snd'.snd'.fst' ground
  let config := fst Y F
  let inner := config.fst'.snd'
  let actual := config.fst'.fst'.prod (config.snd'.prod (inner.fst'.prod (inner.snd'.fst'.prod (snd Y F))))
  have insideReports := mapWithInput (f := fun (p : (Nat × Shared.Layout) × CNF Nat) f =>
    PatternGuard.compilePiece 3 p.1.1 p.2 p.1.2.1 p.1.2.2.1 f)
    (wideBodies_poly.comp d) ((PatternGuard.compilePiece_poly 3).comp actual)
  have full := cons' ((optionSome encCNF).comp base) (listAppend' around insideReports)
  exact (Binary.assemble_poly.comp (d.fst'.prod full)).of_enc_eq
    (fun _ => by unfold expand GroundContext.formReport; rfl)

theorem run_poly : ComputableInPolyTime (fun p : Nat × Shared.Layout => run p.1 p.2) A G := by
  exact (optionElimWithInput (body := fun (p : Nat × Shared.Layout) base => expand p.1 p.2 base)
    seed_poly (const none) expand_poly).of_enc_eq (fun p => by
      unfold run
      cases seed p.1 p.2 <;> rfl)

theorem compile_poly : ComputableInPolyTime (fun p : Input => compile p.1 p.2.1 p.2.2) X G := by
  let p := snd U (encPair Q K)
  have layout := Shared.layout_poly.comp (p.fst'.prod (boundaryNames_poly.comp p))
  exact (run_poly.comp ((fst U (encPair Q K)).prod layout)).of_enc_eq (fun _ => by unfold compile; rfl)

theorem solve_poly : ComputableInPolyTime (fun p : Input => solve p.1 p.2.1 p.2.2) X O := by
  exact (optionElimWithInput (body := fun (_ : Input) f => GroundContext.answer f)
    compile_poly (const none) (GroundContext.answer_poly.comp (snd X encCNF))).of_enc_eq (fun p => by
      unfold solve
      cases compile p.1 p.2.1 p.2.2 <;> rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GuardedContext
