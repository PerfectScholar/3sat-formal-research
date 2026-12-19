import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGroundRows
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorBinaryNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutAnchorsBinaryNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundRows

open SignedSharing (Form Triple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1400000

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev E := encPair N N
private abbrev T := SignedSharing.encTriple
private abbrev F := SignedSharing.encForm
private abbrev Q := encPair F E
private abbrev D := encPair E (encPair K (encPair F (encList F)))
private abbrev C := encList (encPair N B)
private abbrev G := encOption encCNF
private abbrev L := encList G
private abbrev O := encOption B
private abbrev A := encPair U D
private abbrev X := encPair U (encPair Q K)

section
attribute [local irreducible] rowFormula rowReport groundReports bodyReportsAt bodyReports selectGround run solve Binary.compilePiece
  Binary.assemble Shared.layout boundaryNames

theorem rowFormula_poly : ComputableInPolyTime (fun p : Ports.Ends × Triple => rowFormula p.1 p.2)
    (encPair E T) encCNF := by
  let pins := fst E T
  let state := ((const (encOut := F) ([] : Form)).prod pins).prod
    (const (encOut := encList E) ([] : Merge.Edges))
  have residual := Anchors.rowResidual_poly.comp (state.prod (snd E T))
  exact ((map (AutarkyProfile.dedup_poly (encPair N B))).comp residual).of_enc_eq
    (fun _ => by unfold rowFormula anchorState; rfl)

theorem rowReport_poly : ComputableInPolyTime (fun p : Ports.Ends × Triple => rowReport p.1 p.2)
    (encPair E T) G := by
  have verdict := Anchors.narrow_poly.ite (optionSome encCNF) (const none)
  exact (verdict.comp rowFormula_poly).of_enc_eq (fun _ => by unfold rowReport; rfl)

theorem groundReports_poly : ComputableInPolyTime groundReports D L := by
  let rows := (snd E (encPair K (encPair F (encList F)))).snd'.fst'
  let args := (fst D T).fst'.prod (snd D T)
  exact (mapWithInput (f := fun (d : Shared.Layout) t => rowReport d.1 t) rows
    (rowReport_poly.comp args)).of_enc_eq (fun _ => by unfold groundReports; rfl)

theorem bodyReportsAt_poly (width : Nat) :
    ComputableInPolyTime (fun p : Nat × Shared.Layout => bodyReportsAt width p.1 p.2) A L := by
  let p := fst A F
  let row := snd A F
  let args := p.fst'.prod (p.snd'.fst'.prod (p.snd'.snd'.fst'.prod row))
  let forms := (snd U D).snd'.snd'.snd'
  exact (mapWithInput (f := fun (p : Nat × Shared.Layout) f => Binary.compilePieceAt width p.1 p.2.1 p.2.2.1 f)
    forms ((Binary.compilePieceAt_poly width).comp args)).of_enc_eq (fun _ => by unfold bodyReportsAt; rfl)

theorem bodyReports_poly : ComputableInPolyTime (fun p : Nat × Shared.Layout => bodyReports p.1 p.2) A L :=
  (bodyReportsAt_poly 2).of_enc_eq (fun _ => by unfold bodyReports; rfl)

theorem selectGround_poly : ComputableInPolyTime (fun p : Nat × Shared.Layout => selectGround p.1 p.2) A L := by
  let input := encPair A L
  let p := fst A L
  let gs := snd A L
  have ready := allWithInput (test := fun (_ : (Nat × Shared.Layout) × List (Option (CNF Nat))) g => g.isSome)
    gs (optionIsSome (snd input G))
  let d := p.snd'
  have args := p.fst'.prod (d.fst'.prod (d.snd'.fst'.prod d.snd'.snd'.fst'))
  have fallback := cons' (Binary.compilePiece_poly.comp args) (const [])
  have readyWithData := (id' (encIn := A)).prod (groundReports_poly.comp (snd U D))
  exact ((ready.ite gs fallback).comp readyWithData).of_enc_eq (fun _ => by unfold selectGround; rfl)

theorem run_poly : ComputableInPolyTime (fun p : Nat × Shared.Layout => run p.1 p.2) A O := by
  have reports := listAppend' selectGround_poly bodyReports_poly
  have packed := Binary.assemble_poly.comp ((snd U D).fst'.prod reports)
  exact (optionMapWithInput (f := fun (_ : Nat × Shared.Layout) g => TwoSAT.solve g) packed
    (TwoSAT.computableInPolyTime_solve.comp (snd A encCNF))).of_enc_eq (fun _ => by unfold run; rfl)

theorem solve_poly : ComputableInPolyTime (fun p : Nat × (Query × List Nat) => solve p.1 p.2.1 p.2.2)
    X O := by
  let input := snd U (encPair Q K)
  have layout := Shared.layout_poly.comp (input.fst'.prod (boundaryNames_poly.comp input))
  exact (run_poly.comp ((fst U (encPair Q K)).prod layout)).of_enc_eq (fun _ => by unfold solve; rfl)

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundRows
