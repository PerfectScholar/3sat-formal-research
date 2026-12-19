import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedMixedRegionTable
import ResidualBinaryFrameSharedProjectionNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Ports (Names)
open PinSummary.ExteriorScope

set_option maxHeartbeats 1850000

abbrev encState := encPair encCNF encForm
abbrev encNames := encList encNat
abbrev encBits := encList encBool
abbrev encPacket := encPair encState (encPair encNames encNames)

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev F := encForm
private abbrev V := encNames
private abbrev W := encBits
private abbrev H := encPacket
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev T := encTriple
private abbrev O := GuardImplicationTable.encOracle

theorem interface_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => interface p.1 p.2) (encPair C V) V := by
  let comp := fst (encPair C V) N
  let letter := snd (encPair C V) N
  let boardNames := (CNF.computableInPolyTime_distinctVars N).comp comp.fst'
  exact filterWithInput (test := fun (p : CNF Nat × Names) x => p.1.distinctVars.contains x)
    (snd C V) (contains boardNames letter)

private theorem summarizeWith_poly :
    ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Names =>
      (BinaryCoreSummary.catalog p.2).filter (BinaryFrameMonomials.SharedProjection.clauseCheck p.1))
      (encPair O V) C := by
  let comp := fst (encPair O V) R
  let clause := snd (encPair O V) R
  exact filterWithInput
    (test := fun (p : GuardImplicationTable.Oracle × Names) c =>
      BinaryFrameMonomials.SharedProjection.clauseCheck p.1 c)
    (PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp (snd O V))
    (BinaryFrameMonomials.SharedProjection.clauseCheck_poly.comp (comp.fst'.prod clause))

theorem binaryProject_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => binaryProject p.1 p.2) (encPair C V) C :=
  summarizeWith_poly.comp ((GuardImplicationTable.build_poly.comp (fst C V)).prod interface_poly)

theorem alphabet_poly : ComputableInPolyTime alphabet H V :=
  listAppend' (snd encState (encPair V V)).fst' (snd encState (encPair V V)).snd'

theorem prepare_poly : ComputableInPolyTime prepare H H := by
  let state := fst encState (encPair V V)
  let boundaries := snd encState (encPair V V)
  let narrowed := binaryProject_poly.comp (state.fst'.prod alphabet_poly)
  exact (narrowed.prod state.snd').prod boundaries

private theorem trial_poly :
    ComputableInPolyTime (fun p : Packet × List Bool × List Bool => trial p.1 p.2.1 p.2.2)
      (encPair H (encPair W W)) B := by
  let enc := encPair H (encPair W W)
  let data := fst H (encPair W W)
  let bits := snd H (encPair W W)
  let word := listAppend' bits.fst' bits.snd'
  let names := alphabet_poly.comp data
  let stored := (zip N B).comp (names.prod word)
  let look := UniformAutarky.read_poly.comp ((stored.comp (fst enc N)).prod (snd enc N))
  let reread := mapWithInput (f := fun (p : Packet × List Bool × List Bool) x =>
    assignment (alphabet p.1) (p.2.1++p.2.2) x) names look
  let board := CNF.computableInPolyTime_eval (encV := N)
    (σ := fun (p : Packet × List Bool × List Bool) x => assignment (alphabet p.1) (p.2.1++p.2.2) x)
    data.fst'.fst' look
  let row := Ports.BoundedFree.rowEval_read_poly.comp
    ((stored.comp (fst enc T)).prod (snd enc T))
  let all := allWithInput (test := fun (p : Packet × List Bool × List Bool) r =>
    Ports.rowEval r (assignment (alphabet p.1) (p.2.1++p.2.2))) data.fst'.snd' row
  exact bool_and' (bool_and' (beq reread word) board) all

theorem reads_poly (limit : Nat) :
    ComputableInPolyTime (fun p : Packet × List Bool => reads limit p.1 p.2) (encPair H W) B := by
  let data := fst H W
  let candidates := (Separator.casesAt_poly limit).comp data.snd'.snd'
  let ctx := fst (encPair H W) W
  let test := trial_poly.comp (ctx.fst'.prod (ctx.snd'.prod (snd (encPair H W) W)))
  exact anyWithInput (test := fun (p : Packet × List Bool) v => trial p.1 p.2 v) candidates test

theorem table_poly (limit : Nat) : ComputableInPolyTime (table limit) H C := by
  let names := (snd encState (encPair V V)).fst'
  let candidates := (Separator.casesAt_poly 2).comp names
  let bad := filterWithInput (test := fun (p : Packet) w => !reads limit p w)
    candidates (bool_not.comp (reads_poly limit))
  let ban := Separator.Binary.ban_poly.comp ((names.comp (fst H W)).prod (snd H W))
  exact mapWithInput (f := fun (p : Packet) w => Separator.Binary.ban p.2.1 w) bad ban

theorem summary_poly (limit : Nat) : ComputableInPolyTime (summary limit) H C :=
  (table_poly limit).comp prepare_poly

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion
