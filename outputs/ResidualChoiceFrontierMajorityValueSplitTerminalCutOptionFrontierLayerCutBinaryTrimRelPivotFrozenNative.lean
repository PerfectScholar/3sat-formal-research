import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotFrozen

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Frozen

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev T := encTriple
private abbrev E := encPair N N
private abbrev Q := encPair encForm E
private abbrev C := encCNF
private abbrev V := encList N
private abbrev K := encPair C V
private abbrev H := encPair K encForm
private abbrev X := encPair H N

attribute [local irreducible] seed allowed Pivot.incident Pivot.erase Separator.GroundRows.rowReport

private theorem contributes_poly :
    ComputableInPolyTime (fun p : Ports.Ends × Triple => !(rowSeed p.1 p.2).isEmpty) (encPair E T) B := by
  have real := bool_not.comp ((listIsEmpty' (encList (encPair N B))).comp (snd (encPair E T) C))
  have check := optionElimWithInput
    (body := fun (_ : Ports.Ends × Triple) (f : CNF Nat) => !f.isEmpty)
    Separator.GroundRows.rowReport_poly (const false) real
  exact check.of_enc_eq (fun p => by cases h : Separator.GroundRows.rowReport p.1 p.2 <;> simp [rowSeed,h])

theorem frame_poly : ComputableInPolyTime frame Q K := by
  let q := fst Q T
  let row := snd Q T
  have check := contributes_poly.comp (q.snd'.prod row)
  have rs := filterWithInput (test := fun (q : Query) t => !(rowSeed q.2 t).isEmpty)
    (fst encForm E) check
  have used := (AutarkyProfile.dedup_poly N).comp (Pivot.names_poly.comp rs)
  let pins := snd encForm E
  exact seed_poly.prod (cons' pins.fst' (cons' pins.snd' used))

theorem guards_poly :
    ComputableInPolyTime (fun p : (Frame × Form) × Nat => guards p.1.1 p.1.2 p.2) X B := by
  let data := fst H N
  let v := snd H N
  have free := bool_not.comp (contains data.fst'.snd' v)
  have rows := Pivot.incident_poly.comp (data.snd'.prod v)
  have permitted := RelPivot.allowed_poly.comp (data.fst'.fst'.prod (v.prod rows))
  exact bool_and' free permitted

theorem pick_poly :
    ComputableInPolyTime (fun p : Frame × Form => pick p.1 p.2) H (encOption N) := by
  have ns := (AutarkyProfile.dedup_poly N).comp (Pivot.names_poly.comp (snd K encForm))
  exact findWithInput (test := fun p v => guards p.1 p.2 v) ns guards_poly

theorem advance_poly :
    ComputableInPolyTime (fun p : Frame × Form => advance p.1 p.2) H encForm := by
  have cut := Pivot.erase_poly.comp ((fst H N).snd'.prod (snd H N))
  have machine := optionElimWithInput (body := fun (p : Frame × Form) v => Pivot.erase p.2 v)
    pick_poly (snd K encForm) cut
  exact machine.of_enc_eq (fun p => by cases h : pick p.1 p.2 <;> simp [advance,h])

theorem core_poly : ComputableInPolyTime core Q Q := by
  have rows := fst encForm E
  have loop := iterateWith_of_bounded_growth (step := advance) frame_poly
    ((length_list T).comp rows) rows advance_poly (PolyBounded.const 0)
    (fun q f => (length_encList_sublist T (advance_sublist (frame q) f)).trans (Nat.le_add_right _ _))
  exact loop.prod (snd encForm E)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Frozen
