import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjected

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1800000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Q := encPair encForm E
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev S := encPair C encForm
private abbrev A := encPair S N
private abbrev J := encPair C (encPair C C)

attribute [local irreducible] Separator.GroundRows.rowReport seed Anchors.rowCNF
  Pivot.incident Pivot.erase phase project compatibleArms

theorem initial_poly : ComputableInPolyTime initial Q S := by
  let q := fst Q encTriple
  let t := snd Q encTriple
  have report := Separator.GroundRows.rowReport_poly.comp (q.snd'.prod t)
  have wide := optionElimWithInput (body := fun (_ : Query × Triple) (_ : CNF Nat) => false)
    report (const (encOut := B) true) (const (encOut := B) false)
  have check : ComputableInPolyTime (fun p : Query × Triple =>
      (Separator.GroundRows.rowReport p.1.2 p.2).isNone) (encPair Q encTriple) B :=
    wide.of_enc_eq (fun p => by cases h : Separator.GroundRows.rowReport p.1.2 p.2 <;> simp [h])
  have rows := filterWithInput (test := fun (q : Query) t => (Separator.GroundRows.rowReport q.2 t).isNone)
    (fst encForm E) check
  exact seed_poly.prod rows

theorem project_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => project p.1 p.2) (encPair C N) C :=
  ((AutarkyProfile.dedup_poly R).comp BoundedPivot.output_poly).of_enc_eq (fun _ => by unfold project; rfl)

private theorem localFormula_poly :
    ComputableInPolyTime (fun p : Form × Nat => localFormula p.1 p.2) (encPair encForm N) C := by
  have build := flatMapWithInput (f := fun (_ : Form) t => Anchors.rowCNF t)
    id' (Anchors.rowCNF_poly.comp (snd encForm encTriple))
  exact build.comp Pivot.incident_poly

theorem phase_poly (v : Bool) :
    ComputableInPolyTime (fun p : State × Nat => phase p.1 p.2 v) A C := by
  let s := fst S N
  let p := snd S N
  let set := p.prod (const (encOut := B) v)
  let localRows := localFormula_poly.comp (s.snd'.prod p)
  have left := TwoTerminal.restrict_poly.comp (s.fst'.prod set)
  have right := TwoTerminal.restrict_poly.comp (localRows.prod set)
  exact (listAppend' left right).of_enc_eq (fun _ => by unfold phase; rfl)

theorem deny_poly : ComputableInPolyTime deny R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

theorem compatibleArms_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat × CNF Nat => compatibleArms p.1 p.2.1 p.2.2) J B := by
  let bundle := encPair J R
  let header := fst bundle R
  let low := header.snd'
  let high := snd bundle R
  have joined := listAppend' (deny_poly.comp low) (deny_poly.comp high)
  have rejects := RelPivot.feasible_poly.comp (header.fst'.fst'.prod joined)
  have across := allWithInput (test := fun (p : (CNF Nat × CNF Nat × CNF Nat) × Cslib.Logic.PL.Clause Nat) t =>
    !(feasible p.1.1 (deny p.2 ++ deny t))) (fst J R).snd'.snd' (bool_not.comp rejects)
  exact (allWithInput (test := fun (p : CNF Nat × CNF Nat × CNF Nat) r =>
    p.2.2.all fun t => !(feasible p.1 (deny r ++ deny t))) (snd C (encPair C C)).fst' across).of_enc_eq
    (fun _ => by unfold compatibleArms; rfl)

theorem check_poly : ComputableInPolyTime (fun p : State × Nat => check p.1 p.2) A B := by
  let s := fst S N
  let p := snd S N
  have base := project_poly.comp (s.fst'.prod p)
  exact compatibleArms_poly.comp (base.prod ((phase_poly false).prod (phase_poly true)))

theorem advance_poly : ComputableInPolyTime (fun p : State × Nat => advance p.1 p.2) A S := by
  let s := fst S N
  let p := snd S N
  exact (project_poly.comp (s.fst'.prod p)).prod (Pivot.erase_poly.comp (s.snd'.prod p))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected
