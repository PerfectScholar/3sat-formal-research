import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorShared

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Shared

open SignedSharing (Form Triple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1400000

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev W := encList B
private abbrev F := SignedSharing.encForm
private abbrev T := SignedSharing.encTriple
private abbrev E := encPair N N
private abbrev Q := encPair F E
private abbrev X := encPair Q K
private abbrev Z := encPair E K
private abbrev Fs := encList F
private abbrev D := encPair E (encPair K (encPair F Fs))
private abbrev I := encPair D W
private abbrev O := encOption B
private abbrev R := encList O

section
attribute [local irreducible] retained groundBefore conditioned Ports.parts Ports.body

theorem retained_poly : ComputableInPolyTime (fun p : (Ports.Ends × List Nat) × Nat =>
    retained p.1.1 p.1.2 p.2) (encPair Z N) B := by
  let pins := (fst Z N).fst'
  let ks := (fst Z N).snd'
  let x := snd Z N
  have offPins := bool_not.comp (bool_or' (beq x pins.fst') (beq x pins.snd'))
  exact (bool_and' offPins (bool_not.comp (contains ks x))).of_enc_eq (fun _ => by unfold retained Ports.isPort; rfl)

theorem groundBefore_poly :
    ComputableInPolyTime (fun p : (Ports.Ends × List Nat) × Form => groundBefore p.1.1 p.1.2 p.2)
      (encPair Z F) F := by
  let ctx := encPair Z F
  let row := snd ctx T
  let arguments := (fst (encPair ctx T) N).fst'.fst'
  let x := snd (encPair ctx T) N
  let reject := bool_not.comp (retained_poly.comp (arguments.prod x))
  have test := allWithInput (test := fun (p : ((Ports.Ends × List Nat) × Form) × Triple) x =>
    !retained p.1.1.1 p.1.1.2 x) (Ports.rowNames_poly.comp row) reject
  exact (filterWithInput (test := fun (p : (Ports.Ends × List Nat) × Form) r =>
    (Pivot.rowNames r).all fun x => !retained p.1.1 p.1.2 x)
    (snd Z F) test).of_enc_eq (fun _ => by unfold groundBefore; rfl)

theorem scopes_poly :
    ComputableInPolyTime (fun p : Query × List Nat => scopes p.1 p.2) X (encList K) := by
  have zeros := (map (const (encIn := N) (encOut := B) false)).comp (snd Q K)
  have observed := conditioned_poly.comp (id'.prod zeros)
  exact (Ports.parts_poly.comp observed).of_enc_eq (fun _ => by unfold scopes zeroWord; rfl)

theorem layout_poly : ComputableInPolyTime (fun p : Query × List Nat => layout p.1 p.2) X D := by
  let q := fst Q K
  let ks := snd Q K
  let header := q.snd'.prod ks
  have isolated := groundBefore_poly.comp (header.prod q.fst')
  have body := Ports.body_poly.comp ((fst X K).fst'.fst'.prod (snd X K))
  have bodies := mapWithInput (f := fun (p : Query × List Nat) r => Ports.body p.1.1 r) scopes_poly body
  exact header.fst'.prod (ks.prod (isolated.prod bodies))

end

section
attribute [local irreducible] conditioned casesAt either Ports.report groundResult reports branch Dominance.solve
  layout boundaryNames

theorem groundResult_poly :
    ComputableInPolyTime (fun p : Layout × List Bool => groundResult p.1 p.2) I B := by
  let d := fst D W
  let pre := d.snd'.snd'.fst'
  let pins := d.fst'
  let vars := d.snd'.fst'
  have mapped := conditioned_poly.comp (((pre.prod pins).prod vars).prod (snd D W))
  have check := Ports.pinRow_poly.comp ((fst I T).fst'.fst'.prod (snd I T))
  exact (allWithInput (test := fun (p : Layout × List Bool) r => Ports.rowEval r (Ports.portValue p.1.1))
    mapped.fst' check).of_enc_eq (fun _ => by unfold groundResult; rfl)

theorem reports_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Layout × List Bool => reports cap p.1 p.2) I R := by
  let header := fst I F
  let current := snd I F
  let p := header.fst'.fst'
  let vars := header.fst'.snd'.fst'
  let word := header.snd'
  have input := conditioned_poly.comp (((current.prod p).prod vars).prod word)
  have ask := Dominance.solve_poly.comp ((const (encOut := encUnary) cap).prod input)
  exact (mapWithInput (f := fun (p : Layout × List Bool) f =>
    Dominance.solve cap (conditioned (f,p.1.1) p.1.2.1 p.2))
    (fst D W).snd'.snd'.snd' ask).of_enc_eq (fun _ => by unfold reports; rfl)

theorem branch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Layout × List Bool => branch cap p.1 p.2) I O := by
  let p := (fst D W).fst'
  have reject := bool_or' (beq p.fst' p.snd') (bool_not.comp groundResult_poly)
  exact (reject.ite (const (some false)) (Ports.report_poly.comp (reports_poly cap))).of_enc_eq
    (fun _ => by unfold branch; rfl)

theorem scan_poly (cap width : Nat) : ComputableInPolyTime (scan cap width) D O := by
  let options := (casesAt_poly width).comp (snd E (encPair K (encPair F Fs))).fst'
  have answers := mapWithInput (f := branch cap) options (branch_poly cap)
  exact (either_poly.comp answers).of_enc_eq (fun _ => by unfold scan; rfl)

theorem limited_poly (cap width : Nat) :
    ComputableInPolyTime (fun p : Query × List Nat => limited cap width p.1 p.2) X O := by
  have fits := unary_le' ((length_list N).comp (snd Q K)) (const width)
  have prepared := (scan_poly cap width).comp layout_poly
  refine (fits.ite prepared (const none)).of_enc_eq ?_
  intro p
  simp only [limited,Function.comp_apply,decide_eq_true_eq]

theorem solve_poly (cap width : Nat) :
    ComputableInPolyTime (fun p : Query × List Nat => solve cap width p.1 p.2) X O :=
  (limited_poly cap width).comp ((fst Q K).prod boundaryNames_poly)

end

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Shared
