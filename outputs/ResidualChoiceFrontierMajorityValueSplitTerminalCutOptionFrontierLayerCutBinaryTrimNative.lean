import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrim

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim

open SignedSharing (Triple encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1650000

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encList N
private abbrev W := encList B
private abbrev E := encPair N N
private abbrev Q := encPair encForm E
private abbrev C := encCNF
private abbrev K := encPair E C
private abbrev A := encPair Q C
private abbrev O := encOption B
private abbrev T := encTriple

attribute [local irreducible] rowSeed keep Separator.GroundRows.rowReport
  Separator.PatternGuard.viable Components.solve Race.solve

private theorem rowSeed_poly :
    ComputableInPolyTime (fun p : Ports.Ends × Triple => rowSeed p.1 p.2) (encPair E T) C := by
  have choose := optionElimWithInput (body := fun (_ : Ports.Ends × Triple) (f : CNF Nat) => f)
    Separator.GroundRows.rowReport_poly (const ([] : CNF Nat)) (snd (encPair E T) C)
  exact choose.of_enc_eq (fun p => by cases h : Separator.GroundRows.rowReport p.1 p.2 <;> simp [rowSeed,h])

theorem seed_poly : ComputableInPolyTime seed Q C := by
  let p := snd encForm E
  have names := cons' p.fst' (cons' p.snd' (const ([] : List Nat)))
  have pins := Separator.PatternGuard.units_poly.comp (names.prod (const (encOut := W) [true,false]))
  have item : ComputableInPolyTime (fun p : Query × Triple => rowSeed p.1.2 p.2) (encPair Q T) C :=
    rowSeed_poly.comp ((fst Q T).snd'.prod (snd Q T))
  have rows := flatMapWithInput (f := fun (q : Query) t => rowSeed q.2 t) (fst encForm E) item
  exact listAppend' pins rows

theorem canFail_poly :
    ComputableInPolyTime (fun p : CNF Nat × Triple => canFail p.1 p.2) (encPair C T) B := by
  let t := snd C T
  have scope := cons' t.fst' (cons' t.snd'.fst' (cons' t.snd'.snd' (const ([] : List Nat))))
  have proxy (w : List Bool) := Separator.PatternGuard.viable_poly.comp ((fst C T).prod
    (scope.prod (const (encOut := W) w)))
  exact bool_or' (proxy [false,true,true]) (proxy [true,false,false])

private theorem keep_poly :
    ComputableInPolyTime (fun p : (Ports.Ends × CNF Nat) × Triple => keep p.1.1 p.1.2 p.2)
      (encPair K T) B := by
  let q := fst K T
  let r := snd K T
  have narrow := Separator.GroundRows.rowReport_poly.comp (q.fst'.prod r)
  have wide := canFail_poly.comp (q.snd'.prod r)
  have choose := optionElimWithInput (body := fun (_ : (Ports.Ends × CNF Nat) × Triple) (_ : CNF Nat) => true)
    narrow wide (const true)
  exact choose.of_enc_eq (fun p => by cases h : Separator.GroundRows.rowReport p.1.1 p.2 <;> simp [keep,h])

theorem trim_poly : ComputableInPolyTime trim Q Q := by
  let p := fst A T
  let info := p.fst'.snd'.prod p.snd'
  have item : ComputableInPolyTime (fun p : (Query × CNF Nat) × Triple => keep p.1.1.2 p.1.2 p.2)
      (encPair A T) B := keep_poly.comp (info.prod (snd A T))
  have selected := filterWithInput (test := fun (q : Query × CNF Nat) t => keep q.1.2 q.2 t)
    (fst Q C).fst' item
  exact (selected.prod (fst Q C).snd').comp (id'.prod seed_poly)

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q O := by
  have factored := (Components.solve_poly cap).comp trim_poly
  have race := Race.solve_poly.comp ((const (encOut := U) cap).prod id')
  have good := (optionSome B).comp (snd Q B)
  have check := optionElimWithInput (body := fun (_ : Query) (b : Bool) => some b) factored race good
  exact check.of_enc_eq (fun q => by cases h : Components.solve cap (trim q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim
