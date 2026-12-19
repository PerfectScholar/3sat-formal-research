import ResidualPositiveBoundary

namespace CanonicalResidual.PositiveBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SameScopeTrim (Names)
open BoundaryStates (majority)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ps := encList Ns
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption C
private abbrev Pr := encPair Ns Ns
private abbrev Tr := encPair Ns Pr

set_option maxHeartbeats 1600000

theorem names_poly : ComputableInPolyTime names Ps Ns :=
  (AutarkyProfile.dedup_poly N).comp (flatten N)

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem triple_cover_poly : ComputableInPolyTime
    (fun q : Packets × Names × Names × Names => covered q.1 (tri q.2.1 q.2.2.1 q.2.2.2))
      (encPair Ps Tr) B := by
  let Q := encPair Ps Tr
  let RQ := encPair Q Ns
  let input := (fst RQ N).fst'.snd'
  let v := snd RQ N
  let a := contains input.fst' v
  let b := contains input.snd'.fst' v
  let c := contains input.snd'.snd' v
  let maj := bool_or' (bool_or' (bool_and' a b) (bool_and' a c)) (bool_and' b c)
  have one : ComputableInPolyTime (fun q : (Packets × Names × Names × Names) × Names =>
      q.2.all (tri q.1.2.1 q.1.2.2.1 q.1.2.2.2)) RQ B :=
    allWithInput (test := fun (q : (Packets × Names × Names × Names) × Names) v =>
      tri q.1.2.1 q.1.2.2.1 q.1.2.2.2 v) (snd Q Ns) maj
  exact anyWithInput (test := fun (q : Packets × Names × Names × Names) p =>
    p.all (tri q.2.1 q.2.2.1 q.2.2.2)) (fst Ps Tr) one

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem closed_poly : ComputableInPolyTime closed Ps B := by
  let X := encPair Ps Ns
  let Y := encPair X Ns
  let both := fst Y Ns
  let first := both.fst'
  let last := snd Y Ns
  let triple := first.snd'.prod (both.snd'.prod last)
  let data := first.fst'.prod triple
  let z := allWithInput (test := fun (q : (Packets × Names) × Names) p =>
    covered q.1.1 (tri q.1.2 q.2 p)) (fst X Ns).fst'
    (triple_cover_poly.comp data)
  let y := allWithInput (test := fun (q : Packets × Names) p =>
    q.1.all (fun t => covered q.1 (tri q.2 p t))) (fst Ps Ns) z
  exact allWithInput (test := fun (fs : Packets) x =>
    fs.all (fun y => fs.all (fun z => covered fs (tri x y z)))) id' y

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem positive_row_poly : ComputableInPolyTime (fun q : Packets × Clause Nat => positiveRow q.1 q.2)
    (encPair Ps R) B := by
  let Q := encPair Ps R
  let Y := encPair Q Ns
  let row := snd Ps R
  let pos := allWithInput (test := fun (_ : Packets × Clause Nat) (l : Literal Nat) => l.2)
    row (snd Q L).snd'
  let hit := contains (fst Y L).snd' (snd Y L).fst'
  let one := anyWithInput (test := fun (q : (Packets × Clause Nat) × Names) l => q.2.contains l.1)
    (fst Q Ns).snd' hit
  let every := allWithInput (test := fun (q : Packets × Clause Nat) p =>
    q.2.any (fun l => p.contains l.1)) (fst Ps R) one
  exact bool_and' pos every

theorem hull_poly : ComputableInPolyTime hull Ps C := by
  let rows := PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp names_poly
  exact filterWithInput (test := fun (p : Packets) r => positiveRow p r) rows positive_row_poly

theorem compile_poly : ComputableInPolyTime compile Ps O :=
  closed_poly.ite ((optionSome C).comp hull_poly) (const (encOut := O) none)

end CanonicalResidual.PositiveBoundary
