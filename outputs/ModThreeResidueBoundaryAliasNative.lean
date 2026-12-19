import ModThreeResidueBoundaryAliasSolve

/-! All names stay binary. The implication table is over emitted
variables, with no scan up to the magnitude of a name. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

set_option maxHeartbeats 1200000
set_option maxRecDepth 20700
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev E := encElem
private abbrev B := encBool
private abbrev CE := encCell
private abbrev CS := encList CE
private abbrev NS := encList N
private abbrev P := encPair N N
private abbrev K := encPair N P
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R
private abbrev O := GuardImplicationTable.encOracle
private abbrev Q := encPair O NS

private theorem xp : ComputableInPolyTime Cell.x CE N := by fun_prop
private theorem yp : ComputableInPolyTime Cell.y CE N := by fun_prop
private theorem zp : ComputableInPolyTime Cell.z CE N := by fun_prop
private theorem pp : ComputableInPolyTime Cell.pole CE E := by fun_prop

private theorem order_poly :
    ComputableInPolyTime (fun a : Nat × Nat => order a.1 a.2) P P := by
  let x := fst N N
  let y := snd N N
  exact ((binary_le' x y).ite id' (y.prod x)).of_enc_eq (fun a => by
    by_cases h : a.1 ≤ a.2 <;> simp [order,h])

private theorem key_poly : ComputableInPolyTime key CE K := by
  let first := order_poly.comp (xp.prod yp)
  let tailOrder := order_poly.comp (first.snd'.prod zp)
  let headOrder := order_poly.comp (first.fst'.prod tailOrder.fst')
  exact headOrder.fst'.prod (headOrder.snd'.prod tailOrder.snd')

private theorem phase_poly : ComputableInPolyTime
    (fun a : F × F => (a.1 == 1 && a.2 == 2) || (a.1 == 2 && a.2 == 1))
    (encPair E E) B := .of_finite _

attribute [local irreducible] key in
theorem matched_poly :
    ComputableInPolyTime (fun a : Cell × Cell => matched a.1 a.2) (encPair CE CE) B := by
  let x := fst CE CE
  let y := snd CE CE
  let phases := phase_poly.comp ((pp.comp x).prod (pp.comp y))
  let eq := beq (key_poly.comp x) (key_poly.comp y)
  exact bool_and' phases eq

private theorem links_poly :
    ComputableInPolyTime (fun a : Nat × Nat => link a.1 a.2) P C := by
  let x := fst N N
  let y := snd N N
  let first := cons' (x.prod (const (encOut := B) false)) (cons' (y.prod (const (encOut := B) true)) (const []))
  let second := cons' (y.prod (const (encOut := B) false)) (cons' (x.prod (const (encOut := B) true)) (const []))
  exact cons' first (cons' second (const []))

private theorem ties_poly :
    ComputableInPolyTime (fun a : List Cell × Cell => ties a.1 a.2) (encPair CS CE) C := by
  let I := encPair CS CE
  let input := fst I CE
  let d := snd I CE
  have hit : ComputableInPolyTime (fun a : List Cell × Cell => a.1.any (matched a.2)) I B :=
    anyWithInput (encIn := I) (encA := CE)
      (test := fun (a : List Cell × Cell) (c : Cell) => matched a.2 c)
      (fst CS CE) (matched_poly.comp (input.snd'.prod d))
  let src := snd CS CE
  let x := xp.comp src
  let y := yp.comp src
  let z := zp.comp src
  exact hit.ite (listAppend' (links_poly.comp (x.prod y)) (links_poly.comp (x.prod z))) (const [])

theorem core_poly : ComputableInPolyTime core CS C :=
  flatMapWithInput (encIn := CS) (encA := CE) (encB := R) (f := ties) id' ties_poly

private theorem ports_poly : ComputableInPolyTime ports CE NS :=
  cons' xp (cons' yp (cons' zp (const [])))

theorem labels_poly : ComputableInPolyTime labels CS NS :=
  flatMapWithInput (encIn := CS) (encA := CE) (encB := N)
    (f := fun (_ : List Cell) c => ports c) id' (ports_poly.comp (snd CS CE))

theorem frame_poly : ComputableInPolyTime frame CS Q :=
  (GuardImplicationTable.build_poly.comp core_poly).prod labels_poly

private theorem positive_related_poly :
    ComputableInPolyTime (fun a : (GuardImplicationTable.Oracle × Nat) × Nat =>
      Backbone.related a.1.1 a.1.2 (a.2,true)) (encPair (encPair O N) N) B := by
  let src := fst (encPair O N) N
  let x := src.snd'.prod (const (encOut := B) true)
  let y := (snd (encPair O N) N).prod (const (encOut := B) true)
  let forward := GuardImplicationTable.precedes_poly.comp (src.fst'.prod (x.prod y))
  let backward := GuardImplicationTable.precedes_poly.comp (src.fst'.prod (y.prod x))
  exact bool_and' forward backward

attribute [local irreducible] Backbone.related in
theorem root_poly :
    ComputableInPolyTime root (encPair Q N) N := by
  let copy := fst Q N
  let i := snd Q N
  let opts := findWith positive_related_poly (copy.fst'.prod i) copy.snd'
  exact optionGetDWithInput opts i

attribute [local irreducible] root in
theorem remap_poly :
    ComputableInPolyTime (fun a : (GuardImplicationTable.Oracle × List Nat) × Cell => remap a.1 a.2)
      (encPair Q CE) CE := by
  let input := fst Q CE
  let cell := snd Q CE
  let x := root_poly.comp (input.prod (xp.comp cell))
  let y := root_poly.comp (input.prod (yp.comp cell))
  let z := root_poly.comp (input.prod (zp.comp cell))
  let pole := pp.comp cell
  have make : ComputableInPolyTime (fun a : Nat × Nat × Nat × F => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩ : Cell))
      (encPair N (encPair N (encPair N E))) CE := by fun_prop
  exact make.comp (x.prod (y.prod (z.prod pole)))

attribute [local irreducible] remap frame in
theorem normalize_poly : ComputableInPolyTime normalize CS CS :=
  mapWith remap_poly frame_poly id'

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias
