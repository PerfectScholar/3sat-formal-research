import ResidualColourTileKeys
import ResidualColourApexFoldNative

namespace CanonicalResidual.ColourApexFold.TileKeys

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
abbrev encPorts := encPair N N
abbrev encNetwork := encPair V (encList encPorts)
abbrev encCounts := encPair N (encPair N N)
abbrev encKey := encPair encCounts N
abbrev encKeys := encList (encPair N encKey)

private abbrev H := encNetwork
private abbrev E := encPorts
private abbrev C := encCounts
private abbrev T := encList (encPair N C)

set_option maxHeartbeats 550000

theorem lookup_poly {α : Type} (enc : α ↪ List Bool) (fallback : α) :
    ComputableInPolyTime (fun p : List (Nat × α) × Nat => lookup fallback p.1 p.2)
      (encPair (encList (encPair N enc)) N) enc := by
  let row := encPair N enc
  let table := encList row
  let input := encPair table N
  let q := fst input row
  let r := snd input row
  let opts := findWithInput (test := fun (p : List (Nat × α) × Nat) r => r.1 == p.2)
    (fst table N) (beq r.fst' q.snd')
  let defaultRow := (snd table N).prod (const (encOut := enc) fallback)
  exact (optionGetDWithInput opts defaultRow).snd'

private theorem neighbour_sum_poly {α : Type} {enc : α ↪ List Bool} {frame : α → Graph × Nat}
    {weight : α × Nat → Nat} (graphAndVertex : ComputableInPolyTime frame enc (encPair H N))
    (weights : ComputableInPolyTime weight (encPair enc N) N) :
    ComputableInPolyTime (fun a => neighbourSum (frame a).1 (frame a).2 (fun y => weight (a,y))) enc N := by
  let ctx := graphAndVertex.comp (fst enc N)
  let vertex := snd enc N
  let approx := adjacent_poly.comp (ctx.fst'.prod (ctx.snd'.prod vertex))
  let all := graphAndVertex.fst'.fst'
  have linked := filterWithInput (test := fun a y => adjacent (frame a).1 (frame a).2 y) all approx
  exact binary_sum.comp (mapWithInput (f := fun a y => weight (a,y)) linked weights)

private theorem seedValue_poly : ComputableInPolyTime (fun p : Edge × Nat => seedValue p.1 p.2) (encPair E N) C := by
  let q := fst E N
  let x := snd E N
  let one := const (encIn := encPair E N) (encOut := N) 1
  let none := const (encIn := encPair E N) (encOut := N) 0
  let a := (beq x q.fst').ite one none
  let b := (beq x q.snd').ite one none
  exact (a.prod (b.prod one)).of_enc_eq (fun p => by simp only [seedValue,beq_iff_eq])

theorem seed_poly : ComputableInPolyTime (fun p : Graph × Edge => seed p.1 p.2) (encPair H E) T := by
  let q := fst (encPair H E) N
  let x := snd (encPair H E) N
  let value := seedValue_poly.comp (q.snd'.prod x)
  exact mapWithInput (f := fun (p : Graph × Edge) x => (x,seedValue p.2 x)) (fst H E).fst' (x.prod value)

attribute [local irreducible] lookup neighbourSum in
private theorem nextValue_poly : ComputableInPolyTime
    (fun p : (Graph × Table) × Nat => nextValue p.1.1 p.1.2 p.2) (encPair (encPair H T) N) C := by
  let input := encPair (encPair H T) N
  let q := fst input N
  let y := snd input N
  let read := (lookup_poly C zero).comp (q.fst'.snd'.prod y)
  let vertex := (fst (encPair H T) N).fst'.prod (snd (encPair H T) N)
  let a := neighbour_sum_poly vertex read.fst'
  let b := neighbour_sum_poly vertex read.snd'.fst'
  let c := neighbour_sum_poly vertex read.snd'.snd'
  exact a.prod (b.prod c)

attribute [local irreducible] nextValue in
theorem tick_poly : ComputableInPolyTime (fun p : Graph × Table => tick p.1 p.2) (encPair H T) T := by
  let x := snd (encPair H T) N
  exact mapWithInput (f := fun (p : Graph × Table) x => (x,nextValue p.1 p.2 x))
    (fst H T).fst' (x.prod nextValue_poly)

attribute [local irreducible] tick in
private theorem twice_poly : ComputableInPolyTime (fun p : Graph × Table => twice p.1 p.2) (encPair H T) T :=
  tick_poly.comp ((fst H T).prod tick_poly)

attribute [local irreducible] lookup neighbourSum in
private theorem keyValue_poly : ComputableInPolyTime
    (fun p : (Graph × Table × Table) × Nat => keyValue p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair (encPair H (encPair T T)) N) encKey := by
  let frame := encPair H (encPair T T)
  let input := encPair frame N
  let p := fst frame N
  let q := fst input N
  let x := snd frame N
  let y := snd input N
  let four := (lookup_poly C zero).comp (p.snd'.snd'.prod x)
  let two := (lookup_poly C zero).comp (q.fst'.snd'.fst'.prod y)
  let count := two.snd'.snd'
  let vertex := p.fst'.prod x
  exact four.prod (neighbour_sum_poly vertex (binary_mul' count count))

private theorem tabulate_poly : ComputableInPolyTime (fun p : Graph × Table × Table =>
    p.1.1.map fun x => (x,keyValue p.1 p.2.1 p.2.2 x)) (encPair H (encPair T T)) encKeys := by
  let x := snd (encPair H (encPair T T)) N
  exact mapWithInput (f := fun (p : Graph × Table × Table) x => (x,keyValue p.1 p.2.1 p.2.2 x))
    (fst H (encPair T T)).fst' (x.prod keyValue_poly)

attribute [local irreducible] twice seed keyValue in
theorem keys_poly : ComputableInPolyTime (fun p : Graph × Edge => keys p.1 p.2) (encPair H E) encKeys := by
  let g := fst H E
  let two := twice_poly.comp (g.prod seed_poly)
  let same := fst H T
  let payload := same.prod ((snd H T).prod twice_poly)
  exact tabulate_poly.comp (payload.comp (g.prod two))

end CanonicalResidual.ColourApexFold.TileKeys
