import ResidualColourPairedRetraction

namespace CanonicalResidual.ColourApexFold.PairedRetraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TerminalPadding.PairBank.Choice

private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es
private abbrev I := encPair G Es
private abbrev Bs := encPair B B
private abbrev L := encPair N B
private abbrev Row := encList L
private abbrev F := encPair I E
private abbrev A := encPair Es V
private abbrev J := encPair G A
private abbrev O := encOption G

set_option maxHeartbeats 950000

theorem options_poly : ComputableInPolyTime (fun p : List Edge × Nat => options p.1 p.2) (encPair Es N) E := by
  let base := fst (encPair Es N) E
  let e := snd (encPair Es N) E
  let side := bool_or' (beq e.fst' base.snd') (beq e.snd' base.snd')
  let pick := findWithInput (test := fun (p : List Edge × Nat) e => covers e p.2) (fst Es N) side
  exact optionGetDWithInput pick ((snd Es N).prod (snd Es N))

private theorem endpoint_poly : ComputableInPolyTime (fun p : Edge × Bool => endpoint p.1 p.2) (encPair E B) N :=
  (snd E B).ite (fst E B).snd' (fst E B).fst'

theorem selected_names_poly : ComputableInPolyTime
    (fun p : (List Edge × List Nat) × Nat => select p.1.1 p.1.2.contains p.2) (encPair A N) N := by
  let context := fst A N
  let pair := options_poly.comp (context.fst'.prod (snd A N))
  exact endpoint_poly.comp (pair.prod (contains context.snd' pair.fst'))

private theorem excluded_poly : ComputableInPolyTime (fun p : (Input × Edge) × (Bool × Bool) => excluded p.1.1 p.1.2 p.2)
    (encPair F Bs) encCNF := by
  let f := fst F Bs
  let b := snd F Bs
  let g := f.fst'.fst'
  let pairs := f.fst'.snd'
  let left := options_poly.comp (pairs.prod f.snd'.fst')
  let right := options_poly.comp (pairs.prod f.snd'.snd')
  let a := endpoint_poly.comp (left.prod b.fst')
  let z := endpoint_poly.comp (right.prod b.snd')
  let edge := adjacent_poly.comp (g.prod (a.prod z))
  let first := left.fst'.prod (bool_not.comp b.fst')
  let second := right.fst'.prod (bool_not.comp b.snd')
  let row := cons' first (cons' second (const (encOut := Row) []))
  exact edge.ite (const []) (cons' row (const []))

private theorem rows_poly : ComputableInPolyTime (fun p : Input × Edge => rows p.1 p.2) F encCNF :=
  flatMapWithInput (f := fun (p : Input × Edge) b => excluded p.1 p.2 b)
    (const (encOut := encList Bs) bits) excluded_poly

theorem clauses_poly : ComputableInPolyTime clauses I encCNF :=
  flatMapWithInput (f := fun (q : Input) e => rows q e) (fst G Es).snd' rows_poly

private theorem params_poly : ComputableInPolyTime (fun q : Input => (q.1,q.2,assignment q)) I J :=
  (fst G Es).prod ((snd G Es).prod (BinaryFrameMonomials.center_poly.comp clauses_poly))

private theorem realized_poly : ComputableInPolyTime
    (fun p : (Graph × List Edge × List Nat) × Nat => select p.1.2.1 p.1.2.2.contains p.2) (encPair J N) N :=
  selected_names_poly.comp ((fst J N).snd'.prod (snd J N))

private theorem fixed_poly : ComputableInPolyTime
    (fun p : Graph × List Edge × List Nat => fixed p.1 (select p.2.1 p.2.2.contains)) J V :=
  filterWithInput (test := fun (p : Graph × List Edge × List Nat) v => select p.2.1 p.2.2.contains v == v)
    (fst G A).fst' (beq realized_poly (snd J N))

private theorem closes_poly : ComputableInPolyTime
    (fun p : Graph × List Edge × List Nat => closes p.1 (select p.2.1 p.2.2.contains)) J B :=
  allWithInput (test := fun (p : Graph × List Edge × List Nat) v =>
    (fixed p.1 (select p.2.1 p.2.2.contains)).contains (select p.2.1 p.2.2.contains v))
    (fst G A).fst' (contains (fixed_poly.comp (fst J N)) realized_poly)

attribute [local irreducible] ComputableInPolyTime encPair encList encOption in
theorem try_fold_poly : ComputableInPolyTime tryFold I O := by
  let live := fst G A
  let kept := fixed_poly
  let small := binary_lt' (length_list_binary' kept) (length_list_binary' live.fst')
  let test := bool_and' closes_poly small
  let output := (optionSome G).comp (induce_poly.comp (live.prod kept))
  have proceed : ComputableInPolyTime (fun q : Input =>
      let f := selectedMap q
      let ns := fixed q.1 f
      if closes q.1 f && decide (ns.length < q.1.1.length) then some (induce q.1 ns) else none) I O :=
    (test.ite output (const (encOut := O) none)).comp params_poly
  exact (TwoSAT.computableInPolyTime_solve.comp clauses_poly).ite proceed (const none)

end CanonicalResidual.ColourApexFold.PairedRetraction
