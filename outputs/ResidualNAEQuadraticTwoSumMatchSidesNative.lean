import ResidualNAEQuadraticTwoSumMatchSides
import ResidualNAEQuadraticTwoSumMatchBlocksNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 650000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

abbrev sidesCode := encList rosterCode
abbrev anchorCode := encPair keyCode (encPair keyCode keyCode)

private abbrev K := keyCode
private abbrev Ks := rosterCode
private abbrev Ss := sidesCode
private abbrev A := anchorCode
private abbrev As := encList A
private abbrev D := sourceCode
private abbrev I := encIntBin

theorem dedup_poly {α : Type} [BEq α] [LawfulBEq α] (e : α ↪ List Bool)
    (compare : ComputableInPolyTime (fun p : α × α => p.1 == p.2) (encPair e e) encBool) :
    ComputableInPolyTime (List.eraseDups (α := α)) (encList e) (encList e) := by
  let S := encList e
  let l := (fst (encPair S e) e).snd'
  let r := snd (encPair S e) e
  exact eraseDupsByWithInput (r := fun (_ : List α) p q => p == q) id' (compare.comp (l.prod r))

theorem small_sides_poly : ComputableInPolyTime smallSides Ks Ss := by
  let one := map (cons' (id' (encIn := K)) (const []))
  let x := (fst (encPair Ks K) K).snd'
  let y := snd (encPair Ks K) K
  let two := cons' x (cons' y (const []))
  let pairs := mapWithInput (f := fun (d : List Key × Key) (q : Key) => [d.2,q]) (fst Ks K) two
  let rows := flatMapWithInput (f := fun (ps : List Key) (p : Key) => ps.map (fun q => [p,q])) id' pairs
  exact listAppend' (listAppend' (const (encOut := Ss) [[]]) one) rows

private abbrev Seed := (List Key × Key) × Key
private abbrev Q := encPair (encPair Ks K) K

private theorem anchor_row_poly : ComputableInPolyTime (fun p : Seed =>
    (p.1.1.filter fun c => (p.1.2 != p.2) && (p.1.2 != c) && (p.2 != c)).map
      (fun c => (p.1.2,p.2,c))) Q As := by
  let env := fst Q K
  let a := env.fst'.snd'
  let b := env.snd'
  let c := snd Q K
  let ab := bool_not.comp (beq a b)
  let ac := bool_not.comp (beq a c)
  let bc := bool_not.comp (beq b c)
  let keep := filterWithInput (test := fun (p : Seed) (c : Key) =>
    (p.1.2 != p.2) && (p.1.2 != c) && (p.2 != c))
    (fst (encPair Ks K) K).fst' (bool_and' (bool_and' ab ac) bc)
  exact mapWithInput (f := fun (p : Seed) (c : Key) => (p.1.2,p.2,c)) keep (a.prod (b.prod c))

private theorem anchors_poly : ComputableInPolyTime anchors Ks As := by
  have outer := flatMapWithInput (f := fun (d : List Key × Key) (b : Key) =>
    (d.1.filter fun c => (d.2 != b) && (d.2 != c) && (b != c)).map (fun c => (d.2,b,c)))
    (fst Ks K) anchor_row_poly
  exact flatMapWithInput (f := fun (ps : List Key) (a : Key) =>
    ps.flatMap fun b => (ps.filter fun c => (a != b) && (a != c) && (b != c)).map (fun c => (a,b,c)))
    id' outer

private abbrev Trial := ((List Coupling × List Key) × Anchor) × Int
private abbrev T := encPair (encPair D A) I

private theorem classify_poly : ComputableInPolyTime (fun p : Trial =>
    classify p.1.1.1 p.1.1.2 p.1.2 p.2) T Ks := by
  let q := fst T K
  let v := snd T K
  let vs := q.fst'.snd'
  let a := vs.fst'
  let b := vs.snd'.fst'
  let c := vs.snd'.snd'
  let w := q.snd'
  let es := q.fst'.fst'.fst'
  let az := bias_read_poly.comp (es.prod (a.prod v))
  let bz := bias_read_poly.comp (es.prod (b.prod v))
  let cz := bias_read_poly.comp (es.prod (c.prod v))
  let pa := beq az w
  let pb := beq bz w
  let pc := beq cz w
  let vote := bool_or' (bool_or' (bool_and' pa pb) (bool_and' pa pc)) (bool_and' pb pc)
  let seed := bool_or' (bool_or' (beq v a) (beq v b)) (beq v c)
  exact filterWithInput (test := fun (p : Trial) (k : Key) =>
    (k == p.1.2.1) || (k == p.1.2.2.1) || (k == p.1.2.2.2) ||
      majority (bias p.1.1.1 p.1.2.1 k == p.2) (bias p.1.1.1 p.1.2.2.1 k == p.2)
        (bias p.1.1.1 p.1.2.2.2 k == p.2)) (fst (encPair D A) I).fst'.snd'
    (bool_or' seed vote)

private theorem anchor_sides_poly : ComputableInPolyTime (fun p : (List Coupling × List Key) × Anchor =>
    anchorSides p.1.1 p.1.2 p.2) (encPair D A) Ss := by
  let base := id' (encIn := encPair D A)
  let es := (fst D A).fst'
  let a := (snd D A).fst'
  let b := (snd D A).snd'.fst'
  let c := (snd D A).snd'.snd'
  let ab := bias_read_poly.comp (es.prod (a.prod b))
  let ac := bias_read_poly.comp (es.prod (a.prod c))
  let first := classify_poly.comp (base.prod ab)
  let second := classify_poly.comp (base.prod ac)
  exact cons' first (cons' second (const []))

theorem large_sides_poly : ComputableInPolyTime (fun p : List Coupling × List Key =>
    largeSides p.1 p.2) D Ss := by
  have generated := flatMapWithInput (f := fun (p : List Coupling × List Key) (abc : Anchor) =>
    anchorSides p.1 p.2 abc) (anchors_poly.comp (snd rowsCode Ks)) anchor_sides_poly
  exact (dedup_poly Ks (beq (fst Ks Ks) (snd Ks Ks))).comp generated

#print axioms small_sides_poly
#print axioms large_sides_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match
