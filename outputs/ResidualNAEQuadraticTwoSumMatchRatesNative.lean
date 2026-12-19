import ResidualNAEQuadraticTwoSumMatchRates
import ResidualNAEQuadraticTwoSumMatchSidesNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 650000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev K := keyCode
private abbrev Ks := rosterCode
private abbrev W := rowsCode
private abbrev D := sourceCode
private abbrev L := layoutCode
private abbrev Os := encOption L
private abbrev Ls := encList L
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev C := encPair D Ks
private abbrev Input := (List Coupling × List Key) × List Key
private abbrev T := encPair C K

private theorem weight_row_poly (a b : Bool) :
    ComputableInPolyTime (fun p : Input × Key => (p.1.1.2.filter fun q =>
      (q != p.2) && bucketTest a b (p.1.2.contains p.2) (p.1.2.contains q)).map (bias p.1.1.1 p.2))
    T Is := by
  let f := fst T K
  let p := f.snd'
  let q := snd T K
  let containsP := contains f.fst'.snd' p
  let containsQ := contains f.fst'.snd' q
  let ap := beq (const a) containsP
  let bp := beq (const b) containsP
  let aq := beq (const a) containsQ
  let bq := beq (const b) containsQ
  let vote := bool_or' (bool_and' ap bq) (bool_and' aq bp)
  let ne := bool_not.comp (beq q p)
  let list := (fst C K).fst'.snd'
  have kept := filterWithInput (test := fun (p : Input × Key) (q : Key) =>
    (q != p.2) && bucketTest a b (p.1.2.contains p.2) (p.1.2.contains q))
    list (bool_and' ne vote)
  let weight := bias_read_poly.comp (f.fst'.fst'.fst'.prod (p.prod q))
  exact mapWithInput (f := fun (p : Input × Key) (q : Key) => bias p.1.1.1 p.2 q) kept weight

private theorem weights_poly (a b : Bool) :
    ComputableInPolyTime (fun p : Input => weights p.1.1 p.1.2 p.2 a b) C Is := by
  let ps := (fst D Ks).snd'
  have raw := flatMapWithInput (f := fun (p : Input) (x : Key) =>
    (p.1.2.filter fun q => (q != x) && bucketTest a b (p.2.contains x) (p.2.contains q)).map (bias p.1.1 x))
    ps (weight_row_poly a b)
  exact (dedup_poly I (beq (fst I I) (snd I I))).comp (cons' (const 0) raw)

private abbrev Pools := List Key × (List Int × List Int × List Int)
private abbrev PoolCode := encPair Ks (encPair Is (encPair Is Is))

private theorem enumerate_poly : ComputableInPolyTime (fun p : Pools =>
    p.2.1.flatMap fun a => p.2.2.1.flatMap fun b => p.2.2.2.map fun c => (p.1,(a,b,c)))
    PoolCode Ls := by
  let A := encPair PoolCode I
  let B := encPair A I
  let env := fst B I
  let p := env.fst'.fst'
  let a := env.fst'.snd'
  let b := env.snd'
  let c := snd B I
  let output := p.fst'.prod (a.prod (b.prod c))
  let last := (fst A I).fst'.snd'.snd'.snd'
  have row := mapWithInput (f := fun (p : (Pools × Int) × Int) (c : Int) =>
    (p.1.1.1,(p.1.2,p.2,c))) last output
  let middles := (fst PoolCode I).snd'.snd'.fst'
  have band := flatMapWithInput (f := fun (p : Pools × Int) (b : Int) =>
    p.1.2.2.2.map (fun c => (p.1.1,(p.2,b,c)))) middles row
  exact flatMapWithInput (f := fun (p : Pools) (a : Int) =>
    p.2.2.1.flatMap (fun b => p.2.2.2.map (fun c => (p.1,(a,b,c)))))
    (snd Ks (encPair Is (encPair Is Is))).fst' band

theorem layouts_poly : ComputableInPolyTime (fun p : Input => layouts p.1.1 p.1.2 p.2) C Ls := by
  let aa := weights_poly true true
  let bb := weights_poly false false
  let cc := weights_poly true false
  exact enumerate_poly.comp ((snd D Ks).prod (aa.prod (bb.prod cc)))

private theorem try_side_poly : ComputableInPolyTime (fun p : Input => trySide p.1.1 p.1.2 p.2)
    C Os := by
  let args := (fst C L).fst'.prod (snd C L)
  exact findWithInput (test := fun (p : Input) (l : Layout) => matching p.1.1 p.1.2 l)
    layouts_poly (matching_poly.comp args)

private theorem is_some_poly : ComputableInPolyTime (Option.isSome (α := Layout)) Os encBool := by
  refine (optionElimWithInput (body := fun (_ : Option Layout) (_ : Layout) => true)
    (id' (encIn := Os)) (const (encOut := encBool) false) (const true)).of_enc_eq ?_
  intro p
  cases p <;> rfl

private theorem first_via_find {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.find? (fun a => (f a).isSome)).elim none f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h,ih]

private theorem first_layout_poly : ComputableInPolyTime (fun p : (List Coupling × List Key) × List (List Key) =>
    firstLayout p.1.1 p.1.2 p.2) (encPair D sidesCode) Os := by
  let Base := encPair D sidesCode
  let run := try_side_poly.comp ((fst Base Ks).fst'.prod (snd Base Ks))
  let accepted := is_some_poly.comp run
  let pick := findWithInput (test := fun (p : (List Coupling × List Key) × List (List Key)) (side : List Key) =>
    (trySide p.1.1 p.1.2 side).isSome) (snd D sidesCode) accepted
  exact (optionElimWithInput (body := fun (p : (List Coupling × List Key) × List (List Key)) (side : List Key) =>
    trySide p.1.1 p.1.2 side) pick (const none) run).of_enc_eq (fun p =>
    congrArg Os (first_via_find (trySide p.1.1 p.1.2) p.2).symm)

theorem discover_poly : ComputableInPolyTime (fun p : List Coupling × List Key =>
    discover p.1 p.2) D Os := by
  let input := id' (encIn := D)
  let small := first_layout_poly.comp (input.prod (small_sides_poly.comp (snd W Ks)))
  let large := first_layout_poly.comp (input.prod large_sides_poly)
  let out := (optionSome L).comp (snd D L)
  refine (optionElimWithInput (body := fun (_ : List Coupling × List Key) (l : Layout) =>
    some l) small large out).of_enc_eq ?_
  intro p
  apply congrArg Os
  cases h : firstLayout p.1 p.2 (smallSides p.2) <;> simp [discover,h]

#print axioms layouts_poly
#print axioms discover_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match
