import ModThreeResidueProductDominance
import ModThreeResidueStableHardNative

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Glue (Cell encCell)

set_option maxHeartbeats 8200000
set_option maxRecDepth 23500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev E := encElem
private abbrev K := encPair N N
private abbrev S := encPair B K
private abbrev V := encSum N S
private abbrev W := encPair B encCell
private abbrev Q := encPair (encList (encPair V E)) E
private abbrev C := encList encCell
private abbrev WS := encList W
private abbrev L := encPair V B
private abbrev R := encList L
private abbrev H := encList R

abbrev encInput := encPair (encList Q) H

private theorem first_port : ComputableInPolyTime Cell.x encCell N :=
  Glue.encCell_x_polyTime (id' (encIn := encCell))

private theorem second_port : ComputableInPolyTime Cell.y encCell N :=
  Glue.encCell_y_polyTime (id' (encIn := encCell))

private theorem third_port : ComputableInPolyTime Cell.z encCell N :=
  Glue.encCell_z_polyTime (id' (encIn := encCell))

private theorem residue : ComputableInPolyTime Cell.pole encCell E :=
  Glue.encCell_pole_polyTime (id' (encIn := encCell))

theorem orientations_poly : ComputableInPolyTime orientations encCell WS := by
  let pos := (const (encOut := B) true).prod (id' (encIn := encCell))
  let neg := (const (encOut := B) false).prod (id' (encIn := encCell))
  let justPos := cons' pos (const [])
  let justNeg := cons' neg (const [])
  let together := cons' pos justNeg
  exact (beq residue (const 0)).ite together ((beq residue (const 1)).ite justPos justNeg) |>.of_enc_eq
    (fun c => by by_cases h0 : c.pole = 0 <;> by_cases h1 : c.pole = 1 <;> simp [orientations,h0,h1])

private theorem names_poly : ComputableInPolyTime names W (encList S) := by
  let source := fst W K
  let k := snd W K
  exact mapWithInput (f := fun (p : Plan) k => (p.1,k))
    (ports_poly.comp (snd B encCell)) (source.fst'.prod k)

private theorem plans_poly : ComputableInPolyTime (fun cs : List Cell => cs.flatMap orientations) C WS :=
  flatMapWithInput (f := fun (_ : List Cell) c => orientations c) id' (orientations_poly.comp (snd C encCell))

theorem table_poly : ComputableInPolyTime table C (encList S) := by
  have collect : ComputableInPolyTime (fun ps : List Plan => ps.flatMap names) WS (encList S) :=
    flatMapWithInput (f := fun (_ : List Plan) p => names p) id' (names_poly.comp (snd WS W))
  exact (CanonicalResidual.AutarkyProfile.dedup_poly S).comp (collect.comp plans_poly)

theorem equation_poly : ComputableInPolyTime equation W Q := by
  have cf : ComputableInPolyTime (fun p : Bool × F => coefficient p.1 p.2) (encPair B E) E :=
    .of_finite _
  have rf : ComputableInPolyTime (fun p : Bool × F => right p.1 p.2) (encPair B E) E :=
    .of_finite _
  let sign := fst B encCell
  let c := snd B encCell
  let x := first_port.comp c
  let y := second_port.comp c
  let z := third_port.comp c
  let p := sign.prod (residue.comp c)
  let tx := ((sumInl N S).comp x).prod (cf.comp p)
  let ty := ((sumInl N S).comp y).prod (cf.comp p)
  let tz := ((sumInl N S).comp z).prod (cf.comp p)
  let txy := ((sumInr N S).comp (sign.prod (Board.key_poly.comp (x.prod y)))).prod (const (encOut := E) (2 : F))
  let txz := ((sumInr N S).comp (sign.prod (Board.key_poly.comp (x.prod z)))).prod (const (encOut := E) (2 : F))
  let tyz := ((sumInr N S).comp (sign.prod (Board.key_poly.comp (y.prod z)))).prod (const (encOut := E) (2 : F))
  exact (cons' tx (cons' ty (cons' tz (cons' txy (cons' txz (cons' tyz (const []))))))).prod (rf.comp p)

theorem upper_clauses_poly : ComputableInPolyTime upperClauses S H := by
  let sign := fst B K
  let k := snd B K
  let dep := (sumInr N S).prod (const (encOut := B) false)
  let left := ((sumInl N S).comp k.fst').prod sign
  let right := ((sumInl N S).comp k.snd').prod sign
  exact cons' (cons' dep (cons' left (const []))) (cons' (cons' dep (cons' right (const []))) (const []))

theorem compile_poly : ComputableInPolyTime compile C encInput := by
  have side : ComputableInPolyTime (fun ts : List SignedKey => ts.flatMap upperClauses) (encList S) H :=
    flatMapWithInput (f := fun (_ : List SignedKey) k => upperClauses k) id'
      (upper_clauses_poly.comp (snd (encList S) S))
  exact ((map equation_poly).comp plans_poly).prod (side.comp table_poly)

abbrev BoundaryTable := List (Nat × Bool)

def lookup (values : BoundaryTable) (i : Nat) : Bool :=
  ((values.find? fun p => p.1 == i).map Prod.snd).getD false

def roundedReads (values : BoundaryTable) (ks : List SignedKey) : List (SignedKey × Bool) :=
  ks.map fun k => (k,lift (lookup values) (.inr k))

private abbrev A := encPair N B
private abbrev AS := encList A

private theorem lookup_poly :
    ComputableInPolyTime (fun p : BoundaryTable × Nat => lookup p.1 p.2) (encPair AS N) B := by
  let query := snd AS N
  let i := fst N A
  let item := snd N A
  let found := findWith (test := fun (p : Nat × (Nat × Bool)) => p.2.1 == p.1)
    (beq item.fst' i) query (fst AS N)
  let value := optionMapWithInput (f := fun (_ : BoundaryTable × Nat) p => p.2) found
    (snd (encPair AS N) A).snd'
  exact optionGetDWithInput value (const false)

theorem rounded_reads_poly :
    ComputableInPolyTime (fun q : BoundaryTable × List SignedKey => roundedReads q.1 q.2)
      (encPair AS (encList S)) (encList (encPair S B)) := by
  let incoming := encPair AS (encList S)
  let q := fst incoming S
  let k := snd incoming S
  let l := lookup_poly.comp (q.fst'.prod k.snd'.fst')
  let r := lookup_poly.comp (q.fst'.prod k.snd'.snd')
  have read : ComputableInPolyTime (fun t : Bool × Bool => view t.1 t.2) (encPair B B) B :=
    .of_finite _
  let a := read.comp (k.fst'.prod l)
  let b := read.comp (k.fst'.prod r)
  have flag : ComputableInPolyTime
      (fun p : (BoundaryTable × List SignedKey) × SignedKey =>
        view p.2.1 (lookup p.1.1 p.2.2.1) && view p.2.1 (lookup p.1.1 p.2.2.2))
      (encPair incoming S) B := bool_and' a b
  exact mapWithInput
    (f := fun (p : BoundaryTable × List SignedKey) (key : SignedKey) => (key,lift (lookup p.1) (.inr key)))
    (snd AS (encList S)) (k.prod flag)

theorem P_eq_NP_of_compiled_solver (d : Input → Bool) (cost : ComputableInPolyTime d encInput B)
    (correct : ∀ cs : List Cell,d (compile cs) = true ↔ ∃ a : Name → Bool,Models (compile cs) a)
    {α : Type} (enc : α ↪ List Bool) : Cslib.Complexity.P enc = NP enc := by
  apply Glue.StableHard.P_eq_NP_of_stalled (d ∘ compile) (cost.comp compile_poly)
  intro cs _
  exact ((correct cs).trans (compile_exact cs)).trans
    (exists_congr fun a => (Glue.Alias.models_accepts cs a).symm)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance
