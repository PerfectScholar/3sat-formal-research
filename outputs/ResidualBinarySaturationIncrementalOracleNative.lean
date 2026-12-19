import ResidualBinarySaturationIncrementalQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

namespace CanonicalResidual.LocalBinary.Incremental

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable
  (Rows Oracle encRows encOracle path path_poly read read_poly build build_poly)

set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev A := encPair L L
private abbrev As := encList A
private abbrev D := encRows
private abbrev O := encOracle
private abbrev E := encPair L R

private theorem neg_poly : ComputableInPolyTime (fun l : Lit => l.negate) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem getAt_poly (i : Nat) : ComputableInPolyTime (fun (r : Clause Nat) => r.getD i (0,false)) R L := by
  simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput id' (const i) (0,false))

def tableBits (dom : Clause Nat) : Nat :=
  (R dom).length * (6 * (R dom).length + 3)

theorem tableBits_poly : PolyBounded (fun dom : Clause Nat => (R dom).length) tableBits :=
  PolyBounded.self.mul ((PolyBounded.const 6 |>.mul .self).add (.const 3))

theorem shape_bits {dom : Clause Nat} {rows : Rows} (shape : Shape dom rows) :
    (D rows).length ≤ tableBits dom := by
  have each (e : Lit × Clause Nat) (he : e ∈ rows) : (E e).length ≤ 3 * (R dom).length + 1 := by
    have fit := shape.2 e he
    have left : (L e.1).length ≤ (R dom).length := length_le_encList_of_mem L fit.1
    have right : (R e.2).length ≤ (R dom).length := length_encList_sublist L fit.2
    rw [length_encPair]
    omega
  have width (xs : Clause Nat) : xs.length ≤ (encList L xs).length := by
    induction xs with
    | nil => simp
    | cons h tail ih =>
      have prev : tail.length ≤ (tail.map (fun a => 2 * (L a).length + 1)).sum := by
        simpa only [length_encList] using ih
      simp only [length_encList,List.length_cons,List.map_cons,List.sum_cons]
      omega
  have size := length_encList_le E rows each
  unfold tableBits
  apply size.trans
  have count := shape.1.trans (width dom)
  exact (Nat.mul_le_mul_right _ count).trans
    (Nat.mul_le_mul_left _ (by omega))

theorem update_poly :
    ComputableInPolyTime (fun p : (Clause Nat × Rows) × Arc => update p.1.1 p.1.2 p.2)
      (encPair (encPair R D) A) D := by
  let X := encPair (encPair R D) A
  let ctx := fst (encPair R D) A
  let edge := snd (encPair R D) A
  let old := ctx.snd'
  let letters := ctx.fst'
  have priorLink := path_poly.comp ((fst X L).fst'.snd'.prod ((snd X L).prod (fst X L).snd'.fst'))
  have pred := filterWithInput
    (test := fun (p : (Clause Nat × Rows) × Arc) l => path p.1.2 l p.2.1) letters priorLink
  have tail := cons' edge.snd' (read_poly.comp (old.prod edge.snd'))
  let P := encPair (encPair R D) (encPair R R)
  have pack : ComputableInPolyTime
      (fun p : (Clause Nat × Rows) × Arc => (p.1, p.1.1.filter (fun l => path p.1.2 l p.2.1),
        p.2.2 :: read p.1.2 p.2.2)) X P := ctx.prod (pred.prod tail)
  let entry := fst P L
  let x := snd P L
  let names := entry.fst'.fst'
  let matrix := entry.fst'.snd'
  have via := contains entry.snd'.fst' x
  have oldRow := cons' x (read_poly.comp (matrix.prod x))
  have joined := bool_or' (contains (oldRow.comp (fst (encPair P L) L)) (snd (encPair P L) L))
    (contains (fst (encPair P L) L).fst'.snd'.snd' (snd (encPair P L) L))
  have newRow := filterWithInput
    (test := fun (p : ((Clause Nat × Rows) × (Clause Nat × Clause Nat)) × Lit) y =>
      (p.2 :: read p.1.1.2 p.2).contains y || p.1.2.2.contains y) names joined
  have unchanged := filterWithInput (test := fun (p : ((Clause Nat × Rows) × (Clause Nat × Clause Nat)) × Lit) y =>
    path p.1.1.2 p.2 y) names (path_poly.comp ((fst (encPair P L) L).fst'.fst'.snd'.prod
      ((fst (encPair P L) L).snd'.prod (snd (encPair P L) L))))
  have one := x.prod (via.ite newRow unchanged)
  exact (mapWithInput (f := fun (p : (Clause Nat × Rows) × (Clause Nat × Clause Nat)) x =>
    (x,if p.2.1.contains x then
      p.1.1.filter (fun y => (x :: read p.1.2 x).contains y || p.2.2.contains y)
    else p.1.1.filter (path p.1.2 x))) (fst (encPair R D) (encPair R R)).fst' one).comp pack

theorem links_poly : ComputableInPolyTime links R As := by
  let a := getAt_poly 0
  let b := getAt_poly 1
  let forward := (neg_poly.comp a).prod b
  let backward := (neg_poly.comp b).prod a
  let unit := (neg_poly.comp a).prod a
  let size := length_list L
  have code := (decide_eq' size (const (encOut := encUnary) 1)).ite (cons' unit (const []))
    ((decide_eq' size (const (encOut := encUnary) 2)).ite (cons' forward (cons' backward (const []))) (const []))
  exact code.of_enc_eq (fun r => by rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩ <;> rfl)

theorem extend_poly :
    ComputableInPolyTime (fun p : (Clause Nat × Rows) × List Arc => extend p.1.1 p.1.2 p.2)
      (encPair (encPair R D) As) D := by
  let X := encPair (encPair R D) As
  let dom := (fst (encPair R D) As).fst'
  have step : ComputableInPolyTime (fun p : (Clause Nat × Rows) × Arc => update p.1.1 p.1.2 p.2)
      (encPair (encPair R D) A) D := update_poly
  have cap : PolyBounded (fun p : (Clause Nat × Rows) × List Arc => (X p).length)
      (fun p => tableBits p.1.1) := tableBits_poly.comp dom.polyBounded_length
  exact foldlWith_of_bounded_growth (step := update) dom (snd (encPair R D) As)
    (fst (encPair R D) As).snd' step cap (fun p rows e _ =>
      (shape_bits (update_shape p.1.1 rows e)).trans (Nat.le_add_left _ _))

theorem seed_poly : ComputableInPolyTime (fun p : Clause Nat × CNF Nat => seed p.1 p.2)
    (encPair R C) D := by
  let P := encPair R D
  let V := encPair (encPair P L) L
  let x := fst (encPair P L) L
  have keep := path_poly.comp (x.fst'.snd'.prod (x.snd'.prod (snd (encPair P L) L)))
  have readRow := filterWithInput (test := fun (p : (Clause Nat × Rows) × Lit) y => path p.1.2 p.2 y)
    (fst P L).fst' keep
  have table := mapWithInput (f := fun (p : Clause Nat × Rows) x => (x,p.1.filter (path p.2 x))) (fst R D)
    ((snd P L).prod readRow)
  exact table.comp ((fst R C).prod ((build_poly.comp (snd R C)).snd'))

theorem compatible_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat => compatible p.1 p.2)
    (encPair O R) B := by
  let P := encPair O R
  let pair := fst (encPair P L) L
  have query := path_poly.comp (pair.fst'.fst'.snd'.prod (pair.snd'.prod (neg_poly.comp (snd (encPair P L) L))))
  have each := allWithInput (test := fun (p : (Oracle × Clause Nat) × Lit) (t : Lit) => !(path p.1.1.2 p.2 t.negate))
    (fst P L).snd' (bool_not.comp query)
  have allPins := allWithInput
    (test := fun (p : Oracle × Clause Nat) l => p.2.all (fun r => !(path p.1.2 l r.negate))) (snd O R) each
  exact bool_and' (bool_not.comp (fst O R).fst') allPins

theorem tryCached_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat => tryCached p.1 p.2)
    (encPair O R) (encOption R) := by
  let o := fst O R
  let clause := snd O R
  let a := (getAt_poly 0).comp clause
  let b := (getAt_poly 1).comp clause
  let c := (getAt_poly 2).comp clause
  let test {p q r : Oracle × Clause Nat → Lit} (x : ComputableInPolyTime p (encPair O R) L)
      (y : ComputableInPolyTime q (encPair O R) L) (z : ComputableInPolyTime r (encPair O R) L) :=
    compatible_poly.comp (o.prod (cons' (neg_poly.comp x) (cons' (neg_poly.comp y) (cons' z (const [])))))
  let out {p q : Oracle × Clause Nat → Lit} (x : ComputableInPolyTime p (encPair O R) L)
      (y : ComputableInPolyTime q (encPair O R) L) :=
    (optionSome R).comp (cons' x (cons' y (const [])))
  have choice := (test a b c).ite ((test a c b).ite ((test b c a).ite (const none) (out b c)) (out a c)) (out a b)
  have size := decide_eq' ((length_list L).comp clause) (const (encOut := encUnary) 3)
  exact (size.ite choice (const none)).of_enc_eq (fun p => by
    rcases p with ⟨o, _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,tail⟩⟩⟩⟩⟩ <;> rfl)

#print axioms update_poly
#print axioms extend_poly
#print axioms tryCached_poly

end CanonicalResidual.LocalBinary.Incremental
