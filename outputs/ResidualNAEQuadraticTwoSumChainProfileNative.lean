import ResidualNAEQuadraticTwoSumChainStorage
import ResidualNAEQuadraticTwoSumProfileNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open TernaryProfile (Spin)

set_option maxHeartbeats 730000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev O := encOption I
private abbrev U := encUnary
private abbrev P := profileCode
private abbrev F := stateCode
private abbrev Fs := statesCode
private abbrev S := spinCode
private abbrev V := siteCode
private abbrev Vs := sitesCode

private theorem sorted_head (xs : List Int) : (xs.insertionSort (· ≤ ·)).head? = xs.min? := by
  have perm := List.perm_insertionSort (· ≤ ·) xs
  have sorted := List.pairwise_insertionSort (· ≤ ·) xs
  cases h : xs.insertionSort (· ≤ ·) with
  | nil => simp only [h,List.nil_perm] at perm; simp [perm]
  | cons v vs =>
    rw [h] at perm sorted
    exact (List.min?_eq_some_iff.mpr
      ⟨perm.subset (by simp),fun x hx => by
        rcases List.mem_cons.mp (perm.symm.subset hx) with rfl | hx
        · exact le_rfl
        · exact (List.pairwise_cons.mp sorted).1 _ hx⟩).symm

private theorem min_poly : ComputableInPolyTime (fun xs : List Int => xs.min?) Is O := by
  let x := (fst (encPair Is I) I).snd'
  let y := snd (encPair Is I) I
  have sort := insertionSortWithInput (r := fun (_ : List Int) x y => x ≤ y) id' (intBin_le' x y)
  exact (listHead?WithInput sort).of_enc_eq (fun xs => congrArg O (sorted_head xs).symm)

theorem indexing_poly : ComputableInPolyTime indexing U Fs := by
  let first := (fst (encPair U encCoord) S).snd'
  let second := snd (encPair U encCoord) S
  have marks := mapWithInput (f := fun (p : Nat × Coord) (s : Spin) => (p.2,s))
    (const (encOut := encList S) alphabet) (first.prod second)
  exact flatMapWithInput (f := fun (_ : Nat) (u : Coord) => alphabet.map (u,·)) grid_poly marks

private theorem signed_poly : ComputableInPolyTime TernaryProfile.signed S I := .of_finite _

private theorem delta_poly : ComputableInPolyTime (fun p : Site × Spin => delta p.1 p.2) (encPair V S) encCoord := by
  let tag := (fst V S).fst'
  let s := signed_poly.comp (snd V S)
  exact tag.ite (s.prod (const 0)) ((const 0).prod s)

private theorem local_cost_poly : ComputableInPolyTime (fun p : Site × (Spin × Spin) => localCost p.1 p.2.1 p.2.2)
    (encPair V (encPair S S)) I := by
  let p := fst V (encPair S S)
  let a := snd V (encPair S S)
  let x := signed_poly.comp a.fst'
  let y := signed_poly.comp a.snd'
  let unary := intBin_mul' p.snd'.fst' (intBin_mul' x x)
  let edge := intBin_mul' (intBin_mul' p.snd'.snd' x) y
  exact (intBin_add' unary edge).of_enc_eq (fun q => by apply congrArg I; simp [localCost,pow_two])

private theorem lookup_poly : ComputableInPolyTime (fun p : Profile × State => lookup p.1 p.2)
    (encPair P F) O := by
  let D := encPair P F
  let first := (snd D cellCode).fst'
  let second := (fst D cellCode).snd'
  let hit := findWithInput (test := fun (p : Profile × State) (row : State × Option Int) =>
    row.1 == p.2) (fst P F) (beq first second)
  exact optionElimWithInput (body := fun (_ : Profile × State) row => row.2)
    hit (const none) ((snd D cellCode).snd')

private abbrev Price := (Profile × Site) × State
private abbrev PriceCode := encPair (encPair P V) F

private theorem each_price_poly : ComputableInPolyTime (fun p : Price × Spin =>
    (lookup p.1.1.1 (sub p.1.2.1 (delta p.1.1.2 p.1.2.2),p.2)).map
      (fun v => localCost p.1.1.2 p.1.2.2 p.2+v)) (encPair PriceCode S) O := by
  let Env := encPair PriceCode S
  let e := fst PriceCode S
  let old := e.fst'.fst'
  let site := e.fst'.snd'
  let key := e.snd'
  let prev := snd PriceCode S
  let shift := delta_poly.comp (site.prod key.snd')
  let x := intBin_sub' key.fst'.fst' shift.fst'
  let y := intBin_sub' key.fst'.snd' shift.snd'
  let ready := lookup_poly.comp (old.prod ((x.prod y).prod prev))
  let unit := local_cost_poly.comp (site.prod (key.snd'.prod prev))
  exact optionMapWithInput (f := fun (p : Price × Spin) (v : Int) => localCost p.1.1.2 p.1.2.2 p.2+v) ready
    (intBin_add' (unit.comp (fst Env I)) (snd Env I))

private theorem to_list_poly : ComputableInPolyTime (Option.toList (α := Int)) O Is := by
  refine (optionElimWithInput (body := fun (_ : Option Int) v => [v]) (id' (encIn := O))
    (const []) (cons' (snd O I) (const []))).of_enc_eq ?_
  intro p
  cases p <;> rfl

private theorem flatten_prices (xs : List Spin) (f : Spin → Option Int) :
    xs.flatMap (fun o => (f o).toList) = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]

private theorem prices_poly : ComputableInPolyTime (fun p : Price => prices p.1.1 p.1.2 p.2) PriceCode Is := by
  have row : ComputableInPolyTime (fun p : Price × Spin =>
    ((lookup p.1.1.1 (sub p.1.2.1 (delta p.1.1.2 p.1.2.2),p.2)).map
      (fun v => localCost p.1.1.2 p.1.2.2 p.2+v)).toList) (encPair PriceCode S) Is :=
    to_list_poly.comp each_price_poly
  have many := flatMapWithInput (f := fun (p : Price) (s : Spin) =>
    ((lookup p.1.1 (sub p.2.1 (delta p.1.2 p.2.2),s)).map
      (fun v => localCost p.1.2 p.2.2 s+v)).toList) (const (encOut := encList S) alphabet) row
  exact many.of_enc_eq (fun p => congrArg Is (flatten_prices alphabet _).symm)

theorem step_poly : ComputableInPolyTime (fun p : (List State × Profile) × Site =>
    step p.1.1 p.1.2 p.2) (encPair (encPair Fs P) V) P := by
  let D := encPair Fs P
  let T := encPair D V
  let q := fst T F
  let u := snd T F
  let args := (q.fst'.snd'.prod q.snd').prod u
  let evaluate := min_poly.comp (prices_poly.comp args)
  exact mapWithInput (fst D V).fst' (u.prod evaluate)

private theorem base_poly : ComputableInPolyTime base S P := by
  let k := (const (encIn := S) (encOut := encCoord) (0,0)).prod id'
  exact cons' (k.prod (const (encOut := O) (some 0))) (const [])

private abbrev Batch := (List State × List Site) × Spin

theorem table_poly : ComputableInPolyTime (fun p : Batch => table p.1.1 p.1.2 p.2) batchCode P := by
  let box : PolyBounded (fun p : Batch => (batchCode p).length)
      (fun p => (batchCode p).length) := PolyBounded.self
  have storage : PolyBounded (fun p : Batch => (batchCode p).length)
      (fun p => storageCap (batchCode p).length) :=
    (box.add (.const 1)).mul
      (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul box).add (.const 40))).add (.const 1))
  let p := fst (encPair Fs Vs) S
  let init := base_poly.comp (snd (encPair Fs Vs) S)
  refine (foldlWith_spec (step := step) p.fst' (listReverseWithInput p.snd') init step_poly
    (fun x scanned state => state = table x.1.1 scanned.reverse x.2) ?_ ?_ storage ?_).1
  · intro x; rfl
  · intro x scanned state m pref inv
    rw [inv,List.reverse_append,List.reverse_singleton,List.singleton_append,table_cons]
  · intro x scanned state pref inv
    rw [inv]
    apply table_storage x.1.1 x.1.2 x.2
    · intro m hm
      exact List.mem_reverse.mp (pref.subset (List.mem_reverse.mp hm))
    · simpa only [List.length_reverse] using pref.length_le

#print axioms indexing_poly
#print axioms step_poly
#print axioms table_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain
