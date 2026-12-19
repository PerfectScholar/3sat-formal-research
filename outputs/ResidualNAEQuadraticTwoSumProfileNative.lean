import ResidualNAEQuadraticTwoSumStorage
import ResidualNAEQuadraticCliqueSymmetricPairUniformNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 600000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

private abbrev I := encIntBin
private abbrev O := encOption I
private abbrev L := encList I
private abbrev U := encUnary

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

private theorem min_poly : ComputableInPolyTime (fun xs : List Int => xs.min?) L O := by
  let x := (fst (encPair L I) I).snd'
  let y := snd (encPair L I) I
  have sort := insertionSortWithInput (r := fun (_ : List Int) x y => x ≤ y) id' (intBin_le' x y)
  exact (listHead?WithInput sort).of_enc_eq (fun xs => congrArg O (sorted_head xs).symm)

private theorem axis_poly : ComputableInPolyTime axis U L := by
  let idx := unary_range' (unary_add' (unary_mul' (const 2) (id' (encIn := U))) (const 1))
  let a := intBin_natCast_unary.comp (snd U U)
  let n := intBin_natCast_unary.comp (fst U U)
  exact mapWithInput idx (intBin_sub' a n)

theorem grid_poly : ComputableInPolyTime grid U encCoords := by
  let x := (fst (encPair U I) I).snd'
  let y := snd (encPair U I) I
  have row := mapWithInput (f := fun (p : Nat × Int) y => (p.2,y)) (axis_poly.comp (fst U I)) (x.prod y)
  exact flatMapWithInput axis_poly row

private theorem lookup_poly : ComputableInPolyTime (fun p : Profile × Coord => lookup p.1 p.2)
    (encPair encProfile encCoord) O := by
  let D := encPair encProfile encCoord
  let tab := fst encProfile encCoord
  let first := (snd D encCell).fst'
  let second := (fst D encCell).snd'
  let grab := findWithInput (test := fun (p : Profile × Coord) (row : Coord × Option Int) =>
    row.1 == p.2) tab (beq first second)
  exact optionElimWithInput (body := fun (_ : Profile × Coord) row => row.2)
    grab (const none) ((snd D encCell).snd')

private theorem offer_price_poly :
    ComputableInPolyTime (fun p : (Profile × Coord) × Offer =>
      (lookup p.1.1 (sub p.1.2 p.2.1)).map (fun v => p.2.2+v))
      (encPair (encPair encProfile encCoord) encOffer) O := by
  let D := encPair encProfile encCoord
  let V := encPair D encOffer
  let a := fst D encOffer
  let b := snd D encOffer
  let u := intBin_sub' a.snd'.fst' b.fst'.fst'
  let v := intBin_sub' a.snd'.snd' b.fst'.snd'
  let opt := lookup_poly.comp (a.fst'.prod (u.prod v))
  let cost := (fst V I).snd'.snd'
  exact optionMapWithInput opt (intBin_add' cost (snd V I))

private theorem to_list_poly : ComputableInPolyTime (Option.toList (α := Int)) O L := by
  refine (optionElimWithInput (body := fun (_ : Option Int) v => [v]) (id' (encIn := O))
    (const []) (cons' (snd O I) (const []))).of_enc_eq ?_
  intro p
  cases p <;> rfl

private theorem flatten_prices (xs : Menu) (f : Offer → Option Int) :
    xs.flatMap (fun o => (f o).toList) = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]

private theorem prices_poly : ComputableInPolyTime (fun p : (Profile × Menu) × Coord =>
    prices p.1.1 p.1.2 p.2) (encPair (encPair encProfile encMenu) encCoord) L := by
  let P := encPair encProfile encMenu
  let W := encPair P encCoord
  let src := (fst W encOffer).fst'.fst'
  let state := (fst W encOffer).snd'
  let work := offer_price_poly.comp ((src.prod state).prod (snd W encOffer))
  have row : ComputableInPolyTime (fun p : ((Profile × Menu) × Coord) × Offer =>
      ((lookup p.1.1.1 (sub p.1.2 p.2.1)).map (fun v => p.2.2+v)).toList)
      (encPair W encOffer) L := to_list_poly.comp work
  have flat := flatMapWithInput (f := fun (p : (Profile × Menu) × Coord) (o : Offer) =>
      ((lookup p.1.1 (sub p.2 o.1)).map (fun v => o.2+v)).toList)
    ((fst P encCoord).snd') row
  exact flat.of_enc_eq (fun p => congrArg L (flatten_prices p.1.2 _).symm)

theorem step_poly : ComputableInPolyTime (fun p : (List Coord × Profile) × Menu =>
    step p.1.1 p.1.2 p.2) (encPair (encPair encCoords encProfile) encMenu) encProfile := by
  let D := encPair encCoords encProfile
  let T := encPair D encMenu
  let q := fst T encCoord
  let u := snd T encCoord
  let asks := (q.fst'.snd'.prod q.snd').prod u
  let cost := min_poly.comp (prices_poly.comp asks)
  exact mapWithInput (fst D encMenu).fst' (u.prod cost)

theorem table_poly : ComputableInPolyTime (fun p : List Coord × List Menu => table p.1 p.2)
    encBatch encProfile := by
  let node : PolyBounded (fun p : List Coord × List Menu => (encBatch p).length)
      (fun p => (encBatch p).length) := PolyBounded.self
  have space : PolyBounded (fun p : List Coord × List Menu => (encBatch p).length)
      (fun p => storageCap (encBatch p).length) :=
    (node.add (.const 1)).mul
      (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul node).add (.const 16))).add (.const 1))
  refine (foldlWith_spec (step := step) (fst encCoords encMenus)
      (listReverseWithInput (snd encCoords encMenus)) (const base) step_poly
      (fun x scanned state => state = table x.1 scanned.reverse) ?_ ?_ space ?_).1
  · intro x
    rfl
  · intro x scanned state m pref inv
    rw [inv,List.reverse_append,List.reverse_singleton,List.singleton_append,table_cons]
  · intro x scanned state pref inv
    rw [inv]
    apply table_storage x.1 x.2
    · intro m hm
      exact List.mem_reverse.mp (pref.subset (List.mem_reverse.mp hm))
    · simpa only [List.length_reverse] using pref.length_le

#print axioms grid_poly
#print axioms step_poly
#print axioms table_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum
