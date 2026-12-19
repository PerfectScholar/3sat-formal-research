import ResidualColourNeighbourhoodBoundaryNAEWeightedTripleClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev V := encList N
private abbrev Y := encPair Ws N
private abbrev G := encOption Ws

theorem candidates_poly : ComputableInPolyTime candidates Ws V := by
  let d := degree_poly
  let test := bool_and' (binary_lt' (const 0) d) (binary_le' d (const 3))
  have eligible : ComputableInPolyTime (fun p : WeightedFormula×Nat=>decide (0<degree p.1 p.2 ∧ degree p.1 p.2≤3)) Y B :=
    test.of_enc_eq (fun _=>by simp)
  exact filterWithInput (test:=fun f v=>decide (0<degree f v ∧ degree f v≤3)) names_poly eligible

theorem raw_at_poly : ComputableInPolyTime (fun p : WeightedFormula×Nat=>rawAt p.1 p.2) Y G := by
  let v := snd Ws N
  let incident := hits_poly
  let ext := rest_poly
  let n := (length_list_binary W).comp incident
  let read := fun i : Nat=>listGetDWithInput incident (const (encOut:=U) i) (([],0):WeightedRow)
  let pair := canonical_row_poly.comp (fuse_weighted_poly.comp (v.prod ((read 0).prod (read 1))))
  let r := orient_poly.comp (v.prod (read 0))
  let s := orient_poly.comp (v.prod (read 1))
  let t := orient_poly.comp (v.prod (read 2))
  let triple := positive_summary_poly.comp (r.prod (s.prod t))
  let one := (optionSome Ws).comp ext
  let two := (optionSome Ws).comp (listAppend' pair ext)
  let three := (optionSome Ws).comp (listAppend' triple ext)
  refine ((beq n (const 1)).ite one ((beq n (const 2)).ite two
    ((beq n (const 3)).ite three (const (encOut:=G) none)))).of_enc_eq ?_
  rintro ⟨f,v⟩
  cases h : hits f v with
  | nil => simp [rawAt,Function.comp_apply,h]
  | cons r rs =>
    rcases rs with _ | ⟨s,_ | ⟨t,_ | ⟨q,qs⟩⟩⟩ <;>
      simp [rawAt,Function.comp_apply,h,List.getD]

theorem tick_poly : ComputableInPolyTime tick Ws Ws := by
  let v := (headD (encA:=N) 0).comp candidates_poly
  let out := raw_at_poly.comp ((id' (encIn:=Ws)).prod v)
  refine (optionElimWithInput (body:=fun (_ : WeightedFormula) g=>prepare g)
    out (id' (encIn:=Ws)) (prepare_poly.comp (snd Ws Ws))).of_enc_eq ?_
  intro f
  cases h : rawAt f ((candidates f).headD 0) <;> simp only [tick,h,Function.comp_apply,Option.elim]

theorem start_poly : ComputableInPolyTime start Ws Ws :=
  valid_poly.ite prepare_poly (const [])

private def sourceSize (f : WeightedFormula) : Nat := (Ws f).length+(V (names f)).length

private theorem input_names_length (f : WeightedFormula) : (names f).length ≤ sourceSize f :=
  (length_le_length_encList N (names f)).trans (Nat.le_add_left ..)

private theorem input_row_count (f : WeightedFormula) : f.length ≤ sourceSize f :=
  (length_le_length_encList W f).trans (Nat.le_add_right ..)

private theorem input_weight_bound (f : WeightedFormula) :
    ∀ r∈f,r.2≤((2^sourceSize f : Nat):Int) := by
  intro r rm
  have enc : (I r.2).length ≤ sourceSize f :=
    ((length_le_encPair_right R I r).trans (length_le_encList_of_mem W rm)).trans (Nat.le_add_right ..)
  rw [length_encIntBin] at enc
  have fit : r.2.natAbs<2^sourceSize f := Nat.size_le.mp (by omega)
  have cast : (r.2.natAbs : Int)≤((2^sourceSize f : Nat):Int) := by exact_mod_cast fit.le
  have abs : r.2≤(r.2.natAbs:Int) := by
    by_cases h : 0≤r.2
    · rw [Int.ofNat_natAbs_of_nonneg h]
    · omega
  exact abs.trans cast

private theorem weight_bits (f : WeightedFormula) (i : Nat) (r : WeightedRow)
    (rm : r∈tick^[i] (start f)) : (I r.2).length ≤ sourceSize f+2 := by
  have bound := rounds_weight f i _ (input_weight_bound f) r rm
  have nn := (rounds_good f i r rm).2.2
  have fit : r.2.natAbs≤2^sourceSize f := by
    have e := Int.ofNat_natAbs_of_nonneg nn
    exact_mod_cast (show (r.2.natAbs:Int)≤((2^sourceSize f : Nat):Int) by omega)
  have size := Nat.size_le_size fit
  rw [Nat.size_pow] at size
  rw [length_encIntBin]
  omega

private theorem name_bits (f : WeightedFormula) (i : Nat) (r : WeightedRow)
    (rm : r∈tick^[i] (start f)) (l : Lit) (lm : l∈r.1) :
    (L l).length≤2*sourceSize f+2 := by
  have input := rounds_names f i l.1 ((names_iff _ _).mpr ⟨r,rm,carries_exact.mpr ⟨l,lm,rfl⟩⟩)
  have length := (length_le_encList_of_mem N input).trans (Nat.le_add_left (V (names f)).length (Ws f).length)
  rw [length_encPair,encBool_apply]
  simp only [List.length_singleton]
  unfold sourceSize
  omega

private def rowCap (n : Nat) : Nat := 2*(n*(2*(2*n+2)+1))+1+(n+2)
private def rowCountCap (n : Nat) : Nat := n+n*(3+3*n)
private def storageCap (n : Nat) : Nat := rowCountCap n*(2*rowCap n+1)

private theorem encoded_row_bound (f : WeightedFormula) (i : Nat) (r : WeightedRow)
    (rm : r∈tick^[i] (start f)) : (W r).length≤rowCap (sourceSize f) := by
  have count := (row_width f i r rm).trans (input_names_length f)
  have each := name_bits f i r rm
  have row := (length_encList_le L r.1 each).trans (Nat.mul_le_mul_right _ count)
  change (R r.1).length ≤ sourceSize f*(2*(2*sourceSize f+2)+1) at row
  have weight := weight_bits f i r rm
  rw [length_encPair]
  unfold rowCap
  omega

theorem storage_bound (f : WeightedFormula) (i : Nat) (fuel : i≤(names f).length) :
    (Ws (tick^[i] (start f))).length ≤ storageCap (sourceSize f) := by
  have count := rounds_length f i
  have d := input_names_length f
  have fi := fuel.trans d
  have rows : (tick^[i] (start f)).length≤rowCountCap (sourceSize f) := by
    unfold rowCountCap
    have mul := Nat.mul_le_mul fi (show 3+3*(names f).length≤3+3*sourceSize f by omega)
    have fc := input_row_count f
    omega
  exact (length_encList_le W _ (encoded_row_bound f i)).trans (Nat.mul_le_mul_right _ rows)

theorem core_poly : ComputableInPolyTime core Ws Ws := by
  let n : PolyBounded (fun f : WeightedFormula=>(Ws f).length) sourceSize :=
    PolyBounded.self.add names_poly.polyBounded_length
  have row : PolyBounded (fun f : WeightedFormula=>(Ws f).length) (fun f=>rowCap (sourceSize f)) := by
    unfold rowCap
    exact (((PolyBounded.const 2).mul (n.mul (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul n).add (.const 2))).add (.const 1)))).add
      (.const 1)).add (n.add (.const 2))
  have count : PolyBounded (fun f : WeightedFormula=>(Ws f).length) (fun f=>rowCountCap (sourceSize f)) := by
    unfold rowCountCap
    exact n.add (n.mul ((PolyBounded.const 3).add ((PolyBounded.const 3).mul n)))
  have cap : PolyBounded (fun f : WeightedFormula=>(Ws f).length) (fun f=>storageCap (sourceSize f)) :=
    count.mul (((PolyBounded.const 2).mul row).add (.const 1))
  exact iterateWith (step:=fun (_ : WeightedFormula) g=>tick g)
    (id' (encIn:=Ws)) ((length_list N).comp names_poly) start_poly (tick_poly.comp (snd Ws Ws))
    cap (fun f i hi=>storage_bound f i hi)

theorem solve_closure_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>solveClosure p.1 p.2)
    (encPair Ws I) (encOption B) := by
  let f := fst Ws I
  let t := snd Ws I
  exact (valid_poly.comp f).ite (solve_poly.comp ((core_poly.comp f).prod t)) (const none)

#print axioms raw_at_poly
#print axioms tick_poly
#print axioms storage_bound
#print axioms core_poly
#print axioms solve_closure_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Closure

