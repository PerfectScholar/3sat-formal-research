import ResidualColourNeighbourhoodBoundaryNAEWeightedBoundedPivotClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Bounded

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Closure (names_iff start_poly)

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

theorem candidates_poly (k : Nat) : ComputableInPolyTime (candidates k) Ws V := by
  let d := degree_poly
  let test := bool_and' (binary_lt' (const 0) d) (binary_le' d (const k))
  have eligible : ComputableInPolyTime (fun p : WeightedFormula×Nat=>decide (0<degree p.1 p.2 ∧ degree p.1 p.2≤k)) Y B :=
    test.of_enc_eq (fun _=>by simp)
  exact filterWithInput (test:=fun f v=>decide (0<degree f v ∧ degree f v≤k)) names_poly eligible

theorem raw_at_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Nat=>rawAt k p.1 p.2) Y G := by
  let d := degree_poly
  refine ((binary_le' d (const k)).ite ((binary_le' d (const 3)).ite
    Closure.raw_at_poly (projected_at_poly k)) (const (encOut:=G) none)).of_enc_eq ?_
  intro p
  by_cases high : degree p.1 p.2≤k <;> by_cases low : degree p.1 p.2≤3 <;>
    simp [rawAt,high,low]

theorem tick_poly (k : Nat) : ComputableInPolyTime (tick k) Ws Ws := by
  let v := (headD (encA:=N) 0).comp (candidates_poly k)
  let out := (raw_at_poly k).comp ((id' (encIn:=Ws)).prod v)
  refine (optionElimWithInput (body:=fun (_ : WeightedFormula) g=>prepare g)
    out (id' (encIn:=Ws)) (prepare_poly.comp (snd Ws Ws))).of_enc_eq ?_
  intro f
  cases h : rawAt k f ((candidates k f).headD 0) <;> simp only [tick,h,Function.comp_apply,Option.elim]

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

private theorem weight_bits (k : Nat) (f : WeightedFormula) (i : Nat) (fuel : i≤(names f).length)
    (r : WeightedRow) (rm : r∈(tick k)^[i] (Closure.start f)) :
    (I r.2).length≤(k+1).size*sourceSize f+sourceSize f+2 := by
  have bound := rounds_weight k f i ((2^sourceSize f : Nat):Int) (by positivity) (input_weight_bound f) r rm
  have nn := (rounds_good k f i r rm).2.2
  have fit : r.2.natAbs≤(k+1)^i*2^sourceSize f := by
    have e := Int.ofNat_natAbs_of_nonneg nn
    rw [←e] at bound
    exact_mod_cast bound
  have base : k+1≤2^(k+1).size := (Nat.size_le.mp le_rfl).le
  have powBound := Nat.pow_le_pow_left base i
  have upper := fit.trans (Nat.mul_le_mul_right (2^sourceSize f) powBound)
  rw [←pow_mul,←pow_add] at upper
  have size := Nat.size_le_size upper
  rw [Nat.size_pow] at size
  rw [length_encIntBin]
  have idx := Nat.mul_le_mul_left (k+1).size (fuel.trans (input_names_length f))
  omega

private theorem name_bits (k : Nat) (f : WeightedFormula) (i : Nat) (r : WeightedRow)
    (rm : r∈(tick k)^[i] (Closure.start f)) (l : Lit) (lm : l∈r.1) :
    (L l).length≤2*sourceSize f+2 := by
  have input := rounds_names k f i l.1 ((names_iff _ _).mpr ⟨r,rm,carries_exact.mpr ⟨l,lm,rfl⟩⟩)
  have length := (length_le_encList_of_mem N input).trans (Nat.le_add_left (V (names f)).length (Ws f).length)
  rw [length_encPair,encBool_apply]
  simp only [List.length_singleton]
  unfold sourceSize
  omega

private def rowCap (k n : Nat) : Nat := 2*(n*(2*(2*n+2)+1))+1+((k+1).size*n+n+2)
private def rowCountCap (k n : Nat) : Nat := n+n*growth k n
private def storageCap (k n : Nat) : Nat := rowCountCap k n*(2*rowCap k n+1)

private theorem encoded_row_bound (k : Nat) (f : WeightedFormula) (i : Nat) (fuel : i≤(names f).length)
    (r : WeightedRow) (rm : r∈(tick k)^[i] (Closure.start f)) : (W r).length ≤ rowCap k (sourceSize f) := by
  have count := (row_width k f i r rm).trans (input_names_length f)
  have each := name_bits k f i r rm
  have row := (length_encList_le L r.1 each).trans (Nat.mul_le_mul_right _ count)
  change (R r.1).length ≤ sourceSize f*(2*(2*sourceSize f+2)+1) at row
  have weight := weight_bits k f i fuel r rm
  rw [length_encPair]
  unfold rowCap
  omega

theorem growth_monotone (k : Nat) {d n : Nat} (h : d≤n) : growth k d≤growth k n := by
  have pow := Nat.pow_le_pow_left (show 2*d+1≤2*n+1 by omega) k
  unfold growth
  omega

theorem storage_bound (k : Nat) (f : WeightedFormula) (i : Nat) (fuel : i≤(names f).length) :
    (Ws ((tick k)^[i] (Closure.start f))).length ≤ storageCap k (sourceSize f) := by
  have count := rounds_length k f i
  have d := input_names_length f
  have fi := fuel.trans d
  have rows : ((tick k)^[i] (Closure.start f)).length≤rowCountCap k (sourceSize f) := by
    unfold rowCountCap
    have mul := Nat.mul_le_mul fi (growth_monotone k d)
    have fc := input_row_count f
    omega
  exact (length_encList_le W _ (encoded_row_bound k f i fuel)).trans (Nat.mul_le_mul_right _ rows)

theorem core_poly (k : Nat) : ComputableInPolyTime (core k) Ws Ws := by
  let n : PolyBounded (fun f : WeightedFormula=>(Ws f).length) sourceSize :=
    PolyBounded.self.add names_poly.polyBounded_length
  have row : PolyBounded (fun f : WeightedFormula=>(Ws f).length) (fun f=>rowCap k (sourceSize f)) := by
    unfold rowCap
    exact (((PolyBounded.const 2).mul (n.mul (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul n).add (.const 2))).add (.const 1)))).add
      (.const 1)).add ((((PolyBounded.const (k+1).size).mul n).add n).add (.const 2))
  have gr : PolyBounded (fun f : WeightedFormula=>(Ws f).length) (fun f=>growth k (sourceSize f)) := by
    unfold growth
    exact ((PolyBounded.const 3).add ((PolyBounded.const 3).mul n)).add
      ((((PolyBounded.const 2).mul n).add (.const 1)).pow k)
  have count : PolyBounded (fun f : WeightedFormula=>(Ws f).length) (fun f=>rowCountCap k (sourceSize f)) :=
    n.add (n.mul gr)
  have cap : PolyBounded (fun f : WeightedFormula=>(Ws f).length) (fun f=>storageCap k (sourceSize f)) :=
    count.mul (((PolyBounded.const 2).mul row).add (.const 1))
  exact iterateWith (step:=fun (_ : WeightedFormula) g=>tick k g)
    (id' (encIn:=Ws)) ((length_list N).comp names_poly) start_poly ((tick_poly k).comp (snd Ws Ws))
    cap (fun f i hi=>storage_bound k f i hi)

theorem solve_bounded_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Int=>solveBounded k p.1 p.2)
    (encPair Ws I) (encOption B) := by
  let f := fst Ws I
  let t := snd Ws I
  exact (valid_poly.comp f).ite (solve_poly.comp (((core_poly k).comp f).prod t)) (const none)

#print axioms raw_at_poly
#print axioms tick_poly
#print axioms weight_bits
#print axioms storage_bound
#print axioms core_poly
#print axioms solve_bounded_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Bounded

