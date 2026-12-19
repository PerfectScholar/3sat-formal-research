import ResidualColourNeighbourhoodBoundaryNAEWeightedSharedMeasure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.MassClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Closure (names_iff prepare_names prepare_good prepare_length)
open Opposed (positions)
open SharedMeasure (mass_nonneg row_le_mass mass_cons compact_mass prepare_mass)
local notation "mass" => SharedMeasure.mass

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

abbrev Rule := Int → WeightedFormula → Option WeightedFormula

/-- A successful local reduction must preserve the budget answer and
    reduce literal positions without increasing rows, mass or variable names. -/
structure RuleSpec (rule : Rule) : Prop where
  preservesAnswer : ∀ t f out,Good f → rule t f=some out → (FeasibleAt f t ↔ FeasibleAt out t)
  strict : ∀ t f out,Good f → rule t f=some out → positions out < positions f
  rows : ∀ t f out,Good f → rule t f=some out → out.length ≤ f.length
  weight : ∀ t f out,Good f → rule t f=some out → ∀ r ∈ out,0 ≤ r.2
  massBound : ∀ t f out,Good f → rule t f=some out → mass out ≤ mass f
  nameBound : ∀ t f out,Good f → rule t f=some out → ∀ x ∈ names out,x ∈ names f

def normalize (f : WeightedFormula) : WeightedFormula := prepare (Sharing.compact f)

theorem normalize_exact (f : WeightedFormula) (t : Int) :
    FeasibleAt (normalize f) t ↔ FeasibleAt f t :=
  (prepare_exact _ _).trans (Sharing.compact_exact f t)

theorem normalize_good (f : WeightedFormula) (nn : ∀ r ∈ f,0 ≤ r.2) : Good (normalize f) := by
  have vf : valid f=true := List.all_eq_true.mpr (fun r rm=>decide_eq_true (nn r rm))
  have vc := Sharing.compact_valid f vf
  exact prepare_good _ (fun r rm=>of_decide_eq_true (List.all_eq_true.mp vc r rm))

theorem normalize_positions (f : WeightedFormula) : positions (normalize f) ≤ positions f :=
  (Opposed.prepare_positions _).trans (SharedMeasure.compact_positions f)

theorem normalize_rows (f : WeightedFormula) : (normalize f).length ≤ f.length :=
  (prepare_length _).trans (Sharing.compact_length f)

theorem normalize_names (f : WeightedFormula) (x : Nat) (h : x ∈ names (normalize f)) : x ∈ names f :=
  SharedMeasure.compact_names f x (prepare_names _ x h)

theorem normalize_mass (f : WeightedFormula) (nn : ∀ r ∈ f,0 ≤ r.2) : mass (normalize f) ≤ mass f := by
  have vf : valid f=true := List.all_eq_true.mpr (fun r rm=>decide_eq_true (nn r rm))
  have vc := Sharing.compact_valid f vf
  exact (prepare_mass _ (fun r rm=>of_decide_eq_true (List.all_eq_true.mp vc r rm))).trans
    (compact_mass f nn)

def start (f : WeightedFormula) : WeightedFormula := if valid f then normalize f else []

theorem start_good (f : WeightedFormula) : Good (start f) := by
  by_cases ok : valid f=true
  · simpa [start,ok] using normalize_good f (fun r rm=>of_decide_eq_true (List.all_eq_true.mp ok r rm))
  · simp [start,ok,Good]

theorem start_positions (f : WeightedFormula) : positions (start f) ≤ positions f := by
  by_cases ok : valid f=true
  · simpa [start,ok] using normalize_positions f
  · simp [start,ok,positions,names,CNF.vars]

theorem start_rows (f : WeightedFormula) : (start f).length ≤ f.length := by
  by_cases ok : valid f=true
  · simpa [start,ok] using normalize_rows f
  · simp [start,ok]

theorem start_names (f : WeightedFormula) (x : Nat) (h : x ∈ names (start f)) : x ∈ names f := by
  by_cases ok : valid f=true
  · exact normalize_names f x (by simpa [start,ok] using h)
  · simp [start,ok,names,CNF.vars] at h

def tick (rule : Rule) (t : Int) (f : WeightedFormula) : WeightedFormula :=
  match rule t f with
  | some out => normalize out
  | none => f

def core (rule : Rule) (f : WeightedFormula) (t : Int) : WeightedFormula :=
  (tick rule t)^[positions f] (start f)

variable {rule : Rule} (spec : RuleSpec rule)
include spec

theorem tick_exact (t : Int) (f : WeightedFormula) (g : Good f) :
    FeasibleAt (tick rule t f) t ↔ FeasibleAt f t := by
  unfold tick
  cases h : rule t f with
  | none => rfl
  | some out => exact (normalize_exact out t).trans (spec.preservesAnswer t f out g h).symm

theorem tick_good (t : Int) (f : WeightedFormula) (g : Good f) : Good (tick rule t f) := by
  unfold tick
  cases h : rule t f with
  | none => exact g
  | some out => exact normalize_good _ (spec.weight t f out g h)

theorem tick_rows (t : Int) (f : WeightedFormula) (g : Good f) : (tick rule t f).length ≤ f.length := by
  unfold tick
  cases h : rule t f with
  | none => exact le_rfl
  | some out => exact (normalize_rows _).trans (spec.rows t f out g h)

theorem tick_mass (t : Int) (f : WeightedFormula) (g : Good f) : mass (tick rule t f) ≤ mass f := by
  unfold tick
  cases h : rule t f with
  | none => exact le_rfl
  | some out => exact (normalize_mass _ (spec.weight t f out g h)).trans (spec.massBound t f out g h)

theorem tick_names (t : Int) (f : WeightedFormula) (g : Good f) (x : Nat)
    (h : x ∈ names (tick rule t f)) : x ∈ names f := by
  unfold tick at h
  cases e : rule t f with
  | none => simpa only [e] using h
  | some out =>
    simp only [e] at h
    exact spec.nameBound t f out g e x (normalize_names _ _ h)

theorem tick_strict (t : Int) (f : WeightedFormula) (g : Good f) (h : rule t f≠none) :
    positions (tick rule t f) < positions f := by
  unfold tick
  cases e : rule t f with
  | none => contradiction
  | some out => exact (normalize_positions _).trans_lt (spec.strict t f out g e)

theorem iterate_fixed (t : Int) (f : WeightedFormula) (i : Nat) (fuel : positions f ≤ i) (g : Good f) :
    rule t ((tick rule t)^[i] f)=none := by
  induction i generalizing f with
  | zero =>
    by_contra h
    have strict := tick_strict spec t f g h
    omega
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : rule t f=none
    · have stay : tick rule t f=f := by simp [tick,h]
      rw [stay]
      have all (j : Nat) : (tick rule t)^[j] f=f := by
        induction j with
        | zero => rfl
        | succ j hj => rw [Function.iterate_succ_apply',hj,stay]
      rw [all]
      exact h
    · exact ih (tick rule t f) (by have strict := tick_strict spec t f g h; omega)
        (tick_good spec t f g)

theorem core_fixed (f : WeightedFormula) (t : Int) : rule t (core rule f t)=none :=
  iterate_fixed spec t _ _ (start_positions f) (start_good f)

theorem rounds_good (f : WeightedFormula) (t : Int) (i : Nat) : Good ((tick rule t)^[i] (start f)) := by
  induction i with
  | zero => exact start_good f
  | succ i ih => simpa only [Function.iterate_succ_apply'] using tick_good spec t _ ih

theorem rounds_rows (f : WeightedFormula) (t : Int) (i : Nat) :
    ((tick rule t)^[i] (start f)).length ≤ f.length := by
  induction i with
  | zero => exact start_rows f
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_rows spec t _ (rounds_good spec f t i)).trans ih

theorem rounds_mass (f : WeightedFormula) (t : Int) (i : Nat) :
    mass ((tick rule t)^[i] (start f)) ≤ mass (start f) := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_mass spec t _ (rounds_good spec f t i)).trans ih

theorem rounds_names (f : WeightedFormula) (t : Int) (i x : Nat)
    (h : x ∈ names ((tick rule t)^[i] (start f))) : x ∈ names f := by
  induction i with
  | zero => exact start_names f x h
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (tick_names spec t _ (rounds_good spec f t i) x h)

theorem width_bound (f : WeightedFormula) (t : Int) (i : Nat) (r : WeightedRow)
    (rm : r ∈ (tick rule t)^[i] (start f)) : r.1.length ≤ positions f := by
  have nd := (rounds_good spec f t i r rm).1
  have sub : r.1.map Prod.fst⊆names f := by
    intro x xm
    obtain ⟨l,lm,e⟩ := List.mem_map.mp xm
    exact rounds_names spec f t i x ((names_iff _ _).mpr ⟨r,rm,carries_exact.mpr ⟨l,lm,e⟩⟩)
  simpa only [List.length_map,positions] using nd.length_le_of_subset sub

theorem core_exact (f : WeightedFormula) (t : Int) (ok : valid f=true) :
    FeasibleAt (core rule f t) t ↔ FeasibleAt f t := by
  have eq (i : Nat) : FeasibleAt ((tick rule t)^[i] (start f)) t ↔ FeasibleAt (start f) t := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (tick_exact spec t _ (rounds_good spec f t i)).trans ih
  exact (eq _).trans (by simpa only [start,ok,ite_true] using normalize_exact f t)

omit spec

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev V := encList N
private abbrev O := encOption Ws
private abbrev X := encPair Ws I

attribute [local irreducible] ComputableInPolyTime

theorem normalize_poly : ComputableInPolyTime normalize Ws Ws :=
  prepare_poly.comp Sharing.compact_poly

theorem start_poly : ComputableInPolyTime start Ws Ws :=
  valid_poly.ite normalize_poly (const [])

theorem tick_poly (step : ComputableInPolyTime (fun p : WeightedFormula×Int=>rule p.2 p.1) X O) :
    ComputableInPolyTime (fun p : WeightedFormula×Int=>tick rule p.2 p.1) X Ws := by
  refine (optionElimWithInput (body:=fun (_ : WeightedFormula×Int) out=>normalize out)
    step (fst Ws I) (normalize_poly.comp (snd X Ws))).of_enc_eq ?_
  intro p
  cases h : rule p.2 p.1 <;> simp [tick,h]

private def sourceSize (f : WeightedFormula) : Nat := (Ws f).length+(V (names f)).length

private theorem input_positions (f : WeightedFormula) : positions f ≤ sourceSize f :=
  (length_le_length_encList N (names f)).trans (Nat.le_add_left ..)

private theorem input_rows (f : WeightedFormula) : f.length ≤ sourceSize f :=
  (length_le_length_encList W f).trans (Nat.le_add_right ..)

private theorem input_weight (f : WeightedFormula) : ∀ r ∈ f,r.2 ≤ ((2^sourceSize f:Nat):Int) := by
  intro r rm
  have enc : (I r.2).length ≤ sourceSize f :=
    ((length_le_encPair_right R I r).trans (length_le_encList_of_mem W rm)).trans (Nat.le_add_right ..)
  rw [length_encIntBin] at enc
  have fit : r.2.natAbs < 2^sourceSize f := Nat.size_le.mp (by omega)
  have cast : (r.2.natAbs:Int) ≤ ((2^sourceSize f:Nat):Int) := by exact_mod_cast fit.le
  have abs : r.2 ≤ (r.2.natAbs:Int) := by
    by_cases h : 0 ≤ r.2
    · rw [Int.ofNat_natAbs_of_nonneg h]
    · omega
  exact abs.trans cast

private theorem mass_upper (f : WeightedFormula) (K : Int) (upper : ∀ r ∈ f,r.2 ≤ K) :
    mass f ≤ (f.length:Int)*K := by
  induction f with
  | nil => simp [SharedMeasure.mass]
  | cons r rs ih =>
    rw [mass_cons,List.length_cons,Int.natCast_succ,add_mul,one_mul]
    exact (add_le_add (upper r List.mem_cons_self)
      (ih (fun q qm=>upper q (List.mem_cons_of_mem _ qm)))).trans_eq (add_comm ..)

private theorem start_mass_bound (f : WeightedFormula) :
    mass (start f) ≤ ((2^(2*sourceSize f):Nat):Int) := by
  by_cases ok : valid f=true
  · rw [start,ok,ite_eq_left rfl]
    have le := normalize_mass f (fun r rm=>of_decide_eq_true (List.all_eq_true.mp ok r rm))
    apply le.trans ((mass_upper f _ (input_weight f)).trans ?_)
    have count := (input_rows f).trans Nat.lt_two_pow_self.le
    have fit : f.length*2^sourceSize f ≤ 2^(2*sourceSize f) := by
      rw [two_mul,pow_add]
      exact Nat.mul_le_mul_right _ count
    exact_mod_cast fit
  · simp [start,ok,SharedMeasure.mass]

include spec

private theorem weight_bits (f : WeightedFormula) (t : Int) (i : Nat) (r : WeightedRow)
    (rm : r ∈ (tick rule t)^[i] (start f)) : (I r.2).length ≤ 2*sourceSize f+2 := by
  have g := rounds_good spec f t i
  have bound := (row_le_mass _ (fun q qm=>(g q qm).2.2) r rm).trans
    ((rounds_mass spec f t i).trans (start_mass_bound f))
  have nn := (g r rm).2.2
  have fit : r.2.natAbs ≤ 2^(2*sourceSize f) := by
    have eq := Int.ofNat_natAbs_of_nonneg nn
    rw [←eq] at bound
    exact_mod_cast bound
  have size := Nat.size_le_size fit
  rw [Nat.size_pow] at size
  rw [length_encIntBin]
  omega

private theorem name_bits (f : WeightedFormula) (t : Int) (i : Nat) (r : WeightedRow)
    (rm : r ∈ (tick rule t)^[i] (start f)) (l : Lit) (lm : l ∈ r.1) :
    (L l).length ≤ 2*sourceSize f+2 := by
  have input := rounds_names spec f t i l.1 ((names_iff _ _).mpr ⟨r,rm,carries_exact.mpr ⟨l,lm,rfl⟩⟩)
  have length := (length_le_encList_of_mem N input).trans (Nat.le_add_left (V (names f)).length (Ws f).length)
  rw [length_encPair,encBool_apply]
  simp only [List.length_singleton]
  unfold sourceSize
  omega

private def rowCap (n : Nat) : Nat := 2*(n*(2*(2*n+2)+1))+1+(2*n+2)
private def storageCap (n : Nat) : Nat := n*(2*rowCap n+1)

private theorem encoded_row_bound (f : WeightedFormula) (t : Int) (i : Nat) (r : WeightedRow)
    (rm : r ∈ (tick rule t)^[i] (start f)) : (W r).length ≤ rowCap (sourceSize f) := by
  have count := (width_bound spec f t i r rm).trans (input_positions f)
  have each := name_bits spec f t i r rm
  have row := (length_encList_le L r.1 each).trans (Nat.mul_le_mul_right _ count)
  change (R r.1).length ≤ sourceSize f*(2*(2*sourceSize f+2)+1) at row
  have weight := weight_bits spec f t i r rm
  rw [length_encPair]
  unfold rowCap
  omega

theorem storage_bound (f : WeightedFormula) (t : Int) (i : Nat) :
    (Ws ((tick rule t)^[i] (start f))).length ≤ storageCap (sourceSize f) :=
  (length_encList_le W _ (encoded_row_bound spec f t i)).trans
    (Nat.mul_le_mul_right _ ((rounds_rows spec f t i).trans (input_rows f)))

theorem core_poly (step : ComputableInPolyTime (fun p : WeightedFormula×Int=>rule p.2 p.1) X O) :
    ComputableInPolyTime (fun p : WeightedFormula×Int=>core rule p.1 p.2) X Ws := by
  let f := fst Ws I
  let n : PolyBounded (fun p : WeightedFormula×Int=>(X p).length) (fun p=>sourceSize p.1) :=
    f.polyBounded_length.add (names_poly.comp f).polyBounded_length
  have row : PolyBounded (fun p : WeightedFormula×Int=>(X p).length) (fun p=>rowCap (sourceSize p.1)) := by
    unfold rowCap
    exact (((PolyBounded.const 2).mul (n.mul (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul n).add (.const 2))).add (.const 1)))).add
      (.const 1)).add (((PolyBounded.const 2).mul n).add (.const 2))
  have cap : PolyBounded (fun p : WeightedFormula×Int=>(X p).length) (fun p=>storageCap (sourceSize p.1)) :=
    n.mul (((PolyBounded.const 2).mul row).add (.const 1))
  exact iterateWith (step:=fun (p : WeightedFormula×Int) g=>tick rule p.2 g)
    (id' (encIn:=X)) ((length_list N).comp (names_poly.comp f)) (start_poly.comp f)
    ((tick_poly step).comp ((snd X Ws).prod (fst X Ws).snd'))
    cap (fun p i _=>storage_bound spec p.1 p.2 i)

#print axioms normalize_exact
#print axioms normalize_mass
#print axioms core_fixed
#print axioms core_exact
#print axioms rounds_mass
#print axioms core_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.MassClosure
