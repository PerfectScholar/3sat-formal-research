import ResidualColourNeighbourhoodBoundaryNAEWeightedTriangleLowerNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleRelation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar (Coupling encCoupling)
open CanonicalResidual.NAE.QuadraticStar.Batch
open Closure (names_iff)
open Dominant (anchor preferred replace replaceLit replace_cost binary_penalty anchor_off anchor_in_original)
open TriangleLower (pack isBinary conditionalDebit scaledLower)
open Opposed (positions)
open MassClosure (RuleSpec)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def pivotOf (r : WeightedRow) : Nat := (r.1.headD (0,false)).1

theorem pivot_carries (r : WeightedRow) (width : r.1.length=2) : carries (pivotOf r) r.1=true := by
  rcases r with ⟨row,w⟩
  cases row with
  | nil => simp at width
  | cons l ls => exact carries_exact.mpr ⟨l,List.mem_cons_self,rfl⟩

def ready (ts : List TrianglePacking.Triangle) (slack : Int) (r : WeightedRow) : Bool :=
  isBinary r && decide (slack<(conditionalDebit ts r:Int))

def select (f : WeightedFormula) (t : Int) : Option WeightedRow :=
  let ts := pack f
  f.find? (ready ts (2*t-2*debit f))

def next (t : Int) (f : WeightedFormula) : Option WeightedFormula :=
  match select f t with
  | none => none
  | some r => some (replace (pivotOf r) (anchor (pivotOf r) r) (f.erase r))

theorem next_data (f out : WeightedFormula) (t : Int) (hit : next t f=some out) :
    ∃ r∈f,r.1.length=2 ∧ 2*t<2*debit f+(conditionalDebit (pack f) r:Int) ∧
      out=replace (pivotOf r) (anchor (pivotOf r) r) (f.erase r) := by
  cases h : select f t with
  | none => simp [next,h] at hit
  | some r =>
    have rm := List.mem_of_find?_eq_some h
    have tests : ready (pack f) (2*t-2*debit f) r=true := List.find?_some h
    have full : r.1.length=2 ∧ 2*t-2*debit f<(conditionalDebit (pack f) r:Int) := by
      simpa [ready,isBinary,Bool.and_eq_true] using tests
    exact ⟨r,rm,full.1,by omega,by simpa [next,h] using hit.symm⟩

theorem next_exact (f out : WeightedFormula) (t : Int) (g : Good f) (hit : next t f=some out) :
    FeasibleAt f t↔FeasibleAt out t := by
  obtain ⟨r,rm,width,guard,rfl⟩ := next_data f out t hit
  let v := pivotOf r
  let l := anchor v r
  have shape := (g r rm).1
  have carriesR := pivot_carries r width
  have ne : l.1≠v := anchor_off v r shape carriesR width
  have good (a : Nat→Bool) : penalty r.2 r.1 (preferred v l a)=0 := by
    have read := binary_penalty v r (preferred v l a) shape carriesR width
    change _=if preferred v l a v==l.eval (preferred v l a) then r.2 else 0 at read
    have av : preferred v l a v= !(l.eval a) := by simp [preferred,assignAt]
    have lv : l.eval (preferred v l a)=l.eval a := by simp [Literal.eval,preferred,assignAt,ne]
    rw [av,lv] at read
    cases h : l.eval a <;> simpa [h] using read
  have perm := List.perm_cons_erase rm
  constructor
  · rintro ⟨a,paid⟩
    have validRel : a v= !(l.eval a) := by
      by_contra off
      have read := binary_penalty v r a shape carriesR width
      change _=if a v==l.eval a then r.2 else 0 at read
      have bad : penalty r.2 r.1 a=r.2 := by
        cases av : a v <;> cases lv : l.eval a <;> simp [av,lv] at off read ⊢ <;> exact read
      have lower := TriangleLower.violated_lower f r a g rm width bad
      omega
    have fixed : preferred v l a=a := by
      funext x
      by_cases h : x=v <;> simp [preferred,assignAt,h,validRel]
    refine ⟨a,?_⟩
    rw [replace_cost]
    change cost (f.erase r) (preferred v l a)≤t
    rw [fixed]
    rw [cost_perm perm] at paid
    change penalty r.2 r.1 a+cost (f.erase r) a≤t at paid
    have zero := good a
    rw [fixed] at zero
    omega
  · rintro ⟨a,paid⟩
    rw [replace_cost] at paid
    refine ⟨preferred v l a,?_⟩
    rw [cost_perm perm]
    change penalty r.2 r.1 (preferred v l a)+cost (f.erase r) (preferred v l a)≤t
    rw [good,zero_add]
    exact paid

theorem next_spec : RuleSpec next := by
  constructor
  · intro t f out g hit
    exact next_exact f out t g hit
  · intro t f out _ hit
    obtain ⟨r,rm,width,_,rfl⟩ := next_data f out t hit
    have e := Opposed.positions_perm (List.perm_cons_erase rm)
    rw [Opposed.positions_cons,width] at e
    rw [Dominant.replace_positions]
    omega
  · intro t f out _ hit
    obtain ⟨r,_,_,_,rfl⟩ := next_data f out t hit
    exact (List.length_map ..).le.trans List.erase_sublist.length_le
  · intro t f out g hit q qm
    obtain ⟨r,_,_,_,rfl⟩ := next_data f out t hit
    obtain ⟨s,sm,rfl⟩ := List.mem_map.mp qm
    exact (g s (List.erase_subset sm)).2.2
  · intro t f out g hit
    obtain ⟨r,_,_,_,rfl⟩ := next_data f out t hit
    rw [SharedMeasure.replacement_mass]
    exact SharedMeasure.mass_sublist List.erase_sublist (fun q qm=>(g q qm).2.2)
  · intro t f out g hit x xm
    obtain ⟨r,rm,width,_,rfl⟩ := next_data f out t hit
    let v := pivotOf r
    have anchorMem := anchor_in_original v r (g r rm).1 (pivot_carries r width) width
    obtain ⟨q,qm,qhit⟩ := (names_iff _ _).mp xm
    obtain ⟨s,sm,rfl⟩ := List.mem_map.mp qm
    obtain ⟨l,lm,e⟩ := carries_exact.mp qhit
    obtain ⟨z,zm,rfl⟩ := List.mem_map.mp lm
    unfold replaceLit at e
    split at e
    · exact (names_iff _ _).mpr ⟨r,rm,by rw [←e]; exact anchorMem⟩
    · exact (names_iff _ _).mpr ⟨s,List.erase_subset sm,carries_exact.mpr ⟨z,zm,e⟩⟩

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W
private abbrev C := encCoupling
private abbrev Ts := encList (encPair C (encPair C C))
private abbrev X := encPair Ws I
private abbrev F := encPair Ws (encPair Ts I)

theorem ready_poly : ComputableInPolyTime
    (fun p : (List TrianglePacking.Triangle×Int)×WeightedRow=>ready p.1.1 p.1.2 p.2)
    (encPair (encPair Ts I) W) B := by
  let frame := fst (encPair Ts I) W
  let r := snd (encPair Ts I) W
  let fee := intBin_natCast.comp (TriangleLower.conditional_debit_poly.comp (frame.fst'.prod r))
  exact bool_and' (TriangleLower.is_binary_poly.comp r) (intBin_lt' frame.snd' fee)

theorem select_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>select p.1 p.2) X (encOption W) := by
  let f := fst Ws I
  let t := snd Ws I
  let d := TriangleLower.pack_poly.comp f
  let slack := intBin_sub' (intBin_mul' (const 2) t) (intBin_mul' (const 2) (debit_poly.comp f))
  have frame : ComputableInPolyTime (fun p : WeightedFormula×Int=>(p.1,pack p.1,2*p.2-2*debit p.1)) X F :=
    f.prod (d.prod slack)
  have scan : ComputableInPolyTime (fun p : WeightedFormula×(List TrianglePacking.Triangle×Int)=>
      p.1.find? (ready p.2.1 p.2.2)) F (encOption W) :=
    findWithInput (test:=fun (p : WeightedFormula×(List TrianglePacking.Triangle×Int)) r=>ready p.2.1 p.2.2 r)
      (fst Ws (encPair Ts I)) (ready_poly.comp ((fst F W).snd'.prod (snd F W)))
  refine (scan.comp frame).of_enc_eq ?_
  intro p
  rfl

private theorem pivot_poly : ComputableInPolyTime pivotOf W N :=
  (fst N B).comp ((headD (encA:=L) (0,false)).comp (fst (encClause N) I))

theorem next_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>next p.2 p.1) X (encOption Ws) := by
  let f := (fst X W).fst'
  let r := snd X W
  let v := pivot_poly.comp r
  let l := Dominant.anchor_poly.comp (v.prod r)
  let rest := Opposed.erase_poly.comp (f.prod r)
  let body := (optionSome Ws).comp (Dominant.replace_poly.comp ((v.prod l).prod rest))
  refine (optionElimWithInput (body:=fun (p : WeightedFormula×Int) r=>
    some (replace (pivotOf r) (anchor (pivotOf r) r) (p.1.erase r)))
    select_poly (const (encOut:=encOption Ws) none) body).of_enc_eq ?_
  intro p
  cases h : select p.1 p.2 <;> simp [next,h]

#print axioms next_exact
#print axioms next_spec
#print axioms next_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleRelation
