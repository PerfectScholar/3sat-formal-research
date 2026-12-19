import ResidualColourNeighbourhoodBoundaryNAEWeightedRelationClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ThresholdRelation

open Dominant (anchor preferred replace replace_cost binary_penalty anchor_off)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

theorem cost_nonnegative (f : WeightedFormula) (a : Nat→Bool)
    (nn : ∀ r∈f,0≤r.2) : 0≤cost f a := by
  induction f with
  | nil => simp [cost]
  | cons r rs ih =>
    have head := penalty_nonnegative (nn r List.mem_cons_self) r.1 a
    have tail := ih (fun q qm=>nn q (List.mem_cons_of_mem _ qm))
    change 0≤penalty r.2 r.1 a+cost rs a
    omega

/-- Any independently certified lower bound on the other rows can be charged first. -/
theorem force_context (v : Nat) (r : WeightedRow) (f : WeightedFormula) (t low : Int)
    (shape : (r.1.map Prod.fst).Nodup) (hit : carries v r.1=true) (width : r.1.length=2)
    (lower : ∀ a,low≤cost f a) (heavy : t<r.2+low) :
    FeasibleAt (r::f) t↔FeasibleAt (replace v (anchor v r) f) t := by
  let l := anchor v r
  have ne : l.1≠v := anchor_off v r shape hit width
  have good (a : Nat→Bool) : penalty r.2 r.1 (preferred v l a)=0 := by
    have read := binary_penalty v r (preferred v l a) shape hit width
    change _=if preferred v l a v==l.eval (preferred v l a) then r.2 else 0 at read
    have av : preferred v l a v= !(l.eval a) := by simp [preferred,assignAt]
    have lv : l.eval (preferred v l a)=l.eval a := by simp [Literal.eval,preferred,assignAt,ne]
    rw [av,lv] at read
    cases h : l.eval a <;> simpa [h] using read
  constructor
  · rintro ⟨a,paid⟩
    have old : penalty r.2 r.1 a+cost f a≤t := paid
    have read := binary_penalty v r a shape hit width
    change _=if a v==l.eval a then r.2 else 0 at read
    have lowerA := lower a
    have h : a v= !(l.eval a) := by
      cases av : a v <;> cases lv : l.eval a <;> simp [av,lv] at read ⊢ <;> omega
    have fixed : preferred v l a=a := by
      funext x
      by_cases e : x=v <;> simp [preferred,assignAt,e,h]
    refine ⟨a,?_⟩
    rw [replace_cost]
    change cost f (preferred v l a)≤t
    rw [fixed]
    have zero := good a
    rw [fixed] at zero
    rw [zero,zero_add] at old
    exact old
  · rintro ⟨a,paid⟩
    rw [replace_cost] at paid
    exact ⟨preferred v l a,by
      change penalty r.2 r.1 (preferred v l a)+cost f (preferred v l a)≤t
      rw [good,zero_add]
      exact paid⟩

theorem force_nonnegative (v : Nat) (r : WeightedRow) (f : WeightedFormula) (t : Int)
    (shape : (r.1.map Prod.fst).Nodup) (hit : carries v r.1=true) (width : r.1.length=2)
    (nn : ∀ q∈f,0≤q.2) (heavy : t<r.2) :
    FeasibleAt (r::f) t↔FeasibleAt (replace v (anchor v r) f) t :=
  force_context v r f t 0 shape hit width (fun a=>cost_nonnegative f a nn) (by omega)

def ready (v : Nat) (t : Int) (r : WeightedRow) : Bool :=
  carries v r.1 && (r.1.length==2) && decide (t<r.2)

def select (f : WeightedFormula) (v : Nat) (t : Int) : Option WeightedRow :=
  f.find? (ready v t)

def rawAt (f : WeightedFormula) (v : Nat) (t : Int) : Option WeightedFormula :=
  match select f v t with
  | none => none
  | some r => some (replace v (anchor v r) (f.erase r))

theorem raw_exact (f out : WeightedFormula) (v : Nat) (t : Int) (g : Good f)
    (found : rawAt f v t=some out) : FeasibleAt f t↔FeasibleAt out t := by
  cases h : select f v t with
  | none => simp [rawAt,h] at found
  | some r =>
    have rm := List.mem_of_find?_eq_some h
    have tests : ready v t r=true := List.find?_some h
    have full : (carries v r.1=true ∧ r.1.length=2) ∧ t<r.2 := by
      simpa [ready,Bool.and_eq_true] using tests
    have eq : out=replace v (anchor v r) (f.erase r) := by simpa [rawAt,h] using found.symm
    subst out
    have perm := List.perm_cons_erase rm
    have equiv : FeasibleAt f t↔FeasibleAt (r::f.erase r) t :=
      exists_congr (fun a=>by rw [cost_perm perm a])
    exact equiv.trans (force_nonnegative v r (f.erase r) t (g r rm).1 full.1.1 full.1.2
      (fun q qm=>(g q (List.erase_subset qm)).2.2) full.2)

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev Y := encPair (encPair Ws N) I
private abbrev O := encOption Ws

theorem ready_poly : ComputableInPolyTime (fun p : ((WeightedFormula×Nat)×Int)×WeightedRow=>
    ready p.1.1.2 p.1.2 p.2) (encPair Y W) B := by
  let frame := fst Y W
  let v := frame.fst'.snd'
  let r := snd Y W
  let found := contains ((map (fst N B)).comp r.fst') v
  let two := beq ((length_list_binary L).comp r.fst') (const 2)
  let heavy := bool_not.comp (intBin_le' r.snd' frame.snd')
  refine (bool_and' (bool_and' found two) heavy).of_enc_eq ?_
  intro p
  have h : decide (p.1.2 < p.2.2) = !decide (p.2.2 ≤ p.1.2) := by
    by_cases h' : p.2.2 ≤ p.1.2
    · simp [h',show ¬p.1.2 < p.2.2 by omega]
    · simp [h',show p.1.2 < p.2.2 by omega]
  simp [ready,Function.comp_apply,carries,h]

theorem select_poly : ComputableInPolyTime (fun p : (WeightedFormula×Nat)×Int=>select p.1.1 p.1.2 p.2)
    Y (encOption W) :=
  findWithInput (test:=fun (p : (WeightedFormula×Nat)×Int) r=>ready p.1.2 p.2 r) (fst _ I).fst' ready_poly

theorem raw_at_poly : ComputableInPolyTime (fun p : (WeightedFormula×Nat)×Int=>rawAt p.1.1 p.1.2 p.2) Y O := by
  let frame := fst Y W
  let f := frame.fst'.fst'
  let v := frame.fst'.snd'
  let r := snd Y W
  let l := Dominant.anchor_poly.comp (v.prod r)
  let rest := Opposed.erase_poly.comp (f.prod r)
  let body := (optionSome Ws).comp (Dominant.replace_poly.comp ((v.prod l).prod rest))
  refine (optionElimWithInput (body:=fun (p : (WeightedFormula×Nat)×Int) r=>
    some (replace p.1.2 (anchor p.1.2 r) (p.1.1.erase r)))
    select_poly (const (encOut:=O) none) body).of_enc_eq ?_
  intro p
  cases h : select p.1.1 p.1.2 p.2 <;> simp [rawAt,h]

#print axioms raw_exact
#print axioms raw_at_poly

#print axioms force_context
#print axioms force_nonnegative

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ThresholdRelation
