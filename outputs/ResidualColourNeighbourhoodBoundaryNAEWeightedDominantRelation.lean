import ResidualColourNeighbourhoodBoundaryNAEWeightedOpposedClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Dominant

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Closure (names_iff prepare_names prepare_weight prepare_good prepare_length)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def preferred (v : Nat) (l : Lit) (a : Nat→Bool) : Nat→Bool :=
  assignAt a v (!(l.eval a))

def replaceLit (v : Nat) (l q : Lit) : Lit :=
  if q.1=v then (l.1,q.2 != l.2) else q

def replaceRow (v : Nat) (l : Lit) (r : Row) : Row :=
  r.map (replaceLit v l)

def replace (v : Nat) (l : Lit) (f : WeightedFormula) : WeightedFormula :=
  f.map (fun r=>(replaceRow v l r.1,r.2))

theorem literal_replace (v : Nat) (l q : Lit) (a : Nat→Bool) :
    (replaceLit v l q).eval a=q.eval (preferred v l a) := by
  rcases l with ⟨x,s⟩
  rcases q with ⟨y,t⟩
  by_cases h : y=v
  · subst y
    cases s <;> cases t <;> cases e : a x <;> simp [replaceLit,preferred,assignAt,Literal.eval,e]
  · simp [replaceLit,preferred,assignAt,Literal.eval,h]

theorem row_replace (v : Nat) (l : Lit) (r : Row) (a : Nat→Bool) :
    (replaceRow v l r).eval a=r.eval (preferred v l a) := by
  induction r with
  | nil => rfl
  | cons q rs ih =>
    change ((replaceLit v l q).eval a || (replaceRow v l rs).eval a)=_
    rw [literal_replace,ih,Clause.eval_cons]

private theorem preferred_neg (v : Nat) (l : Lit) (a : Nat→Bool) :
    preferred v l (fun x=> !(a x))=(fun x=> !(preferred v l a x)) := by
  funext x
  by_cases h : x=v
  · subst x
    rcases l with ⟨y,b⟩
    cases b <;> cases e : a y <;> simp [preferred,assignAt,Literal.eval,e]
  · simp [preferred,assignAt,h]

theorem replace_penalty (v : Nat) (l : Lit) (r : WeightedRow) (a : Nat→Bool) :
    penalty r.2 (replaceRow v l r.1) a=penalty r.2 r.1 (preferred v l a) := by
  unfold penalty
  rw [row_replace,row_replace,preferred_neg]

theorem replace_cost (v : Nat) (l : Lit) (f : WeightedFormula) (a : Nat→Bool) :
    cost (replace v l f) a=cost f (preferred v l a) := by
  unfold replace cost
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  exact replace_penalty v l r a

/-- Only rows which can increase when the relation is enforced are charged. -/
def hazard (v : Nat) (l : Lit) (r : WeightedRow) : Bool :=
  carries v r.1 && !tautology (replaceRow v l r.1)

def danger (v : Nat) (l : Lit) (f : WeightedFormula) : Int :=
  ((f.filter (hazard v l)).map Prod.snd).sum

private theorem penalty_upper (r : WeightedRow) (a : Nat→Bool) (nn : 0≤r.2) :
    penalty r.2 r.1 a≤r.2 := by
  unfold penalty
  split <;> omega

private theorem tautology_zero (r : Row) (w : Int) (a : Nat→Bool) (h : tautology r=true) :
    penalty w r a=0 := by
  have eq := clean_weighted_cost (r,w) a
  simp [cleanWeighted,clean,h,cost] at eq
  exact eq.symm

theorem hazard_bound (v : Nat) (l : Lit) (r : WeightedRow) (a : Nat→Bool) (nn : 0≤r.2) :
    penalty r.2 r.1 (preferred v l a)≤
      penalty r.2 r.1 a+(if hazard v l r then r.2 else 0) := by
  have low := penalty_nonnegative nn r.1 a
  have upper := penalty_upper r (preferred v l a) nn
  cases h : carries v r.1
  · have same := weighted_penalty_assign_outside r a v (!(l.eval a)) h
    change penalty r.2 r.1 (preferred v l a)=penalty r.2 r.1 a at same
    simp [hazard,h,same]
  · cases taut : tautology (replaceRow v l r.1)
    · simp [hazard,h,taut]
      omega
    · have zero := tautology_zero (replaceRow v l r.1) r.2 a taut
      rw [replace_penalty] at zero
      simp [hazard,h,taut,zero,low]

theorem danger_bound (v : Nat) (l : Lit) (f : WeightedFormula) (a : Nat→Bool)
    (nn : ∀ r∈f,0≤r.2) :
    cost f (preferred v l a)≤cost f a+danger v l f := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have head := hazard_bound v l r a (nn r List.mem_cons_self)
    have tail := ih (fun q qm=>nn q (List.mem_cons_of_mem _ qm))
    have eq : danger v l (r::rs)=(if hazard v l r then r.2 else 0)+danger v l rs := by
      cases h : hazard v l r <;> simp [danger,h]
    change penalty r.2 r.1 (preferred v l a)+cost rs (preferred v l a)≤_
    rw [eq]
    change _≤penalty r.2 r.1 a+cost rs a+((if hazard v l r then r.2 else 0)+danger v l rs)
    omega

def anchor (v : Nat) (r : WeightedRow) : Lit := (orient v r).1.headD (0,true)

theorem binary_orientation (v : Nat) (r : WeightedRow) (shape : (r.1.map Prod.fst).Nodup)
    (hit : carries v r.1=true) (width : r.1.length=2) :
    (orient v r).1=[anchor v r] := by
  have live := orient_live v r shape hit (by omega)
  have short := Opposed.orient_width_strict v r hit
  have len : (orient v r).1.length=1 := by
    have pos := List.length_pos_of_ne_nil live
    omega
  obtain ⟨l,e⟩ := List.length_eq_one_iff.mp len
  simp [anchor,e]

theorem anchor_off (v : Nat) (r : WeightedRow) (shape : (r.1.map Prod.fst).Nodup)
    (hit : carries v r.1=true) (width : r.1.length=2) : (anchor v r).1≠v := by
  have h := orient_off v r
  rw [binary_orientation v r shape hit width] at h
  intro e
  exact Bool.false_ne_true (h.symm.trans (carries_exact.mpr ⟨_,List.mem_cons_self,e⟩))

theorem anchor_in_original (v : Nat) (r : WeightedRow) (shape : (r.1.map Prod.fst).Nodup)
    (hit : carries v r.1=true) (width : r.1.length=2) : carries (anchor v r).1 r.1=true := by
  by_contra no
  have off : carries (anchor v r).1 r.1=false := Bool.eq_false_iff.mpr no
  have h := Closure.orient_subset v (anchor v r).1 r off
  rw [binary_orientation v r shape hit width] at h
  exact Bool.false_ne_true (h.symm.trans (carries_exact.mpr ⟨_,List.mem_cons_self,rfl⟩))

theorem binary_penalty (v : Nat) (r : WeightedRow) (a : Nat→Bool)
    (shape : (r.1.map Prod.fst).Nodup) (hit : carries v r.1=true) (width : r.1.length=2) :
    penalty r.2 r.1 a=if a v==(anchor v r).eval a then r.2 else 0 := by
  rw [←orient_penalty v r a shape hit]
  change penalty r.2 ((v,true)::(orient v r).1) a=_
  rw [binary_orientation v r shape hit width]
  generalize eq : anchor v r=l
  rcases l with ⟨x,b⟩
  cases b <;> cases h : a v <;> cases e : a x <;>
    simp [penalty,Clause.eval_cons,Clause.eval_nil,Literal.eval,h,e]

theorem dominant_context (v : Nat) (r : WeightedRow) (f : WeightedFormula) (t : Int)
    (shape : (r.1.map Prod.fst).Nodup) (hit : carries v r.1=true) (width : r.1.length=2)
    (nn : 0≤r.2) (allnn : ∀ q∈f,0≤q.2) (guard : danger v (anchor v r) f≤r.2) :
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
    refine ⟨a,?_⟩
    rw [replace_cost]
    change cost f (preferred v l a)≤t
    have old : penalty r.2 r.1 a+cost f a≤t := paid
    have bound := danger_bound v l f a allnn
    by_cases same : a v= !(l.eval a)
    · have eq : preferred v l a=a := by
        funext x
        by_cases h : x=v <;> simp [preferred,assignAt,h,same]
      rw [eq]
      have lo := penalty_nonnegative nn r.1 a
      omega
    · have bad : penalty r.2 r.1 a=r.2 := by
        have e := binary_penalty v r a shape hit width
        change _=if a v==l.eval a then r.2 else 0 at e
        cases h : a v <;> cases j : l.eval a <;> simp [h,j] at same e ⊢
        all_goals exact e
      rw [bad] at old
      change danger v l f≤r.2 at guard
      omega
  · rintro ⟨a,paid⟩
    rw [replace_cost] at paid
    exact ⟨preferred v l a,by
      change penalty r.2 r.1 (preferred v l a)+cost f (preferred v l a)≤t
      rw [good,zero_add]
      exact paid⟩

def ready (f : WeightedFormula) (v : Nat) (r : WeightedRow) : Bool :=
  carries v r.1 && (r.1.length==2) && decide (danger v (anchor v r) (f.erase r)≤r.2)

def select (f : WeightedFormula) (v : Nat) : Option WeightedRow := f.find? (ready f v)

def rawAt (f : WeightedFormula) (v : Nat) : Option WeightedFormula :=
  match select f v with
  | none=>none
  | some r=>some (replace v (anchor v r) (f.erase r))

theorem raw_data (f out : WeightedFormula) (v : Nat) (h : rawAt f v=some out) :
    ∃ r∈f,carries v r.1=true ∧ r.1.length=2 ∧ danger v (anchor v r) (f.erase r)≤r.2 ∧
      out=replace v (anchor v r) (f.erase r) := by
  cases e : select f v with
  | none => simp [rawAt,e] at h
  | some r =>
    have tests : ready f v r=true := List.find?_some e
    have full : (carries v r.1=true ∧ r.1.length=2) ∧ danger v (anchor v r) (f.erase r)≤r.2 := by
      simpa [ready,Bool.and_eq_true] using tests
    exact ⟨r,List.mem_of_find?_eq_some e,full.1.1,full.1.2,full.2,by simpa [rawAt,e] using h.symm⟩

theorem raw_exact (f out : WeightedFormula) (v : Nat) (t : Int) (g : Good f)
    (found : rawAt f v=some out) : FeasibleAt f t↔FeasibleAt out t := by
  obtain ⟨r,rm,hit,width,guard,rfl⟩ := raw_data f out v found
  have perm := List.perm_cons_erase rm
  have eq : FeasibleAt f t↔FeasibleAt (r::f.erase r) t :=
    exists_congr (fun a=>by rw [cost_perm perm a])
  exact eq.trans (dominant_context v r (f.erase r) t (g r rm).1 hit width (g r rm).2.2
    (fun q qm=>(g q (List.erase_subset qm)).2.2) guard)

theorem replace_positions (v : Nat) (l : Lit) (f : WeightedFormula) :
    Opposed.positions (replace v l f)=Opposed.positions f := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    change Opposed.positions ((replaceRow v l r.1,r.2)::replace v l rs)=_
    rw [Opposed.positions_cons,Opposed.positions_cons,ih]
    simp [replaceRow]

theorem raw_positions (f out : WeightedFormula) (v : Nat) (hit : rawAt f v=some out) :
    Opposed.positions out<Opposed.positions f := by
  obtain ⟨r,rm,_,width,_,rfl⟩ := raw_data f out v hit
  have e := Opposed.positions_perm (List.perm_cons_erase rm)
  rw [Opposed.positions_cons,width] at e
  rw [replace_positions]
  omega

theorem raw_length (f out : WeightedFormula) (v : Nat) (hit : rawAt f v=some out) :
    out.length≤f.length := by
  obtain ⟨r,rm,_,_,_,rfl⟩ := raw_data f out v hit
  exact (List.length_map ..).le.trans (List.erase_sublist.length_le)

theorem raw_weight (f out : WeightedFormula) (v : Nat) (g : Good f) (hit : rawAt f v=some out)
    (K : Int) (upper : ∀ r∈f,r.2≤K) :
    ∀ q∈out,0≤q.2 ∧ q.2≤K := by
  obtain ⟨r,rm,_,_,_,rfl⟩ := raw_data f out v hit
  intro q qm
  obtain ⟨s,sm,rfl⟩ := List.mem_map.mp qm
  have sf := List.erase_subset sm
  exact ⟨(g s sf).2.2,upper s sf⟩

theorem raw_names (f out : WeightedFormula) (v x : Nat) (g : Good f) (hit : rawAt f v=some out)
    (off : ¬x∈names f) : ¬x∈names out := by
  obtain ⟨r,rm,rh,width,_,rfl⟩ := raw_data f out v hit
  have anchorMem := anchor_in_original v r (g r rm).1 rh width
  intro yes
  obtain ⟨q,qm,qhit⟩ := (names_iff _ _).mp yes
  obtain ⟨s,sm,rfl⟩ := List.mem_map.mp qm
  obtain ⟨l,lm,e⟩ := carries_exact.mp qhit
  obtain ⟨z,zm,rfl⟩ := List.mem_map.mp lm
  unfold replaceLit at e
  split at e
  · exact off ((names_iff _ _).mpr ⟨r,rm,by rw [←e]; exact anchorMem⟩)
  · exact off ((names_iff _ _).mpr ⟨s,List.erase_subset sm,carries_exact.mpr ⟨z,zm,e⟩⟩)

#print axioms replace_penalty
#print axioms danger_bound
#print axioms dominant_context
#print axioms raw_exact
#print axioms raw_positions
#print axioms raw_names

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Dominant

