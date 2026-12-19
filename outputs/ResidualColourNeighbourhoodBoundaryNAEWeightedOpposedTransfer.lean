import ResidualColourNeighbourhoodBoundaryNAEWeightedGeneralPruningNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Opposed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Closure (names_iff prepare_names prepare_weight prepare_good prepare_length orient_width)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def opposed (r s : Row) : Bool :=
  r.all (fun l=>s.contains (opposite l)) && s.all (fun l=>r.contains (opposite l))

theorem opposed_read (r s : Row) (a : Nat→Bool) (h : opposed r s=true) :
    positive s a=negative r a ∧ negative s a=positive r a := by
  have both := Bool.and_eq_true_iff.mp h
  have forward : ∀ l∈r,opposite l∈s :=
    fun l lm=>List.contains_iff_mem.mp (List.all_eq_true.mp both.1 l lm)
  have backward : ∀ l∈s,opposite l∈r :=
    fun l lm=>List.contains_iff_mem.mp (List.all_eq_true.mp both.2 l lm)
  have read (c : Nat→Bool) :
      s.eval c=r.eval (fun v=> !(c v)) := by
    apply Bool.eq_iff_iff.mpr
    rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l,lm,yes⟩
      exact ⟨opposite l,backward l lm,by
        rcases l with ⟨v,b⟩
        cases b <;> cases q : c v <;> simp [opposite,q] at yes ⊢⟩
    · rintro ⟨l,lm,yes⟩
      exact ⟨opposite l,forward l lm,by
        rcases l with ⟨v,b⟩
        cases b <;> cases q : c v <;> simp [opposite,q] at yes ⊢⟩
  exact ⟨read a,by simpa [positive,negative] using read (fun v=> !(a v))⟩

/-- The cheaper oriented arm becomes a tail debit; only the difference
    continues to constrain the pivot. -/
def transfer (v : Nat) (r s : WeightedRow) : WeightedFormula :=
  if r.2 ≤ s.2 then [(r.1,r.2),source v (s.1,s.2-r.2)]
  else [(s.1,s.2),source v (r.1,r.2-s.2)]

theorem source_read (v : Nat) (r : WeightedRow) (a : Nat→Bool) :
    penalty (source v r).2 (source v r).1 a=
      armPay r.2 (positive r.1 a) (negative r.1 a) (a v) := by
  simp [source,penalty,Clause.eval_cons,Literal.eval,armPay,positive,negative,Bool.or_comm]

private theorem transfer_states (a b : Int) (x y p : Bool) (live : (x||y)=true) :
    armPay a x y p+armPay b y x p=
      if a≤b then (if x&&y then 0 else a)+armPay (b-a) y x p
      else (if x&&y then 0 else b)+armPay (a-b) x y p := by
  cases x <;> cases y <;> cases p <;> by_cases h : a≤b <;> simp [armPay,h] at *

theorem transfer_cost (v : Nat) (r s : WeightedRow) (a : Nat→Bool)
    (live : r.1≠[]) (h : opposed r.1 s.1=true) :
    cost (transfer v r s) a=cost [source v r,source v s] a := by
  have eq := opposed_read r.1 s.1 a h
  have part := transfer_states r.2 s.2 (positive r.1 a) (negative r.1 a) (a v) (tail_live r.1 a live)
  change _=penalty (source v r).2 (source v r).1 a+(penalty (source v s).2 (source v s).1 a+0)
  rw [add_zero,source_read,source_read,eq.1,eq.2,part]
  unfold transfer
  split
  · simp only [cost,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero]
    rw [source_read]
    change (if positive r.1 a&&negative r.1 a then 0 else r.2)+
      armPay (s.2-r.2) (positive s.1 a) (negative s.1 a) (a v)=_
    rw [eq.1,eq.2]
  · simp only [cost,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero]
    rw [source_read]
    change (if positive s.1 a&&negative s.1 a then 0 else s.2)+
      armPay (r.2-s.2) (positive r.1 a) (negative r.1 a) (a v)=_
    rw [eq.1,eq.2,Bool.and_comm (negative r.1 a)]

theorem transfer_weight (v : Nat) (r s : WeightedRow) (K : Int)
    (rn : 0 ≤ r.2) (sn : 0 ≤ s.2) (rk : r.2≤K) (sk : s.2≤K) :
    ∀ q∈transfer v r s,0≤q.2 ∧ q.2≤K := by
  unfold transfer
  split
  · intro q hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨rn,rk⟩
    · obtain rfl := List.mem_singleton.mp hm
      change 0 ≤ s.2-r.2 ∧ s.2-r.2≤K
      omega
  · intro q hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨sn,sk⟩
    · obtain rfl := List.mem_singleton.mp hm
      change 0≤r.2-s.2 ∧ r.2-s.2≤K
      omega

theorem transfer_off (v x : Nat) (r s : WeightedRow)
    (ne : x≠v) (ro : carries x r.1=false) (so : carries x s.1=false) :
    ∀ q∈transfer v r s,carries x q.1=false := by
  have sourceOff (q : WeightedRow) (off : carries x q.1=false) :
      carries x (source v q).1=false := by
    change carries x ([(v,true)]++q.1)=false
    rw [Closure.carries_append,off]
    simp [carries,ne]
  unfold transfer
  split
  · intro q qm
    rcases List.mem_cons.mp qm with rfl | hm
    · exact ro
    · obtain rfl := List.mem_singleton.mp hm
      exact sourceOff (s.1,s.2-r.2) so
  · intro q qm
    rcases List.mem_cons.mp qm with rfl | hm
    · exact so
    · obtain rfl := List.mem_singleton.mp hm
      exact sourceOff (r.1,r.2-s.2) ro

theorem orient_width_strict (v : Nat) (r : WeightedRow) (hit : carries v r.1=true) :
    (orient v r).1.length<r.1.length := by
  obtain ⟨l,lm,e⟩ := carries_exact.mp hit
  have tail : (tailAt v r.1).length<r.1.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨l,lm,by simp [e]⟩
  unfold orient fused
  have left : tailAt v [(v,false)]=[] := by simp [tailAt]
  rw [left]
  simp only [List.nil_append]
  split <;> simpa using tail

def positions (f : WeightedFormula) : Nat := (names f).length

theorem positions_cons (r : WeightedRow) (f : WeightedFormula) :
    positions (r::f)=r.1.length+positions f := by
  simp [positions,names,CNF.vars]

theorem positions_append (f g : WeightedFormula) :
    positions (f++g)=positions f+positions g := by
  induction f with
  | nil => simp [positions,names,CNF.vars]
  | cons r f ih => simp [positions_cons,ih,Nat.add_assoc]

theorem positions_perm {f g : WeightedFormula} (h : f.Perm g) :
    positions f=positions g := by
  have read (f : WeightedFormula) : positions f=(f.map (fun r=>r.1.length)).sum := by
    induction f with
    | nil => rfl
    | cons r f ih => simp [positions_cons,ih]
  rw [read,read]
  exact (h.map _).sum_eq

theorem transfer_positions (v : Nat) (r s : WeightedRow) :
    positions (transfer v r s)=r.1.length+s.1.length+1 := by
  unfold transfer
  split <;> simp [source,positions,names,CNF.vars] <;> omega

theorem canonical_row_positions (r : WeightedRow) : positions (canonicalRow r)≤r.1.length := by
  unfold canonicalRow cleanWeighted clean
  split
  · simp [positions,names,CNF.vars]
  · change positions [zeroize (r.1.dedup,r.2)]≤_
    rw [positions_cons]
    have bound := (List.dedup_sublist r.1).length_le
    unfold zeroize
    split <;> simp [positions,names,CNF.vars]
    exact bound

theorem canonical_positions (f : WeightedFormula) : positions (canonical f)≤positions f := by
  induction f with
  | nil => exact le_rfl
  | cons r f ih =>
    change positions (canonicalRow r++canonical f)≤positions (r::f)
    rw [positions_append,positions_cons]
    have h := canonical_row_positions r
    omega

theorem prepare_positions (f : WeightedFormula) : positions (prepare f)≤positions f := by
  have h : (prepare f).Sublist (canonical f) := List.filter_sublist
  have len : positions (prepare f)≤positions (canonical f) := by
    unfold positions names CNF.vars
    simp only [List.length_map]
    exact ((h.map Prod.fst).flatten).length_le
  exact len.trans (canonical_positions f)

abbrev Pair := WeightedRow×WeightedRow

def pairs (f : WeightedFormula) : List Pair :=
  f.flatMap (fun r=>(f.erase r).map (fun s=>(r,s)))

def ready (v : Nat) (p : Pair) : Bool :=
  carries v p.1.1 && carries v p.2.1 && opposed (orient v p.1).1 (orient v p.2).1

def select (f : WeightedFormula) (v : Nat) : Option Pair :=
  (pairs f).find? (ready v)

theorem select_info (f : WeightedFormula) (v : Nat) (p : Pair) (hit : select f v=some p) :
    p.1∈f ∧ p.2∈f.erase p.1 ∧ carries v p.1.1=true ∧ carries v p.2.1=true ∧
      opposed (orient v p.1).1 (orient v p.2).1=true := by
  have mem : p∈pairs f := List.mem_of_find?_eq_some hit
  have yes : ready v p=true := List.find?_some hit
  obtain ⟨r,rm,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨s,sm,rfl⟩ := List.mem_map.mp hm
  exact ⟨rm,sm,by simpa [ready,Bool.and_eq_true,and_assoc] using yes⟩

def rawAt (f : WeightedFormula) (v : Nat) : Option WeightedFormula :=
  match select f v with
  | none => none
  | some p=>some (transfer v (orient v p.1) (orient v p.2)++(f.erase p.1).erase p.2)

theorem raw_data (f out : WeightedFormula) (v : Nat) (hit : rawAt f v=some out) :
    ∃ r∈f,∃ s∈f.erase r,carries v r.1=true ∧ carries v s.1=true ∧
      opposed (orient v r).1 (orient v s).1=true ∧
      out=transfer v (orient v r) (orient v s)++(f.erase r).erase s := by
  cases h : select f v with
  | none => simp [rawAt,h] at hit
  | some p =>
    have info := select_info f v p h
    exact ⟨p.1,info.1,p.2,info.2.1,info.2.2.1,info.2.2.2.1,info.2.2.2.2,
      by simpa [rawAt,h] using hit.symm⟩

private theorem pair_perm (f : WeightedFormula) (r s : WeightedRow) (rm : r∈f) (sm : s∈f.erase r) :
    (r::s::(f.erase r).erase s).Perm f :=
  (List.Perm.cons r (List.perm_cons_erase sm).symm).trans (List.perm_cons_erase rm).symm

theorem raw_cost (f out : WeightedFormula) (v : Nat) (g : Good f) (hit : rawAt f v=some out) (a : Nat→Bool) :
    cost out a=cost f a := by
  obtain ⟨r,rm,s,sm,rh,sh,opp,rfl⟩ := raw_data f out v hit
  have sr := List.erase_subset sm
  have rp := orient_penalty v r a (g r rm).1 rh
  have sp := orient_penalty v s a (g s sr).1 sh
  have wide : 2≤r.1.length := by
    exact good_hit_wide g (mem_hits.mpr ⟨rm,rh⟩)
  rw [weighted_cost_append,transfer_cost v _ _ a (orient_live v r (g r rm).1 rh wide) opp]
  change penalty (source v (orient v r)).2 (source v (orient v r)).1 a+
    (penalty (source v (orient v s)).2 (source v (orient v s)).1 a+0)+
      cost ((f.erase r).erase s) a=_
  rw [rp,sp,add_zero,add_assoc]
  exact cost_perm (pair_perm f r s rm sm) a

theorem raw_positions_strict (f out : WeightedFormula) (v : Nat) (hit : rawAt f v=some out) :
    positions out<positions f := by
  obtain ⟨r,rm,s,sm,rh,sh,_,rfl⟩ := raw_data f out v hit
  have old := positions_perm (pair_perm f r s rm sm)
  rw [positions_cons,positions_cons] at old
  rw [positions_append,transfer_positions]
  have a := orient_width_strict v r rh
  have b := orient_width_strict v s sh
  omega

theorem raw_weight (f out : WeightedFormula) (v : Nat) (g : Good f) (hit : rawAt f v=some out)
    (K : Int) (upper : ∀ r∈f,r.2≤K) :
    ∀ q∈out,0≤q.2 ∧ q.2≤K := by
  obtain ⟨r,rm,s,sm,_,_,_,rfl⟩ := raw_data f out v hit
  have sr := List.erase_subset sm
  intro q qm
  rcases List.mem_append.mp qm with hm | hm
  · exact transfer_weight v (orient v r) (orient v s) K (g r rm).2.2 (g s sr).2.2 (upper r rm) (upper s sr) q hm
  · have orig := List.erase_subset (List.erase_subset hm)
    exact ⟨(g q orig).2.2,upper q orig⟩

theorem raw_names (f out : WeightedFormula) (v x : Nat) (hit : rawAt f v=some out)
    (off : ¬x∈names f) : ¬x∈names out := by
  obtain ⟨r,rm,s,sm,rh,sh,_,rfl⟩ := raw_data f out v hit
  have sr := List.erase_subset sm
  have ne : x≠v := by
    intro e
    subst x
    exact off ((names_iff _ _).mpr ⟨r,rm,rh⟩)
  have orig (q : WeightedRow) (qm : q∈f) : carries x q.1=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact off ((names_iff _ _).mpr ⟨q,qm,h⟩)
  intro h
  obtain ⟨q,qm,yes⟩ := (names_iff _ _).mp h
  have no : carries x q.1=false := by
    rcases List.mem_append.mp qm with hm | hm
    · exact transfer_off v x _ _ ne (Closure.orient_subset v x r (orig r rm))
        (Closure.orient_subset v x s (orig s sr)) q hm
    · exact orig q (List.erase_subset (List.erase_subset hm))
  exact Bool.false_ne_true (no.symm.trans yes)

def attempt (f : WeightedFormula) (v : Nat) : Option WeightedFormula :=
  if valid f then (rawAt (prepare f) v).map prepare else none

theorem attempt_exact (f out : WeightedFormula) (v : Nat) (hit : attempt f v=some out) (a : Nat→Bool) :
    cost out a=cost f a := by
  by_cases ok : valid f=true
  · cases h : rawAt (prepare f) v with
    | none => simp [attempt,ok,h] at hit
    | some g =>
      have eq : out=prepare g := by simpa [attempt,ok,h] using hit.symm
      have nn : ∀ r∈f,0≤r.2 := by simpa [valid,List.all_eq_true] using ok
      rw [eq,prepare_cost,raw_cost _ _ v (prepare_good f nn) h,prepare_cost]
  · simp [attempt,ok] at hit

theorem attempt_positions (f out : WeightedFormula) (v : Nat) (hit : attempt f v=some out) :
    positions out<positions f := by
  by_cases ok : valid f=true
  · cases h : rawAt (prepare f) v with
    | none => simp [attempt,ok,h] at hit
    | some g =>
      have eq : out=prepare g := by simpa [attempt,ok,h] using hit.symm
      rw [eq]
      exact (prepare_positions g).trans_lt ((raw_positions_strict _ _ v h).trans_le (prepare_positions f))
  · simp [attempt,ok] at hit

#print axioms transfer_cost
#print axioms transfer_weight
#print axioms raw_cost
#print axioms raw_positions_strict
#print axioms raw_weight
#print axioms raw_names
#print axioms attempt_exact
#print axioms attempt_positions

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Opposed

