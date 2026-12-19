import ResidualColourNeighbourhoodBoundaryNAEWeightedClosureNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def armPay (w : Int) (pos neg pivot : Bool) : Int :=
  if (pos || pivot) && (neg || !pivot) then 0 else w

def conflict (xp xn yp yn : Bool) : Bool :=
  (xp && !xn && yn && !yp) || (xn && !xp && yp && !yn)

def crossPay (w : Int) (xp xn yp yn : Bool) : Int :=
  if conflict xp xn yp yn then w else 0

def excess (a b c : Int) : Int :=
  min a b+min a c-min a (b+c)

def overlapPay (w : Int) (xp xn yp yn zp zn : Bool) : Int :=
  if conflict xp xn yp yn && conflict xp xn zp zn then w else 0

theorem excess_nonnegative (a b c : Int) (an : 0≤a) (bn : 0≤b) (cn : 0≤c) :
    0≤excess a b c := by
  unfold excess
  omega

theorem exact_three_state (a b c : Int) (an : 0≤a) (bn : 0≤b) (cn : 0≤c)
    (xp xn yp yn zp zn : Bool)
    (xl : (xp||xn)=true) (yl : (yp||yn)=true) (zl : (zp||zn)=true) :
    min (armPay a xp xn false+armPay b yp yn false+armPay c zp zn false)
        (armPay a xp xn true+armPay b yp yn true+armPay c zp zn true)=
      crossPay (min a b) xp xn yp yn+crossPay (min a c) xp xn zp zn+
      crossPay (min b c) yp yn zp zn-
      overlapPay (excess a b c) xp xn yp yn zp zn-
      overlapPay (excess b a c) yp yn xp xn zp zn-
      overlapPay (excess c a b) zp zn xp xn yp yn := by
  cases xp <;> cases xn <;> cases yp <;> cases yn <;> cases zp <;> cases zn <;>
    simp [armPay,conflict,crossPay,overlapPay,excess] at * <;> omega

def positive (r : Row) (a : Nat→Bool) : Bool := r.eval a
def negative (r : Row) (a : Nat→Bool) : Bool := r.eval (fun v=> !(a v))

private theorem flip_eval (r : Row) (a : Nat→Bool) :
    Clause.eval a (r.map opposite)=negative r a := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨v,s⟩
    cases s <;> cases e : a v <;>
      simp [opposite,negative,Clause.eval_cons,Literal.eval,e] at ih ⊢ <;> exact ih

private theorem flip_negative (r : Row) (a : Nat→Bool) :
    negative (r.map opposite) a=positive r a := by
  unfold negative positive
  rw [flip_eval]
  simp [negative]

private theorem row_append (r s : Row) (a : Nat→Bool) :
    (r++s).eval a=(r.eval a || s.eval a) := by
  induction r with
  | nil => rfl
  | cons l ls ih => simp [Clause.eval_cons,ih,Bool.or_assoc]

theorem tail_live (r : Row) (a : Nat→Bool) (h : r≠[]) :
    (positive r a||negative r a)=true := by
  rcases r with _ | ⟨l,ls⟩
  · contradiction
  · rcases l with ⟨v,s⟩
    cases s <;> cases e : a v <;>
      simp [positive,negative,Clause.eval_cons,Literal.eval,e]

def crossRow (r s : Row) : Row := r++s.map opposite

def overlapRow (r s t : Row) : Row := (r++s.map opposite)++t.map opposite

theorem cross_penalty (r s : Row) (w : Int) (a : Nat→Bool)
    (rl : r≠[]) (sl : s≠[]) :
    penalty w (crossRow r s) a =
      crossPay w (positive r a) (negative r a) (positive s a) (negative s a) := by
  have rlive := tail_live r a rl
  have slive := tail_live s a sl
  have pp : positive (crossRow r s) a=(positive r a||negative s a) := by
    simp [crossRow,positive,row_append,flip_eval]
  have nn : negative (crossRow r s) a=(negative r a||positive s a) := by
    unfold crossRow negative
    rw [row_append,flip_eval]
    simp [positive,negative]
  have read : penalty w (crossRow r s) a=
      if positive (crossRow r s) a&&negative (crossRow r s) a then 0 else w := rfl
  rw [read,pp,nn]
  generalize hx : positive r a=xp at *
  generalize hy : negative r a=xn at *
  generalize hz : positive s a=yp at *
  generalize ht : negative s a=yn at *
  cases xp <;> cases xn <;> cases yp <;> cases yn <;>
    simp [crossPay,conflict] at *

theorem overlap_penalty (r s t : Row) (w : Int) (a : Nat→Bool)
    (rl : r≠[]) (sl : s≠[]) (tl : t≠[]) :
    penalty w (overlapRow r s t) a=
      overlapPay w (positive r a) (negative r a) (positive s a) (negative s a) (positive t a) (negative t a) := by
  have rlive := tail_live r a rl
  have slive := tail_live s a sl
  have tlive := tail_live t a tl
  have pp : positive (overlapRow r s t) a=((positive r a||negative s a)||negative t a) := by
    simp [overlapRow,positive,row_append,flip_eval,Bool.or_assoc]
  have nn : negative (overlapRow r s t) a=((negative r a||positive s a)||positive t a) := by
    unfold overlapRow negative
    rw [row_append,row_append,flip_eval,flip_eval]
    simp [negative,positive]
  have read : penalty w (overlapRow r s t) a=
      if positive (overlapRow r s t) a&&negative (overlapRow r s t) a then 0 else w := rfl
  rw [read,pp,nn]
  generalize h1 : positive r a=xp at *
  generalize h2 : negative r a=xn at *
  generalize h3 : positive s a=yp at *
  generalize h4 : negative s a=yn at *
  generalize h5 : positive t a=zp at *
  generalize h6 : negative t a=zn at *
  cases xp <;> cases xn <;> cases yp <;> cases yn <;> cases zp <;> cases zn <;>
    simp [overlapPay,conflict] at *

def source (v : Nat) (r : WeightedRow) : WeightedRow := ((v,true)::r.1,r.2)

def summarized (r s t : WeightedRow) : WeightedFormula :=
  [(crossRow r.1 s.1,min r.2 s.2),
   (crossRow r.1 t.1,min r.2 t.2),
   (crossRow s.1 t.1,min s.2 t.2),
   (overlapRow r.1 s.1 t.1,-excess r.2 s.2 t.2),
   (overlapRow s.1 r.1 t.1,-excess s.2 r.2 t.2),
   (overlapRow t.1 r.1 s.1,-excess t.2 r.2 s.2)]

theorem arm_penalty (v : Nat) (r : WeightedRow) (a : Nat→Bool) (b : Bool)
    (off : carries v r.1=false) :
    penalty (source v r).2 (source v r).1 (assignAt a v b)=
      armPay r.2 (positive r.1 a) (negative r.1 a) b := by
  have agree : ∀ l∈r.1,assignAt a v b l.1=a l.1 := by
    intro l lm
    have ne : l.1≠v := fun eq=>Bool.false_ne_true (off.symm.trans (carries_exact.mpr ⟨l,lm,eq⟩))
    simp [assignAt,ne]
  have read (row : Row) (a c : Nat→Bool) (same : ∀ l∈row,c l.1=a l.1) :
      row.eval c=row.eval a := by
    induction row with
    | nil => rfl
    | cons l ls ih =>
      rw [Clause.eval_cons,Clause.eval_cons,ih (fun q qm=>same q (List.mem_cons_of_mem _ qm))]
      simp [Literal.eval,same l List.mem_cons_self]
  have pos := read r.1 a (assignAt a v b) agree
  have neg := read r.1 (fun u=> !(a u)) (fun u=> !(assignAt a v b u)) (fun l lm=>congrArg (!·) (agree l lm))
  have atV : assignAt a v b v=b := by simp [assignAt]
  simp only [source,penalty,Clause.eval_cons,Literal.eval,atV,pos,neg,armPay,positive,negative]
  simp [Bool.or_comm]

theorem summarized_exact (r s t : WeightedRow) (a : Nat→Bool)
    (rn : 0 ≤ r.2) (sn : 0 ≤ s.2) (tn : 0 ≤ t.2)
    (rl : r.1≠[]) (sl : s.1≠[]) (tl : t.1≠[]) :
    cost (summarized r s t) a=
      min (armPay r.2 (positive r.1 a) (negative r.1 a) false+
        armPay s.2 (positive s.1 a) (negative s.1 a) false+
        armPay t.2 (positive t.1 a) (negative t.1 a) false)
        (armPay r.2 (positive r.1 a) (negative r.1 a) true+
        armPay s.2 (positive s.1 a) (negative s.1 a) true+
        armPay t.2 (positive t.1 a) (negative t.1 a) true) := by
  have eq := exact_three_state r.2 s.2 t.2 rn sn tn (positive r.1 a) (negative r.1 a)
    (positive s.1 a) (negative s.1 a) (positive t.1 a) (negative t.1 a)
    (tail_live r.1 a rl) (tail_live s.1 a sl) (tail_live t.1 a tl)
  simp only [cost,summarized,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [cross_penalty _ _ _ a rl sl,cross_penalty _ _ _ a rl tl,cross_penalty _ _ _ a sl tl,
    overlap_penalty _ _ _ _ a rl sl tl,overlap_penalty _ _ _ _ a sl rl tl,
    overlap_penalty _ _ _ _ a tl rl sl]
  rw [eq]
  have neg (w : Int) (xp xn yp yn zp zn : Bool) :
      overlapPay (-w) xp xn yp yn zp zn= -overlapPay w xp xn yp yn zp zn := by
    unfold overlapPay
    generalize (conflict xp xn yp yn && conflict xp xn zp zn)=d
    cases d <;> simp
  simp only [neg]
  omega

theorem context_exact (v : Nat) (r s t : WeightedRow) (f : WeightedFormula) (budget : Int)
    (rn : 0 ≤ r.2) (sn : 0 ≤ s.2) (tn : 0 ≤ t.2)
    (rl : r.1≠[]) (sl : s.1≠[]) (tl : t.1≠[])
    (ro : carries v r.1=false) (so : carries v s.1=false) (tOff : carries v t.1=false)
    (off : ∀ q∈f,carries v q.1=false) :
    FeasibleAt (source v r::source v s::source v t::f) budget↔
      FeasibleAt (summarized r s t++f) budget := by
  have read (a : Nat→Bool) (b : Bool) :
      cost (source v r::source v s::source v t::f) (assignAt a v b)=
      armPay r.2 (positive r.1 a) (negative r.1 a) b+
      armPay s.2 (positive s.1 a) (negative s.1 a) b+
      armPay t.2 (positive t.1 a) (negative t.1 a) b+cost f a := by
    change penalty (source v r).2 (source v r).1 (assignAt a v b)+
      (penalty (source v s).2 (source v s).1 (assignAt a v b)+
      (penalty (source v t).2 (source v t).1 (assignAt a v b)+cost f (assignAt a v b)))=_
    rw [arm_penalty v r a b ro,arm_penalty v s a b so,arm_penalty v t a b tOff,
      weighted_cost_assign_outside f a v b off]
    omega
  constructor
  · rintro ⟨a,paid⟩
    have same : assignAt a v (a v)=a := by
      funext u
      by_cases h : u=v <;> simp [assignAt,h]
    have exact' := read a (a v)
    rw [same] at exact'
    refine ⟨a,?_⟩
    rw [weighted_cost_append,summarized_exact r s t a rn sn tn rl sl tl]
    cases h : a v <;> rw [h] at exact' <;> omega
  · rintro ⟨a,paid⟩
    rw [weighted_cost_append,summarized_exact r s t a rn sn tn rl sl tl] at paid
    let low := armPay r.2 (positive r.1 a) (negative r.1 a) false+
        armPay s.2 (positive s.1 a) (negative s.1 a) false+
        armPay t.2 (positive t.1 a) (negative t.1 a) false
    let high := armPay r.2 (positive r.1 a) (negative r.1 a) true+
        armPay s.2 (positive s.1 a) (negative s.1 a) true+
        armPay t.2 (positive t.1 a) (negative t.1 a) true
    change min low high+cost f a≤budget at paid
    by_cases h : low ≤ high
    · exact ⟨assignAt a v false,by rw [read]; change low+cost f a≤_; omega⟩
    · exact ⟨assignAt a v true,by rw [read]; change high+cost f a≤_; omega⟩

def nonnegativeAttempt (ab ac bc ta tb tc : Int) (xp xn yp yn zp zn : Bool) : Int :=
  crossPay ab xp xn yp yn+crossPay ac xp xn zp zn+crossPay bc yp yn zp zn+
  overlapPay ta xp xn yp yn zp zn+overlapPay tb yp yn xp xn zp zn+
  overlapPay tc zp zn xp xn yp yn

theorem no_nonnegative_fusion_basis (ab ac bc ta tb tc : Int) (nn : 0≤ta)
    (exact' : ∀ xp xn yp yn zp zn : Bool, ((xp||xn)=true)→((yp||yn)=true)→((zp||zn)=true)→
      min (armPay 1 xp xn false+armPay 1 yp yn false+armPay 1 zp zn false)
        (armPay 1 xp xn true+armPay 1 yp yn true+armPay 1 zp zn true)=
      nonnegativeAttempt ab ac bc ta tb tc xp xn yp yn zp zn) : False := by
  have one := exact' true false false true true true rfl rfl rfl
  have two := exact' true false true true false true rfl rfl rfl
  have three := exact' true false false true false true rfl rfl rfl
  simp [nonnegativeAttempt,armPay,crossPay,overlapPay,conflict] at one two three
  omega

def orient (v : Nat) (r : WeightedRow) : WeightedRow :=
  (fused v [(v,false)] r.1,r.2)

private theorem orient_read (v : Nat) (r : WeightedRow) :
    (orient v r).1=if signAt v r.1 then tailAt v r.1 else (tailAt v r.1).map opposite := by
  simp [orient,fused,tailAt,signAt]

private theorem pivot_literal {v : Nat} {r : Row} (hit : carries v r=true) :
    (v,signAt v r)∈r := by
  obtain ⟨⟨x,b⟩,used,eq⟩ := carries_exact.mp hit
  change x=v at eq
  subst x
  by_cases pos : (v,true)∈r
  · have bit : signAt v r=true := List.contains_iff_mem.mpr pos
    simpa only [bit] using pos
  · have bit : signAt v r=false := Bool.eq_false_iff.mpr (fun yes=>pos (List.contains_iff_mem.mp yes))
    rw [bit]
    cases b
    · exact used
    · exact (pos used).elim

private theorem pivot_partition {v : Nat} {r : Row} (shape : (r.map Prod.fst).Nodup)
    (hit : carries v r=true) (l : Lit) :
    l∈r↔l∈(v,signAt v r)::tailAt v r := by
  constructor
  · intro used
    by_cases name : l.1=v
    · have e := List.inj_on_of_nodup_map shape used (pivot_literal hit) name
      exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨used,bne_iff_ne.mpr name⟩))
  · intro used
    rcases List.mem_cons.mp used with rfl | tail
    · exact pivot_literal hit
    · exact (List.mem_filter.mp tail).1

private theorem penalty_membership (r s : Row) (w : Int) (a : Nat→Bool)
    (same : ∀ l,l∈r↔l∈s) : penalty w r a=penalty w s a := by
  have read (c : Nat→Bool) : r.eval c=s.eval c := by
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval_eq_true_iff]
    exact exists_congr (fun l=>and_congr_left' (same l))
  simp only [penalty,read]

private theorem penalty_flip (r : Row) (w : Int) (a : Nat→Bool) :
    penalty w (r.map opposite) a=penalty w r a := by
  change (if positive (r.map opposite) a&&negative (r.map opposite) a then 0 else w)=
    (if positive r a&&negative r a then 0 else w)
  have pp : positive (r.map opposite) a=negative r a := flip_eval r a
  rw [pp,flip_negative,Bool.and_comm]

theorem orient_penalty (v : Nat) (r : WeightedRow) (a : Nat→Bool)
    (shape : (r.1.map Prod.fst).Nodup) (hit : carries v r.1=true) :
    penalty (source v (orient v r)).2 (source v (orient v r)).1 a=penalty r.2 r.1 a := by
  have e := penalty_membership r.1 ((v,signAt v r.1)::tailAt v r.1) r.2 a
    (pivot_partition shape hit)
  change penalty r.2 ((v,true)::(orient v r).1) a=_
  rw [orient_read]
  cases h : signAt v r.1
  · rw [h] at e
    simp only [Bool.false_eq_true,ite_false]
    have eq : ((v,true)::(tailAt v r.1).map opposite : Row)=
        (((v,false)::tailAt v r.1 : Row).map opposite) := rfl
    rw [eq,penalty_flip,←e]
  · rw [h] at e
    simpa using e.symm

theorem orient_off (v : Nat) (r : WeightedRow) : carries v (orient v r).1=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨l,lm,name⟩ := carries_exact.mp h
  rw [orient_read] at lm
  split at lm
  · exact (bne_iff_ne.mp (List.mem_filter.mp lm).2) name
  · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp lm
    exact (bne_iff_ne.mp (List.mem_filter.mp qm).2) name

theorem orient_live (v : Nat) (r : WeightedRow) (shape : (r.1.map Prod.fst).Nodup)
    (hit : carries v r.1=true) (wide : 2≤r.1.length) : (orient v r).1≠[] := by
  have live : tailAt v r.1≠[] := by
    intro h
    have part : r.1⊆[(v,signAt v r.1)] := by
      intro l lm
      simpa [h] using (pivot_partition shape hit l).mp lm
    have nd := List.Nodup.of_map Prod.fst shape
    have small := nd.length_le_of_subset part
    simp at small
    omega
  rw [orient_read]
  split
  · exact live
  · simpa using live

theorem oriented_context_exact (v : Nat) (r s t : WeightedRow) (f : WeightedFormula) (budget : Int)
    (rg : (r.1.map Prod.fst).Nodup ∧ 2 ≤ r.1.length ∧ 0 ≤ r.2)
    (sg : (s.1.map Prod.fst).Nodup ∧ 2 ≤ s.1.length ∧ 0 ≤ s.2)
    (tg : (t.1.map Prod.fst).Nodup ∧ 2 ≤ t.1.length ∧ 0 ≤ t.2)
    (rh : carries v r.1=true) (sh : carries v s.1=true) (th : carries v t.1=true)
    (off : ∀ q∈f,carries v q.1=false) :
    FeasibleAt (r::s::t::f) budget↔
      FeasibleAt (summarized (orient v r) (orient v s) (orient v t)++f) budget := by
  refine Iff.trans ?_ (context_exact v (orient v r) (orient v s) (orient v t) f budget
    rg.2.2 sg.2.2 tg.2.2 (orient_live v r rg.1 rh rg.2.1)
    (orient_live v s sg.1 sh sg.2.1) (orient_live v t tg.1 th tg.2.1)
    (orient_off v r) (orient_off v s) (orient_off v t) off)
  have eq (a : Nat→Bool) :
      cost (source v (orient v r)::source v (orient v s)::source v (orient v t)::f) a=
        cost (r::s::t::f) a := by
    change penalty (source v (orient v r)).2 (source v (orient v r)).1 a+
      (penalty (source v (orient v s)).2 (source v (orient v s)).1 a+
      (penalty (source v (orient v t)).2 (source v (orient v t)).1 a+cost f a))=_
    rw [orient_penalty v r a rg.1 rh,orient_penalty v s a sg.1 sh,orient_penalty v t a tg.1 th]
    rfl
  exact exists_congr (fun a=>by rw [eq])

def attempt (f : WeightedFormula) (v : Nat) : Option WeightedFormula :=
  if valid f then
    let g := canonical f
    match hits g v with
    | [r,s,t] => some (summarized (orient v r) (orient v s) (orient v t)++rest g v)
    | _ => none
  else none

theorem attempt_exact (f out : WeightedFormula) (v : Nat) (budget : Int)
    (hit : attempt f v=some out) : FeasibleAt f budget↔FeasibleAt out budget := by
  let g := canonical f
  by_cases ok : valid f=true
  · have nn : ∀ r∈f,0≤r.2 := by simpa [valid,List.all_eq_true] using ok
    have good := canonical_good f nn
    have fromCanon : FeasibleAt f budget↔FeasibleAt g budget :=
      exists_congr (fun a=>by rw [show cost g a=cost f a from canonical_cost f a])
    have order := partition_perm g v
    cases h : hits g v with
    | nil => simp [attempt,ok,g,h] at hit
    | cons r rs =>
      rcases rs with _ | ⟨s,_ | ⟨t,_ | ⟨q,qs⟩⟩⟩
      · simp [attempt,ok,g,h] at hit
      · simp [attempt,ok,g,h] at hit
      · have hr : r∈hits g v := by simp [h]
        have hs : s∈hits g v := by simp [h]
        have ht : t∈hits g v := by simp [h]
        have info (q : WeightedRow) (hm : q∈hits g v) :
            (q.1.map Prod.fst).Nodup ∧ 2 ≤ q.1.length ∧ 0 ≤ q.2 := by
          have qg := good q (mem_hits.mp hm).1
          exact ⟨qg.1,good_hit_wide good hm,qg.2.2⟩
        have perm : FeasibleAt g budget↔FeasibleAt (r::s::t::rest g v) budget := by
          have eq := cost_perm order
          exact exists_congr (fun a=>by simpa [h] using (congrArg (fun c : Int=>c≤budget) (eq a)).symm.to_iff)
        have eq : out=summarized (orient v r) (orient v s) (orient v t)++rest g v := by
          simpa [attempt,ok,g,h] using hit.symm
        rw [eq]
        exact fromCanon.trans (perm.trans (oriented_context_exact v r s t (rest g v) budget
          (info r hr) (info s hs) (info t ht) (mem_hits.mp hr).2 (mem_hits.mp hs).2
          (mem_hits.mp ht).2 (fun q hm=>(mem_rest.mp hm).2)))
      · simp [attempt,ok,g,h] at hit
  · simp [attempt,ok] at hit

def tryAt (f : WeightedFormula) (budget : Int) (v : Nat) : Option Bool :=
  match attempt f v with
  | some g => solve (canonical g) budget
  | none => none

theorem try_at_exact (f : WeightedFormula) (budget : Int) (v : Nat) (b : Bool)
    (hit : tryAt f budget v=some b) : b=true↔FeasibleAt f budget := by
  cases h : attempt f v with
  | none => simp [tryAt,h] at hit
  | some g =>
    have answer : solve (canonical g) budget=some b := by simpa [tryAt,h] using hit
    have norm : FeasibleAt (canonical g) budget↔FeasibleAt g budget :=
      exists_congr (fun a=>by rw [canonical_cost])
    exact (solve_exact _ _ _ answer).trans (norm.trans (attempt_exact f g v budget h).symm)

def replies (f : WeightedFormula) (budget : Int) : List (Option Bool) :=
  (names f).map (tryAt f budget)

def scan (f : WeightedFormula) (budget : Int) : Option Bool :=
  let xs := replies f budget
  if xs.contains (some true) then some true
  else if xs.contains (some false) then some false else none

theorem scan_exact (f : WeightedFormula) (budget : Int) (b : Bool) (hit : scan f budget=some b) :
    b=true↔FeasibleAt f budget := by
  by_cases yes : some true∈replies f budget
  · have eq : b=true := by simpa [scan,yes] using hit.symm
    subst b
    obtain ⟨v,_,h⟩ := List.mem_map.mp yes
    exact try_at_exact f budget v true h
  · by_cases no : some false∈replies f budget
    · have eq : b=false := by simpa [scan,yes,no] using hit.symm
      subst b
      obtain ⟨v,_,h⟩ := List.mem_map.mp no
      exact try_at_exact f budget v false h
    · simp [scan,yes,no] at hit

def solveAugmented (f : WeightedFormula) (budget : Int) : Option Bool :=
  if valid f then (solve f budget).orElse (fun _=>scan (run f) budget) else none

theorem solve_augmented_exact (f : WeightedFormula) (budget : Int) (b : Bool)
    (hit : solveAugmented f budget=some b) : b=true↔FeasibleAt f budget := by
  by_cases good : valid f=true
  · cases h : solve f budget with
    | some c =>
      have answer : solve f budget=some b := by simpa [solveAugmented,good,h] using hit
      exact solve_exact _ _ _ answer
    | none =>
      have nn : ∀ r∈f,0≤r.2 := by simpa [valid,List.all_eq_true] using good
      have answer : scan (run f) budget=some b := by simpa [solveAugmented,good,h] using hit
      exact (scan_exact _ _ _ answer).trans (run_exact f budget nn)
  · simp [solveAugmented,good] at hit

def sharedTriple : WeightedFormula :=
  [([(0,true),(1,true),(2,true)],1),
   ([(0,true),(1,false),(2,true)],1),
   ([(0,false),(1,true),(2,true)],1)]

theorem shared_triple_control :
    solve sharedTriple 0=none ∧ solveAugmented sharedTriple 0=some true := by decide +kernel

#print axioms excess_nonnegative
#print axioms exact_three_state
#print axioms summarized_exact
#print axioms context_exact
#print axioms no_nonnegative_fusion_basis
#print axioms orient_penalty
#print axioms oriented_context_exact
#print axioms attempt_exact
#print axioms try_at_exact
#print axioms solve_augmented_exact
#print axioms shared_triple_control

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple

