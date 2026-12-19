import ResidualColourNeighbourhoodBoundaryNAEWeightedTripleFusionNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

/-- Partition the assignments violating a nonempty prefix by their first
    mismatch with an extension. -/
def firstMismatch (base tail : Row) (w : Int) : WeightedFormula :=
  match tail with
  | [] => []
  | l::ls => (base++[opposite l],w)::firstMismatch (base++[l]) ls w

def difference (base tail : Row) (w c : Int) : WeightedFormula :=
  (base,w-c)::firstMismatch base tail c

private theorem row_append (r s : Row) (a : Nat→Bool) :
    (r++s).eval a=(r.eval a || s.eval a) := by
  induction r with
  | nil => rfl
  | cons l ls ih => simp [Clause.eval_cons,ih,Bool.or_assoc]

theorem split_penalty (base : Row) (l : Lit) (w : Int) (a : Nat→Bool) (live : base≠[]) :
    penalty w base a=penalty w (base++[l]) a+penalty w (base++[opposite l]) a := by
  have bound := tail_live base a live
  unfold positive negative at bound
  rcases l with ⟨v,s⟩
  simp only [penalty,row_append,Clause.eval_cons,Clause.eval_nil,Bool.or_false,opposite,Literal.eval]
  generalize hp : base.eval a=p at *
  generalize hn : base.eval (fun v=> !(a v))=n at *
  cases p <;> cases n <;> cases s <;> cases h : a v <;> simp [h] at *

theorem first_mismatch_cost (base tail : Row) (w : Int) (a : Nat→Bool) (live : base≠[]) :
    cost (firstMismatch base tail w) a=penalty w base a-penalty w (base++tail) a := by
  induction tail generalizing base with
  | nil => simp [firstMismatch,cost]
  | cons l ls ih =>
    have live' : base++[l]≠[] := by simp
    have old := split_penalty base l w a live
    have next := ih (base++[l]) live'
    change penalty w (base++[opposite l]) a+cost (firstMismatch (base++[l]) ls w) a=_
    rw [next]
    have assoc : base++l::ls=(base++[l])++ls := by simp
    rw [assoc]
    omega

theorem difference_cost (base tail : Row) (w c : Int) (a : Nat→Bool) (live : base≠[]) :
    cost (difference base tail w c) a=penalty w base a-penalty c (base++tail) a := by
  have eq := first_mismatch_cost base tail c a live
  change penalty (w-c) base a+cost (firstMismatch base tail c) a=_
  rw [eq]
  unfold penalty
  split <;> omega

theorem first_mismatch_nonnegative (base tail : Row) (w : Int) (nn : 0≤w) :
    ∀ r∈firstMismatch base tail w,0≤r.2 := by
  induction tail generalizing base with
  | nil => simp [firstMismatch]
  | cons l ls ih =>
    intro r rm
    rcases List.mem_cons.mp rm with rfl | rm
    · exact nn
    · exact ih _ r rm

theorem difference_nonnegative (base tail : Row) (w c : Int) (nn : 0≤c) (bound : c≤w) :
    ∀ r∈difference base tail w c,0≤r.2 := by
  intro r rm
  rcases List.mem_cons.mp rm with rfl | rm
  · omega
  · exact first_mismatch_nonnegative base tail c nn r rm

theorem first_mismatch_length (base tail : Row) (w : Int) :
    (firstMismatch base tail w).length=tail.length := by
  induction tail generalizing base with
  | nil => rfl
  | cons l ls ih =>
    change (firstMismatch (base++[l]) ls w).length+1=ls.length+1
    rw [ih]

theorem first_mismatch_width (base tail : Row) (w : Int) :
    ∀ r∈firstMismatch base tail w,r.1.length≤base.length+tail.length := by
  induction tail generalizing base with
  | nil => simp [firstMismatch]
  | cons l ls ih =>
    intro r rm
    rcases List.mem_cons.mp rm with rfl | rm
    · simp
    · have h := ih (base++[l]) r rm
      simp only [List.length_append,List.length_nil,List.length_cons] at h ⊢
      omega

theorem excess_le_pair (a b c : Int) (_an : 0≤a) (bn : 0≤b) (_cn : 0≤c) :
    excess a b c≤min a b := by
  unfold excess
  omega

/-- Allocate each overlap correction to its own pair in cyclic order.
    Every emitted row has a nonnegative weight. -/
def positiveSummary (r s t : WeightedRow) : WeightedFormula :=
  difference (crossRow r.1 s.1) (t.1.map opposite) (min r.2 s.2) (excess r.2 s.2 t.2) ++
  (difference (crossRow s.1 t.1) (r.1.map opposite) (min s.2 t.2) (excess s.2 t.2 r.2) ++
  difference (crossRow t.1 r.1) (s.1.map opposite) (min t.2 r.2) (excess t.2 r.2 s.2))

private theorem cross_symm (r s : Row) (w : Int) (a : Nat→Bool)
    (rl : r≠[]) (sl : s≠[]) : penalty w (crossRow r s) a=penalty w (crossRow s r) a := by
  rw [cross_penalty _ _ _ a rl sl,cross_penalty _ _ _ a sl rl]
  unfold crossPay conflict
  generalize h1 : positive r a=xp
  generalize h2 : negative r a=xn
  generalize h3 : positive s a=yp
  generalize h4 : negative s a=yn
  cases xp <;> cases xn <;> cases yp <;> cases yn <;> rfl

private theorem overlap_swap (r s t : Row) (w : Int) (a : Nat→Bool)
    (rl : r≠[]) (sl : s≠[]) (tl : t≠[]) : penalty w (overlapRow r s t) a=penalty w (overlapRow r t s) a := by
  rw [overlap_penalty _ _ _ _ a rl sl tl,overlap_penalty _ _ _ _ a rl tl sl]
  unfold overlapPay
  rw [Bool.and_comm]

private theorem excess_swap (a b c : Int) : excess a b c=excess a c b := by
  unfold excess
  rw [add_comm (min a b),add_comm b c]

private theorem penalty_neg (r : Row) (w : Int) (a : Nat→Bool) :
    penalty (-w) r a= -penalty w r a := by
  unfold penalty
  split <;> simp

theorem positive_summary_cost (r s t : WeightedRow) (a : Nat→Bool)
    (rl : r.1≠[]) (sl : s.1≠[]) (tl : t.1≠[]) :
    cost (positiveSummary r s t) a=cost (summarized r s t) a := by
  have live (u v : Row) (h : u≠[]) : crossRow u v≠[] := by simp [crossRow,h]
  simp only [positiveSummary,weighted_cost_append]
  rw [difference_cost _ _ _ _ a (live r.1 s.1 rl),
    difference_cost _ _ _ _ a (live s.1 t.1 sl),
    difference_cost _ _ _ _ a (live t.1 r.1 tl)]
  change penalty (min r.2 s.2) (crossRow r.1 s.1) a-
      penalty (excess r.2 s.2 t.2) (overlapRow r.1 s.1 t.1) a+
    (penalty (min s.2 t.2) (crossRow s.1 t.1) a-
      penalty (excess s.2 t.2 r.2) (overlapRow s.1 t.1 r.1) a+
    (penalty (min t.2 r.2) (crossRow t.1 r.1) a-
      penalty (excess t.2 r.2 s.2) (overlapRow t.1 r.1 s.1) a))=_
  rw [min_comm t.2 r.2,cross_symm t.1 r.1 _ a tl rl,
    excess_swap s.2 t.2 r.2,overlap_swap s.1 t.1 r.1 _ a sl tl rl]
  simp only [summarized,cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,penalty_neg]
  omega

theorem positive_summary_nonnegative (r s t : WeightedRow) (rn : 0 ≤ r.2) (sn : 0 ≤ s.2) (tn : 0 ≤ t.2) :
    ∀ q∈positiveSummary r s t,0≤q.2 := by
  intro q qm
  rcases List.mem_append.mp qm with h | h
  · exact difference_nonnegative _ _ _ _ (excess_nonnegative _ _ _ rn sn tn) (excess_le_pair _ _ _ rn sn tn) q h
  · rcases List.mem_append.mp h with h | h
    · exact difference_nonnegative _ _ _ _ (excess_nonnegative _ _ _ sn tn rn) (excess_le_pair _ _ _ sn tn rn) q h
    · exact difference_nonnegative _ _ _ _ (excess_nonnegative _ _ _ tn rn sn) (excess_le_pair _ _ _ tn rn sn) q h

theorem positive_summary_length (r s t : WeightedRow) :
    (positiveSummary r s t).length=3+r.1.length+s.1.length+t.1.length := by
  simp [positiveSummary,difference,first_mismatch_length]
  omega

theorem positive_summary_width (r s t : WeightedRow) :
    ∀ q∈positiveSummary r s t,q.1.length≤r.1.length+s.1.length+t.1.length := by
  have each (u v w : WeightedRow) :
      ∀ q∈difference (crossRow u.1 v.1) (w.1.map opposite) (min u.2 v.2) (excess u.2 v.2 w.2),
        q.1.length≤u.1.length+v.1.length+w.1.length := by
    intro q qm
    rcases List.mem_cons.mp qm with rfl | h
    · simp [crossRow]
    · have bound := first_mismatch_width (crossRow u.1 v.1) (w.1.map opposite) (excess u.2 v.2 w.2) q h
      simpa [crossRow] using bound
  intro q qm
  rcases List.mem_append.mp qm with h | h
  · exact each r s t q h
  · rcases List.mem_append.mp h with h | h
    · have b := each s t r q h; omega
    · have b := each t r s q h; omega

def attemptPositive (f : WeightedFormula) (v : Nat) : Option WeightedFormula :=
  if valid f then
    let g := canonical f
    match hits g v with
    | [r,s,t] => some (positiveSummary (orient v r) (orient v s) (orient v t)++rest g v)
    | _ => none
  else none

theorem attempt_positive_sound (f out : WeightedFormula) (v : Nat) (budget : Int)
    (hit : attemptPositive f v=some out) : FeasibleAt f budget↔FeasibleAt out budget := by
  let g := canonical f
  by_cases ok : valid f=true
  · have nn : ∀ r∈f,0≤r.2 := by simpa [valid,List.all_eq_true] using ok
    have good := canonical_good f nn
    cases h : hits g v with
    | nil => simp [attemptPositive,ok,g,h] at hit
    | cons r rs =>
      rcases rs with _ | ⟨s,_ | ⟨t,_ | ⟨q,qs⟩⟩⟩
      · simp [attemptPositive,ok,g,h] at hit
      · simp [attemptPositive,ok,g,h] at hit
      · have live (q : WeightedRow) (qm : q∈hits g v) : (orient v q).1≠[] :=
          orient_live v q (good q (mem_hits.mp qm).1).1 (mem_hits.mp qm).2 (good_hit_wide good qm)
        have rl := live r (by simp [h])
        have sl := live s (by simp [h])
        have tl := live t (by simp [h])
        have orig : attempt f v=some (summarized (orient v r) (orient v s) (orient v t)++rest g v) := by
          simp [attempt,ok,g,h]
        have e : out=positiveSummary (orient v r) (orient v s) (orient v t)++rest g v := by
          simpa [attemptPositive,ok,g,h] using hit.symm
        rw [e]
        exact (attempt_exact f _ v budget orig).trans (exists_congr (fun a=>by
          rw [weighted_cost_append,weighted_cost_append,positive_summary_cost _ _ _ a rl sl tl]))
      · simp [attemptPositive,ok,g,h] at hit
  · simp [attemptPositive,ok] at hit

theorem attempt_positive_valid (f out : WeightedFormula) (v : Nat)
    (hit : attemptPositive f v=some out) : valid out=true := by
  let g := canonical f
  by_cases ok : valid f=true
  · have nn : ∀ r∈f,0≤r.2 := by simpa [valid,List.all_eq_true] using ok
    have good := canonical_good f nn
    cases h : hits g v with
    | nil => simp [attemptPositive,ok,g,h] at hit
    | cons r rs =>
      rcases rs with _ | ⟨s,_ | ⟨t,_ | ⟨q,qs⟩⟩⟩
      · simp [attemptPositive,ok,g,h] at hit
      · simp [attemptPositive,ok,g,h] at hit
      · have nn' (q : WeightedRow) (qm : q∈hits g v) : 0≤q.2 := (good q (mem_hits.mp qm).1).2.2
        have rn := nn' r (by simp [h])
        have sn := nn' s (by simp [h])
        have tn := nn' t (by simp [h])
        have e : out=positiveSummary (orient v r) (orient v s) (orient v t)++rest g v := by
          simpa [attemptPositive,ok,g,h] using hit.symm
        rw [e]
        apply List.all_eq_true.mpr
        intro q qm
        apply decide_eq_true
        rcases List.mem_append.mp qm with hm | hm
        · exact positive_summary_nonnegative (orient v r) (orient v s) (orient v t) rn sn tn q hm
        · exact (good q (mem_rest.mp hm).1).2.2
      · simp [attemptPositive,ok,g,h] at hit
  · simp [attemptPositive,ok] at hit

#print axioms split_penalty
#print axioms first_mismatch_cost
#print axioms difference_cost
#print axioms difference_nonnegative
#print axioms positive_summary_cost
#print axioms positive_summary_nonnegative
#print axioms positive_summary_length
#print axioms positive_summary_width
#print axioms attempt_positive_sound
#print axioms attempt_positive_valid

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative

