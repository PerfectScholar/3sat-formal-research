import ResidualColourNeighbourhoodBoundaryNAEWeightedTripleClosureNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def mixed (r : Row) (a : Nat→Bool) : Bool := r.eval a && r.eval (fun v=> !(a v))

def relativeState (anchor : Lit) (tail : Row) (a : Nat→Bool) : Option Bool :=
  if !mixed (anchor::tail) a then some true
  else if !mixed (anchor::tail.map opposite) a then some false
  else none

abbrev Prices := Int×Int×Int

def read (p : Prices) (state : Option Bool) : Int :=
  match state with
  | some true=>p.1
  | some false=>p.2.1
  | none=>p.2.2

def relativeRows (anchor : Lit) (tail : Row) (p : Prices) : WeightedFormula :=
  match tail with
  | [] => [([anchor],p.1)]
  | l::ls =>
    (anchor::l::ls,p.1)::(anchor::(l::ls).map opposite,p.2.1)::
      (firstMismatch [anchor,l] ls p.2.2++firstMismatch [anchor,opposite l] (ls.map opposite) p.2.2)

theorem singleton_penalty (anchor : Lit) (w : Int) (a : Nat→Bool) : penalty w [anchor] a=w := by
  rcases anchor with ⟨x,s⟩
  cases s <;> cases h : a x <;> simp [penalty,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]

theorem anchor_exclusive (anchor l : Lit) (ls : Row) (a : Nat→Bool) :
    mixed (anchor::l::ls) a=true ∨ mixed (anchor::(l::ls).map opposite) a=true := by
  rcases anchor with ⟨v,s⟩
  rcases l with ⟨x,t⟩
  cases s <;> cases t <;> cases hv : a v <;> cases hx : a x <;>
    simp [mixed,opposite,Clause.eval_cons,Literal.eval,hv,hx]

theorem relative_rows_cost (anchor : Lit) (tail : Row) (p : Prices) (a : Nat→Bool) :
    cost (relativeRows anchor tail p) a=read p (relativeState anchor tail a) := by
  cases tail with
  | nil =>
    have single : mixed [anchor] a=false := by
      rcases anchor with ⟨x,s⟩
      cases s <;> cases h : a x <;> simp [mixed,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]
    simp [relativeRows,relativeState,single,read,cost,singleton_penalty]
  | cons l ls =>
    have partition := split_penalty [anchor] l p.2.2 a (by simp)
    rw [singleton_penalty] at partition
    have left := first_mismatch_cost [anchor,l] ls p.2.2 a (by simp)
    have right := first_mismatch_cost [anchor,opposite l] (ls.map opposite) p.2.2 a (by simp)
    change penalty p.1 (anchor::l::ls) a+
      (penalty p.2.1 (anchor::(l::ls).map opposite) a+
        cost (firstMismatch [anchor,l] ls p.2.2++firstMismatch [anchor,opposite l] (ls.map opposite) p.2.2) a)=_
    rw [weighted_cost_append,left,right]
    have exclusive := anchor_exclusive anchor l ls a
    unfold relativeState
    change p.2.2=penalty p.2.2 [anchor,l] a+penalty p.2.2 [anchor,opposite l] a at partition
    change penalty p.1 (anchor::l::ls) a+
      (penalty p.2.1 (anchor::(l::ls).map opposite) a+
       (penalty p.2.2 [anchor,l] a-penalty p.2.2 (anchor::l::ls) a+
        (penalty p.2.2 [anchor,opposite l] a-penalty p.2.2 (anchor::(l::ls).map opposite) a)))=_
    have eq (w : Int) (r : Row) : penalty w r a=if mixed r a then 0 else w := rfl
    rw [eq p.1,eq p.2.1,eq p.2.2 (anchor::l::ls),eq p.2.2 (anchor::(l::ls).map opposite)]
    cases h : mixed (anchor::l::ls) a <;> cases k : mixed (anchor::(l::ls).map opposite) a <;>
      simp only [h,k,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,
        read, false_or, true_or] at exclusive ⊢ <;> omega

theorem relative_rows_length (anchor : Lit) (tail : Row) (p : Prices) :
    (relativeRows anchor tail p).length≤2*tail.length+1 := by
  cases tail with
  | nil => simp [relativeRows]
  | cons l ls => simp [relativeRows,first_mismatch_length]; omega

theorem relative_rows_nonnegative (anchor : Lit) (tail : Row) (p : Prices)
    (pn : 0 ≤ p.1) (qn : 0 ≤ p.2.1) (rn : 0 ≤ p.2.2) :
    ∀ r∈relativeRows anchor tail p,0≤r.2 := by
  intro r rm
  cases tail with
  | nil =>
    obtain rfl := List.mem_singleton.mp rm
    exact pn
  | cons l ls =>
    rcases List.mem_cons.mp rm with rfl | rm
    · exact pn
    · rcases List.mem_cons.mp rm with rfl | rm
      · exact qn
      · rcases List.mem_append.mp rm with hm | hm
        · exact first_mismatch_nonnegative _ _ _ rn r hm
        · exact first_mismatch_nonnegative _ _ _ rn r hm

private theorem row_append (r s : Row) (a : Nat→Bool) :
    (r++s).eval a=(r.eval a || s.eval a) := by
  induction r with
  | nil => rfl
  | cons l ls ih => simp [Clause.eval_cons,ih,Bool.or_assoc]

theorem anchored_conjunction (anchor : Lit) (r s : Row) (a : Nat→Bool) :
    mixed (anchor::(r++s)) a=(mixed (anchor::r) a||mixed (anchor::s) a) := by
  rcases anchor with ⟨v,b⟩
  cases b <;> cases h : a v <;>
    simp [mixed,Clause.eval_cons,row_append,Literal.eval,h]

private theorem flip_eval (r : Row) (a : Nat→Bool) :
    Clause.eval a (r.map opposite)=r.eval (fun v=> !(a v)) := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨v,b⟩
    cases b <;> cases h : a v <;> simp [opposite,Clause.eval_cons,Literal.eval,h,ih]

theorem relative_none_exact (anchor : Lit) (tail : Row) (a : Nat→Bool) :
    relativeState anchor tail a=none ↔ Mix a tail := by
  have eq (c : Nat→Bool) := flip_eval tail c
  rcases anchor with ⟨v,b⟩
  cases b <;> cases h : a v <;>
    simp [relativeState,mixed,Clause.eval_cons,Literal.eval,h,eq,Mix] <;>
    cases hp : tail.eval a <;> cases hn : tail.eval (fun v=> !(a v)) <;> simp_all

#print axioms anchor_exclusive
#print axioms relative_rows_cost
#print axioms relative_rows_length
#print axioms relative_rows_nonnegative
#print axioms anchored_conjunction
#print axioms relative_none_exact

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative

