import ResidualConditionalHornPairedLadder

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.PairedLadder.Fuse

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 3200000

def demand (x y : Nat) : Row := [(x,true),(y,true)]
def guarded (s x t : Nat) : Row := [(s,false),(x,false),(t,true)]
def bridge (s t : Nat) : Row := [(s,false),(t,true)]

theorem fusion_entails (a : Nat → Bool) {s x y t : Nat}
    (cover : (demand x y).eval a = true)
    (left : (guarded s x t).eval a = true) (right : (guarded s y t).eval a = true) :
    (bridge s t).eval a = true := by
  cases hs : a s <;> cases ht : a t <;>
    simp [demand,guarded,bridge,Clause.eval_cons,Clause.eval_nil,Literal.eval,hs,ht] at *
  cases hx : a x <;> cases hy : a y <;> simp_all

def name (r : Row) (i : Nat) : Nat := (r[i]?.getD (0,false)).1

def emit (f : Rows) (u v : Row) : Rows :=
  let s := name u 0
  let x := name u 1
  let y := name v 1
  let t := name u 2
  if u == guarded s x t && v == guarded s y t && f.contains (demand x y)
  then [bridge s t] else []

def narrowBoard (f : Rows) : Rows :=
  (f.filter (fun r => decide (r.length ≤ 2))) ++
    f.flatMap (fun u => f.flatMap (fun v => emit f u v))

theorem emit_width {f : Rows} {u v r : Row} (seen : r ∈ emit f u v) : r.length ≤ 2 := by
  simp only [emit] at seen
  split at seen
  · obtain rfl := List.mem_singleton.mp seen
    exact le_rfl
  · exact (List.not_mem_nil seen).elim

theorem emit_sound {f : Rows} {u v r : Row} {a : Nat → Bool}
    (model : f.eval a = true) (hu : u ∈ f) (hv : v ∈ f) (seen : r ∈ emit f u v) :
    r.eval a = true := by
  simp only [emit] at seen
  split at seen
  next checks =>
    obtain rfl := List.mem_singleton.mp seen
    have h := Bool.and_eq_true_iff.mp checks
    have shape := Bool.and_eq_true_iff.mp h.1
    have all := (CNF.eval_eq_true_iff ..).mp model
    exact fusion_entails a (all _ (List.contains_iff_mem.mp h.2))
      (Eq.mp (congrArg (fun row : Row => row.eval a = true) (beq_iff_eq.mp shape.1)) (all u hu))
      (Eq.mp (congrArg (fun row : Row => row.eval a = true) (beq_iff_eq.mp shape.2)) (all v hv))
  · exact (List.not_mem_nil seen).elim

theorem narrow_width (f : Rows) : ∀ r ∈ narrowBoard f,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with old | new
  · exact of_decide_eq_true (List.mem_filter.mp old).2
  obtain ⟨u,_,items⟩ := List.mem_flatMap.mp new
  obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp items
  exact emit_width hit

theorem narrow_sound {f : Rows} {a : Nat → Bool} (model : f.eval a = true) :
    (narrowBoard f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with old | new
  · exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp old).1
  obtain ⟨u,hu,items⟩ := List.mem_flatMap.mp new
  obtain ⟨v,hv,hit⟩ := List.mem_flatMap.mp items
  exact emit_sound model hu hv hit

def refute (f : Rows) : Option Bool :=
  if TwoSAT.solve (narrowBoard f) then none else some false

theorem refute_sound {f : Rows} (result : refute f = some false) : ¬ f.Satisfiable := by
  intro ⟨a,model⟩
  have checked := (TwoSAT.solve_eq_true_iff (narrowBoard f)).mpr
    ⟨narrow_width f,⟨a,narrow_sound model⟩⟩
  simp [refute,checked] at result

theorem emit_guarded {f : Rows} {s x y t : Nat} (cover : demand x y ∈ f) :
    emit f (guarded s x t) (guarded s y t) = [bridge s t] := by
  simp [emit,name,guarded,cover]

theorem fusion_detected {f : Rows} {s x y t : Nat} (cover : demand x y ∈ f)
    (left : guarded s x t ∈ f) (right : guarded s y t ∈ f) :
    bridge s t ∈ narrowBoard f := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨_,left,List.mem_flatMap.mpr ⟨_,right,?_⟩⟩
  rw [emit_guarded cover]
  exact List.mem_cons_self

theorem implies_stage (a : Nat → Bool) (s t : Nat) :
    (bridge s t).eval a = true ↔ (a s = true → a t = true) := by
  cases hs : a s <;> cases ht : a t <;>
    simp [bridge,Clause.eval_cons,Clause.eval_nil,Literal.eval,hs,ht]

def raw (n : Nat) : Rows := exterior n ++ source n

theorem raw_size (n : Nat) : (raw n).length = 4*n+2 := by
  rw [raw,List.length_append,exterior_count,source_count]
  omega

theorem raw_is_width_three (n : Nat) : WidthThree (raw n) := by
  intro r used
  rcases List.mem_append.mp used with outer | inner
  · exact (exterior_width n r outer).trans (by decide)
  · exact (source_horn_width n).2 r inner

theorem refutes_family (n : Nat) : refute (raw n) = some false := by
  have unsat : ¬ (narrowBoard (raw n)).Satisfiable := by
    rintro ⟨a,model⟩
    have good := (CNF.eval_eq_true_iff ..).mp model
    have retain {r : Row} (used : r ∈ raw n) (short : r.length ≤ 2) :
        r ∈ narrowBoard (raw n) := List.mem_append_left _ (List.mem_filter.mpr ⟨used,by simp [short]⟩)
    have unitStart : [(carry 0,true)] ∈ raw n := List.mem_append_right _ List.mem_cons_self
    have unitEnd : [(carry n,false)] ∈ raw n := List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    have step (i : Nat) (hi : i < n) : bridge (carry i) (carry (i+1)) ∈ narrowBoard (raw n) := by
      have cover : demand (port i false) (port i true) ∈ raw n :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_cons_self⟩)
      have localLink (b : Bool) : guarded (carry i) (port i b) (carry (i+1)) ∈ raw n := by
        apply List.mem_append_right
        apply List.mem_cons_of_mem
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by cases b <;> simp [links,link,guarded]⟩
      exact fusion_detected cover (localLink false) (localLink true)
    have path (i : Nat) (hi : i ≤ n) : a (carry i) = true := by
      induction i with
      | zero => simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using good _ (retain unitStart (by decide))
      | succ i ih =>
        exact (implies_stage ..).mp (good _ (step i (by omega))) (ih (by omega))
    have off : a (carry n) = false := by
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using good _ (retain unitEnd (by simp))
    exact Bool.false_ne_true (off.symm.trans (path n le_rfl))
  have no : TwoSAT.solve (narrowBoard (raw n)) = false := by
    apply Bool.eq_false_of_not_eq_true
    exact fun yes => unsat ((TwoSAT.solve_eq_true_iff _).mp yes).2
  simp [refute,no]

#print axioms fusion_entails
#print axioms narrow_width
#print axioms narrow_sound
#print axioms refute_sound
#print axioms fusion_detected
#print axioms raw_size
#print axioms raw_is_width_three
#print axioms refutes_family

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.PairedLadder.Fuse
