import ResidualLocalBinary

/-! Repeated contextual shortening preserves all assignments and reaches a fixed point. -/
namespace CanonicalResidual.LocalBinary

open Cslib.Logic.PL

abbrev State := CNF Nat × CNF Nat

def tryRow (base : CNF Nat) : Clause Nat → Option (Clause Nat)
  | [a,b,c] => shorten base a b c
  | _ => none

def isBinary (r : Clause Nat) : Bool := decide (r.length ≤ 2)

def start (f : CNF Nat) : State := (f.filter isBinary,f.filter (fun r => !isBinary r))

def insertRow (s : State) (r : Clause Nat) : State :=
  match tryRow s.1 r with
  | none => (s.1,r :: s.2)
  | some short => (short :: s.1,s.2)

def sweep (s : State) : State :=
  let next := s.2.foldl insertRow (s.1,[])
  (next.1,next.2.reverse)

def saturate (f : CNF Nat) : State := sweep^[f.length+1] (start f)

def Fixed (s : State) : Prop := ∀ r ∈ s.2, tryRow s.1 r = none

def output (s : State) : CNF Nat := s.1 ++ s.2

theorem tryRow_spec {b : CNF Nat} (width : Binary b) {r short : Clause Nat}
    (yes : tryRow b r = some short) :
    short.length = 2 ∧ ∀ x : Nat → Bool, b.eval x = true → r.eval x = short.eval x := by
  rcases r with _ | ⟨a,_ | ⟨c,_ | ⟨d,_ | ⟨e,rest⟩⟩⟩⟩ <;> simp only [tryRow,reduceCtorEq] at yes
  have spec := shorten_spec width yes
  refine ⟨?_,spec.2⟩
  rcases spec.1 with rfl | rfl | rfl <;> rfl

theorem start_binary (f : CNF Nat) : Binary (start f).1 := by
  intro c found
  exact of_decide_eq_true (List.mem_filter.mp found).2

theorem start_eval (f : CNF Nat) (x : Nat → Bool) : (output (start f)).eval x = f.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro yes row used
    apply yes row
    cases bit : isBinary row
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨used,by simp [bit]⟩)
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨used,bit⟩)
  · intro yes r used
    rcases List.mem_append.mp used with fromLeft | fromRight
    · exact yes r (List.mem_filter.mp fromLeft).1
    · exact yes r (List.mem_filter.mp fromRight).1

private theorem insert_preserves {s : State} (width : Binary s.1) (r : Clause Nat) (x : Nat → Bool) :
    Binary (insertRow s r).1 ∧ (output (insertRow s r)).eval x = (r.eval x && (output s).eval x) := by
  unfold insertRow
  cases found : tryRow s.1 r with
  | none =>
    exact ⟨width,by simp [output,CNF.eval_append,CNF.eval_cons,Bool.and_left_comm]⟩
  | some short =>
    have spec := tryRow_spec width found
    constructor
    · intro c entry
      rcases List.mem_cons.mp entry with rfl | old
      · simp [spec.1]
      · exact width c old
    · cases core : s.1.eval x
      · simp [output,CNF.eval_append,CNF.eval_cons,core]
      · simp [output,CNF.eval_append,CNF.eval_cons,core,spec.2 x core]

private theorem fold_preserves (rows : CNF Nat) (s : State) (width : Binary s.1) (x : Nat → Bool) :
    Binary (rows.foldl insertRow s).1 ∧
      (output (rows.foldl insertRow s)).eval x = (rows.eval x && (output s).eval x) := by
  induction rows generalizing s with
  | nil => simp [width]
  | cons row rest ih =>
    have step := insert_preserves width row x
    have next := ih (insertRow s row) step.1
    simp only [List.foldl_cons,CNF.eval_cons]
    exact ⟨next.1,by rw [next.2,step.2]; simp [Bool.and_assoc,Bool.and_left_comm]⟩

private theorem eval_reverse (rows : CNF Nat) (x : Nat → Bool) :
    CNF.eval x rows.reverse = rows.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp [CNF.eval_eq_true_iff]

theorem sweep_preserves {s : State} (width : Binary s.1) (x : Nat → Bool) :
    Binary (sweep s).1 ∧ (output (sweep s)).eval x = (output s).eval x := by
  have result := fold_preserves s.2 (s.1,[]) width x
  constructor
  · exact result.1
  · unfold sweep
    let next := s.2.foldl insertRow (s.1,[])
    change CNF.eval x (next.1 ++ next.2.reverse) = (output s).eval x
    rw [CNF.eval_append,eval_reverse,← CNF.eval_append]
    change (output next).eval x = (output s).eval x
    rw [result.2]
    simp [output,CNF.eval_append,Bool.and_comm]

private theorem fold_rejects (rows : CNF Nat) (s : State) :
    (rows.foldl insertRow s).2.length ≤ s.2.length + rows.length ∧
    ((rows.foldl insertRow s).2.length = s.2.length + rows.length →
      (rows.foldl insertRow s).1 = s.1 ∧
        (rows.foldl insertRow s).2 = rows.reverse ++ s.2 ∧
        ∀ r ∈ rows, tryRow s.1 r = none) := by
  induction rows generalizing s with
  | nil => simp
  | cons r rest ih =>
    simp only [List.foldl_cons]
    have result := ih (insertRow s r)
    cases q : tryRow s.1 r with
    | none =>
      simp only [insertRow,q] at result ⊢
      have len : (r :: s.2).length + rest.length = s.2.length + (r :: rest).length := by
        simp only [List.length_cons]
        omega
      refine ⟨result.1.trans len.le,fun eq => ?_⟩
      obtain ⟨core,remain,tests⟩ := result.2 (eq.trans len.symm)
      refine ⟨core,by simpa [List.reverse_cons,List.append_assoc] using remain,?_⟩
      intro d used
      rcases List.mem_cons.mp used with rfl | later
      · exact q
      · exact tests d later
    | some short =>
      simp only [insertRow,q] at result ⊢
      have smaller : (rest.foldl insertRow (short :: s.1,s.2)).2.length <
          s.2.length + (r :: rest).length := by
        simpa only [List.length_cons,Nat.add_succ] using Nat.lt_succ_of_le result.1
      exact ⟨smaller.le,fun eq => (Nat.ne_of_lt smaller eq).elim⟩

theorem pending_le (s : State) : (sweep s).2.length ≤ s.2.length := by
  simpa [sweep] using (fold_rejects s.2 (s.1,[])).1

private theorem fixed_from_length (s : State) (eq : (sweep s).2.length = s.2.length) : Fixed s := by
  have before : (s.2.foldl insertRow (s.1,[])).2.length = ([] : CNF Nat).length + s.2.length := by
    simpa [sweep] using eq
  exact ((fold_rejects s.2 (s.1,[])).2 before).2.2

private theorem fold_all_rejected (b : CNF Nat) (rows kept : CNF Nat)
    (all : ∀ r ∈ rows, tryRow b r = none) : rows.foldl insertRow (b,kept) = (b,rows.reverse ++ kept) := by
  induction rows generalizing kept with
  | nil => simp
  | cons r rest ih =>
    have first := all r (List.mem_cons_self)
    simp only [List.foldl_cons,insertRow,first]
    rw [ih (r :: kept) (fun d hd => all d (List.mem_cons_of_mem _ hd))]
    simp [List.reverse_cons,List.append_assoc]

theorem sweep_of_fixed {s : State} (h : Fixed s) : sweep s = s := by
  unfold sweep
  rw [fold_all_rejected _ _ _ h]
  simp

theorem pending_lt {s : State} (nonfixed : ¬Fixed s) : (sweep s).2.length < s.2.length := by
  exact lt_of_le_of_ne (pending_le s) fun eq => nonfixed (fixed_from_length s eq)

private theorem iterate_fixed {s : State} (h : Fixed s) (n : Nat) : sweep^[n] s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,sweep_of_fixed h]

private theorem fixed_after (fuel : Nat) (s : State) (enough : s.2.length < fuel) : Fixed (sweep^[fuel] s) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    by_cases done : Fixed s
    · simpa only [iterate_fixed done] using done
    · rw [Function.iterate_succ_apply]
      exact ih (sweep s) (by have dec := pending_lt done; omega)

theorem saturate_fixed (f : CNF Nat) : Fixed (saturate f) :=
  fixed_after _ _ (Nat.lt_succ_of_le (List.length_filter_le _ _))

theorem saturate_preserves (f : CNF Nat) (x : Nat → Bool) :
    Binary (saturate f).1 ∧ (output (saturate f)).eval x = f.eval x := by
  have invariant (i : Nat) : Binary (sweep^[i] (start f)).1 ∧
      (output (sweep^[i] (start f))).eval x = f.eval x := by
    induction i with
    | zero => exact ⟨start_binary f,start_eval f x⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have h := sweep_preserves ih.1 x
      exact ⟨h.1,h.2.trans ih.2⟩
  exact invariant _

def visits : Nat → State → Nat
  | 0, _ => 0
  | n+1, s => s.2.length + visits n (sweep s)

theorem visits_bound (n : Nat) (s : State) : visits n s ≤ n*s.2.length := by
  induction n generalizing s with
  | zero => simp [visits]
  | succ n ih =>
    simp only [visits,Nat.succ_mul]
    have next := (ih (sweep s)).trans (Nat.mul_le_mul_left n (pending_le s))
    omega

theorem local_test_budget (f : CNF Nat) : 3*visits (f.length+1) (start f) ≤ 3*((f.length+1)*f.length) :=
  Nat.mul_le_mul_left _ ((visits_bound _ _).trans
    (Nat.mul_le_mul_left _ (List.length_filter_le _ _)))

end CanonicalResidual.LocalBinary

#print axioms CanonicalResidual.LocalBinary.saturate_preserves
#print axioms CanonicalResidual.LocalBinary.saturate_fixed
#print axioms CanonicalResidual.LocalBinary.local_test_budget
