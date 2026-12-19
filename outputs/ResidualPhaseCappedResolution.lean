import ResidualPhaseBudgetResolutionNative

/-! Exact resolution with a fixed cap on the input's encoded state size. -/
namespace CanonicalResidual.PhaseJoin.Neighbourhood.Cap

open Cslib.Logic.PL Turing.MultiTapeTM
open Sparse (Query leftNames rightRows resolve resource)

def admissible (limit : Nat) (p : Query) : Bool := (!(rightRows p.1).vars.contains p.2) &&
  decide (resource (resolve p) ≤ limit)

theorem admissible_iff {limit : Nat} {p : Query} : admissible limit p = true ↔
    RightFree p.1 p.2 ∧ resource (resolve p) ≤ limit := by
  simp only [admissible,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    List.contains_iff_mem,decide_eq_true_eq,Sparse.rightFree_iff]

theorem admits_budget {limit : Nat} {p : Query} (fits : resource p.1 ≤ limit) (ok : Budget.admissible p = true) :
    admissible limit p = true := by
  obtain ⟨free,h⟩ := Budget.admissible_iff.mp ok
  exact admissible_iff.mpr ⟨free,h.trans fits⟩

def pick (limit : Nat) (s : Split) : Option Nat := (leftNames s).find? fun v => admissible limit (s,v)

theorem pick_spec {limit : Nat} {s : Split} {v : Nat} (found : pick limit s = some v) :
    v ∈ leftNames s ∧ admissible limit (s,v) = true :=
  ⟨List.mem_of_find?_eq_some found,List.find?_some (p := fun u => admissible limit (s,u)) found⟩

theorem pick_none {limit : Nat} {s : Split} : pick limit s = none ↔
    ∀ v ∈ leftNames s, admissible limit (s,v) = false := by
  simp [pick,List.find?_eq_none]

def reduce (limit : Nat) (s : Split) : Split := (pick limit s).elim s (fun v => resolve (s,v))

theorem reduce_resource {limit : Nat} {s : Split} (fits : resource s ≤ limit) :
    resource (reduce limit s) ≤ limit := by
  cases h : pick limit s with
  | none => simpa [reduce,h] using fits
  | some v => simpa [reduce,h] using (admissible_iff.mp (pick_spec h).2).2

theorem reduce_decreases {limit : Nat} {s : Split} {v : Nat} (found : pick limit s = some v) :
    (leftNames (reduce limit s)).length < (leftNames s).length := by
  simpa [reduce,found] using Sparse.resolve_decreases (pick_spec found).1

private theorem iterate_none {limit : Nat} {s : Split} (stop : pick limit s = none) (n : Nat) :
    (reduce limit)^[n] s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [reduce,stop]

theorem iterate_fixed (limit : Nat) {s : Split} (n : Nat) (enough : (leftNames s).length ≤ n) :
    pick limit ((reduce limit)^[n] s) = none := by
  induction n generalizing s with
  | zero =>
    have empty : leftNames s = [] := List.length_eq_zero_iff.mp (by omega)
    simp [pick,empty]
  | succ n ih =>
    cases found : pick limit s with
    | none => rw [iterate_none found,found]
    | some v =>
      rw [Function.iterate_succ_apply]
      exact ih (by have drops := reduce_decreases found; omega)

def trace (limit : Nat) : Nat → Split → List Nat
  | 0, _ => []
  | n+1, s => (pick limit s).elim [] (fun v => v :: trace limit n (resolve (s,v)))

theorem iterate_exact (limit n : Nat) (s : Split) (a : Nat → Bool) :
    eval ((reduce limit)^[n] s) a = true ↔ ((trace limit n s).foldl quantify (fun x => eval s x = true)) a := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases found : pick limit s with
    | none => simp [trace,found,iterate_none found]
    | some v =>
      have free := (admissible_iff.mp (pick_spec found).2).1
      have equiv : (fun x => eval (resolve (s,v)) x = true) = quantify (fun x => eval s x = true) v :=
        funext fun x => propext (Sparse.resolve_exact free x)
      rw [Function.iterate_succ_apply,show reduce limit s = resolve (s,v) by simp [reduce,found],
        ih,trace,found,Option.elim_some,List.foldl_cons,equiv]

theorem iterate_resource {limit : Nat} {s : Split} (fits : resource s ≤ limit) (n : Nat) :
    resource ((reduce limit)^[n] s) ≤ limit := by
  induction n with
  | zero => exact fits
  | succ n ih => rw [Function.iterate_succ_apply']; exact reduce_resource ih

def saturate (limit : Nat) (s : Split) : Split := (reduce limit)^[(leftNames s).length] s

theorem saturate_progress {limit : Nat} {s : Split} {v : Nat} (found : pick limit s = some v) :
    (leftNames (saturate limit s)).length < (leftNames s).length := by
  have run (q : Split) (n : Nat) : (leftNames ((reduce limit)^[n] q)).length ≤ (leftNames q).length := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      cases next : pick limit ((reduce limit)^[n] q) with
      | none => simpa [reduce,next] using ih
      | some u => exact (reduce_decreases next).le.trans ih
  have nonzero := Nat.ne_of_gt (List.length_pos_of_mem (pick_spec found).1)
  obtain ⟨n,nb⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  rw [saturate,nb,Function.iterate_succ_apply,← nb]
  exact (run (reduce limit s) n).trans_lt (reduce_decreases found)

theorem saturate_sat (limit : Nat) (s : Split) : (∃ a, eval (saturate limit s) a = true) ↔ ∃ a, eval s a = true := by
  have one (q : Split) : (∃ a, eval (reduce limit q) a = true) ↔ ∃ a, eval q a = true := by
    cases found : pick limit q with
    | none => simp [reduce,found]
    | some v =>
      simp only [reduce,found,Option.elim_some]
      have free := (admissible_iff.mp (pick_spec found).2).1
      constructor
      · rintro ⟨a,model⟩
        obtain ⟨b,model⟩ := (Sparse.resolve_exact free a).mp model
        exact ⟨_,model⟩
      · rintro ⟨a,model⟩
        exact ⟨a,(Sparse.resolve_exact free a).mpr ⟨a v,by simpa only [Function.update_eq_self] using model⟩⟩
  have full (n : Nat) : (∃ a, eval ((reduce limit)^[n] s) a = true) ↔ ∃ a, eval s a = true := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',one,ih]
  exact full _

def allowance (s : Split) : Nat := resource s + (encSplit s).length

def prepare (s : Split) : Split := saturate (allowance s) (Budget.prepare s)

theorem prepare_fixed (s : Split) : pick (allowance s) (prepare s) = none := iterate_fixed _ _ le_rfl

theorem prepare_sat (s : Split) : (∃ a, eval (prepare s) a = true) ↔ ∃ a, eval s a = true :=
  (saturate_sat _ _).trans (Budget.prepare_sat s)

theorem allowance_bound (s : Split) : allowance s ≤
    2 * (encSplit s).length + 8 * ((encSplit s).length * (encSplit s).length) := by
  have bound := Sparse.resource_bound s
  unfold allowance
  omega

theorem prepare_resource (s : Split) : resource (prepare s) ≤ allowance s :=
  iterate_resource ((Budget.prepare_resource s).trans (Nat.le_add_right ..)) _

def unchecked (s : Split) (order : List Nat) : Split :=
  order.foldl (fun now v => resolve (now,v)) s

def checked (limit : Nat) : Split → List Nat → Option Split
  | s, [] => some s
  | s, v::rest => if admissible limit (s,v) then checked limit (resolve (s,v)) rest else none

theorem checked_unchecked {limit : Nat} {s out : Split} {order : List Nat}
    (ok : checked limit s order = some out) : unchecked s order = out := by
  induction order generalizing s with
  | nil => exact Option.some.inj ok
  | cons v rest ih =>
    cases can : admissible limit (s,v) with
    | false => simp [checked,can] at ok
    | true => exact ih (by simpa [checked,can] using ok)

theorem checked_resource {limit : Nat} {s out : Split} {order : List Nat}
    (fits : resource s ≤ limit) (ok : checked limit s order = some out) : resource out ≤ limit := by
  induction order generalizing s with
  | nil => exact (Option.some.inj ok) ▸ fits
  | cons v rest ih =>
    cases can : admissible limit (s,v) with
    | false => simp [checked,can] at ok
    | true => exact ih (admissible_iff.mp can).2 (by simpa [checked,can] using ok)

theorem checked_exact {limit : Nat} {s out : Split} {order : List Nat}
    (ok : checked limit s order = some out) (a : Nat → Bool) :
    eval out a = true ↔ (order.foldl quantify (fun x => eval s x = true)) a := by
  induction order generalizing s with
  | nil =>
    have eq : s = out := Option.some.inj ok
    subst out
    rfl
  | cons v rest ih =>
    cases can : admissible limit (s,v) with
    | false => simp [checked,can] at ok
    | true =>
      have pass : checked limit (resolve (s,v)) rest = some out := by simpa [checked,can] using ok
      have same : (fun x => eval (resolve (s,v)) x = true) = quantify (fun x => eval s x = true) v :=
        funext fun x => propext (Sparse.resolve_exact (admissible_iff.mp can).1 x)
      rw [List.foldl_cons,← same]
      exact ih pass

end CanonicalResidual.PhaseJoin.Neighbourhood.Cap

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.iterate_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.prepare_sat
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.checked_resource
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.checked_exact
