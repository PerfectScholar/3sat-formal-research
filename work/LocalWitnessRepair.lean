import TernaryBalancedRank

/-! A bounded search for certificates that safely overwrite one variable. -/
namespace LocalWitnessRepair

open Cslib.Logic.PL

variable {V : Type} [DecidableEq V]

def overwrite (a : V → Bool) (x : V) (b : Bool) (v : V) : Bool :=
  if v = x then b else a v

def Safe (f : CNF V) (x : V) (b : Bool) : Prop :=
  ∀ a, f.eval a = true → f.eval (overwrite a x b) = true

def LocalSafe (premises : CNF V) (c : Clause V) (x : V) (b : Bool) : Prop :=
  ∀ a, premises.eval a = true → Clause.eval a c = true →
    Clause.eval (overwrite a x b) c = true

def scope (premises : CNF V) (c : Clause V) : List V :=
  (c :: premises).flatMap (fun d => d.map Prod.fst)

def samples : List V → List (V → Bool)
  | [] => [fun _ => false]
  | v :: tail => (samples tail).flatMap (fun a => [overwrite a v false, overwrite a v true])

theorem samples_length (vars : List V) : (samples vars).length = 2 ^ vars.length := by
  induction vars with
  | nil => rfl
  | cons v tail ih =>
    have count (l : List (V → Bool)) :
        (l.flatMap (fun a => [overwrite a v false, overwrite a v true])).length = l.length * 2 := by
      induction l with
      | nil => rfl
      | cons _ _ ih =>
        simp [ih, Nat.add_mul, Nat.add_comm]
        omega
    rw [samples, count, ih, List.length_cons, pow_succ]

theorem samples_complete (vars : List V) (a : V → Bool) :
    ∃ e ∈ samples vars, ∀ v ∈ vars, e v = a v := by
  induction vars with
  | nil => exact ⟨fun _ => false, by simp [samples], by simp⟩
  | cons x tail ih =>
    obtain ⟨old, member, agrees⟩ := ih
    refine ⟨overwrite old x (a x), List.mem_flatMap.mpr ⟨old, member, ?_⟩, ?_⟩
    · cases a x <;> simp
    · intro v present
      by_cases same : v = x
      · subst v
        simp [overwrite]
      · have inTail := (List.mem_cons.mp present).resolve_left same
        simpa [overwrite, same] using agrees v inTail

omit [DecidableEq V] in
private theorem clause_agrees (c : Clause V) (a e : V → Bool)
    (eq : ∀ l ∈ c, a l.1 = e l.1) : Clause.eval a c = Clause.eval e c := by
  induction c with
  | nil => rfl
  | cons l tail ih =>
    have same := eq l (by simp)
    rw [Clause.eval_cons, Clause.eval_cons, ih (fun u present => eq u (by simp [present]))]
    simp [Literal.eval, same]

omit [DecidableEq V] in
private theorem agrees_on_scope (premises : CNF V) (c : Clause V) (a e : V → Bool)
    (same : ∀ v ∈ scope premises c, a v = e v) (d : Clause V) (member : d ∈ c :: premises) :
    ∀ l ∈ d, a l.1 = e l.1 := by
  intro l hl
  apply same
  exact List.mem_flatMap.mpr ⟨d, member, List.mem_map.mpr ⟨l, hl, rfl⟩⟩

def localCheck (premises : CNF V) (c : Clause V) (x : V) (b : Bool) : Bool :=
  (samples (scope premises c)).all fun a =>
    !(premises.eval a && Clause.eval a c) || Clause.eval (overwrite a x b) c

theorem localCheck_correct (premises : CNF V) (c : Clause V) (x : V) (b : Bool) :
    localCheck premises c x b = true ↔ LocalSafe premises c x b := by
  rw [localCheck, List.all_eq_true]
  constructor
  · intro passed a premise input
    obtain ⟨e, present, agree⟩ := samples_complete (scope premises c) a
    have same := fun d hd => agrees_on_scope premises c e a agree d hd
    have premiseE : premises.eval e = true := (CNF.eval_eq_true_iff _ _).mpr (by
      intro d member
      rw [clause_agrees d e a (same d (by simp [member]))]
      exact (CNF.eval_eq_true_iff _ _).mp premise d member)
    have inputE : Clause.eval e c = true := by
      rw [clause_agrees c e a (same c (by simp)), input]
    have good := passed e present
    simp only [premiseE, inputE, Bool.and_self, Bool.not_true, Bool.false_or] at good
    rw [← clause_agrees c (overwrite e x b) (overwrite a x b)]
    · exact good
    · intro l hl
      simp only [overwrite]
      rw [same c (by simp) l hl]
  · intro safe a _
    cases p : premises.eval a
    · simp
    · cases q : Clause.eval a c
      · simp
      · simpa [p, q] using safe a p q

omit [DecidableEq V] in
def candidates (f : CNF V) : Nat → List (CNF V)
  | 0 => [[]]
  | r + 1 =>
    let smaller := candidates f r
    smaller ++ f.flatMap (fun c => smaller.map (c :: ·))

omit [DecidableEq V] in
theorem candidates_spec (f support : CNF V) (r : Nat) :
    support ∈ candidates f r ↔ support ⊆ f ∧ support.length ≤ r := by
  induction r generalizing support with
  | zero =>
    cases support <;> simp [candidates]
  | succ r ih =>
    change support ∈ candidates f r ++ f.flatMap (fun c => (candidates f r).map (c :: ·)) ↔ _
    constructor
    · intro h
      rcases List.mem_append.mp h with old | new
      · obtain ⟨subset, size⟩ := (ih _).mp old
        exact ⟨subset, Nat.le_succ_of_le size⟩
      · obtain ⟨c, member, placed⟩ := List.mem_flatMap.mp new
        obtain ⟨tail, present, rfl⟩ := List.mem_map.mp placed
        obtain ⟨subset, size⟩ := (ih _).mp present
        exact ⟨fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ member) (fun h => subset h),
          Nat.succ_le_succ size⟩
    · rintro ⟨subset, size⟩
      cases support with
      | nil => exact List.mem_append_left _ ((ih []).mpr ⟨by simp, by simp⟩)
      | cons c tail =>
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, subset (by simp), ?_⟩)
        refine List.mem_map.mpr ⟨tail, (ih _).mpr ⟨?_, Nat.le_of_succ_le_succ size⟩, rfl⟩
        exact fun _ h => subset (List.mem_cons_of_mem _ h)

omit [DecidableEq V] in
theorem candidates_length (f : CNF V) (r : Nat) :
    (candidates f r).length = (f.length + 1) ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have count (l : CNF V) :
        (l.flatMap (fun c => (candidates f r).map (c :: ·))).length =
          l.length * (candidates f r).length := by
      induction l with
      | nil => simp
      | cons c tail it => simp [it, Nat.add_mul, Nat.add_comm]
    simp only [candidates, List.length_append, count]
    rw [ih, pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm f.length, Nat.add_comm]

def discover (f : CNF V) (x : V) (b : Bool) (r : Nat) : Bool :=
  f.all fun c => (candidates f r).any fun p => localCheck p c x b

theorem discover_iff (f : CNF V) (x : V) (b : Bool) (r : Nat) :
    discover f x b r = true ↔
      ∀ c ∈ f, ∃ p : CNF V, p ⊆ f ∧ p.length ≤ r ∧ LocalSafe p c x b := by
  simp only [discover, List.all_eq_true, List.any_eq_true, candidates_spec,
    localCheck_correct, and_assoc]

theorem discover_safe (f : CNF V) (x : V) (b : Bool) (r : Nat)
    (found : discover f x b r = true) : Safe f x b := by
  intro a sat
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c member
  obtain ⟨p, part, _, good⟩ := (discover_iff f x b r).mp found c member
  have input := (CNF.eval_eq_true_iff _ _).mp sat
  exact good a ((CNF.eval_eq_true_iff _ _).mpr (fun d hd => input d (part hd))) (input c member)

omit [DecidableEq V] in
private theorem scope_length (p : CNF V) (c : Clause V)
    (width : ∀ d ∈ c :: p, d.length ≤ 3) : (scope p c).length ≤ 3 * (p.length + 1) := by
  have all (l : CNF V) (h : ∀ d ∈ l, d.length ≤ 3) :
      (l.flatMap (fun d => d.map Prod.fst)).length ≤ 3 * l.length := by
    induction l with
    | nil => simp
    | cons d tail ih =>
      have first := h d (by simp)
      have remaining := ih (fun u uIn => h u (by simp [uIn]))
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.mul_succ]
      omega
  exact all _ width

theorem local_tests_bound (f p : CNF V) (c : Clause V) (r : Nat)
    (width : ∀ d ∈ f, d.length ≤ 3) (clause : c ∈ f) (candidate : p ∈ candidates f r) :
    (samples (scope p c)).length ≤ 2 ^ (3 * (r + 1)) := by
  obtain ⟨part, size⟩ := (candidates_spec f p r).mp candidate
  have vars := scope_length p c (fun d hd => width d
    ((List.mem_cons.mp hd).elim (fun e => e ▸ clause) (fun h => part h)))
  rw [samples_length]
  exact Nat.pow_le_pow_right (by decide) (vars.trans (Nat.mul_le_mul_left 3 (Nat.succ_le_succ size)))

omit [DecidableEq V] in
private theorem flatMap_length_bound {A B : Type} (items : List A) (expand : A → List B)
    (cap : Nat) (bound : ∀ a ∈ items, (expand a).length ≤ cap) :
    (items.flatMap expand).length ≤ items.length * cap := by
  induction items with
  | nil => simp
  | cons a tail ih =>
    have atHead := bound a (by simp)
    have rest := ih (fun u hu => bound u (by simp [hu]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem full_scan_bound (f : CNF V) (r : Nat) (width : ∀ c ∈ f, c.length ≤ 3) :
    (f.flatMap (fun c => (candidates f r).flatMap (fun p => samples (scope p c)))).length ≤
      f.length * ((f.length + 1) ^ r * 2 ^ (3 * (r + 1))) := by
  apply flatMap_length_bound
  intro c member
  rw [← candidates_length f r]
  exact flatMap_length_bound _ _ _ (fun p candidate => local_tests_bound f p c r width member candidate)

def restrictClause (x : V) (b : Bool) (c : Clause V) : Option (Clause V) :=
  if (x, b) ∈ c then none else some (c.filter fun l => l.1 != x)

def restrict (f : CNF V) (x : V) (b : Bool) : CNF V :=
  f.filterMap (restrictClause x b)

private theorem eval_restrictClause (a : V → Bool) (x : V) (b : Bool) (c : Clause V) :
    ((restrictClause x b c).map (Clause.eval a)).getD true =
      Clause.eval (overwrite a x b) c := by
  unfold restrictClause
  by_cases hit : (x, b) ∈ c
  · simp only [hit, ite_true, Option.map_none, Option.getD_none]
    symm
    apply List.any_eq_true.mpr
    exact ⟨(x, b), hit, by simp [Literal.eval, overwrite]⟩
  · simp only [hit, ite_false, Option.map_some, Option.getD_some]
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval, List.any_eq_true, List.mem_filter, bne_iff_ne,
      Literal.eval_eq_true_iff]
    constructor
    · rintro ⟨l, ⟨member, other⟩, works⟩
      exact ⟨l, member, by simpa [overwrite, other] using works⟩
    · rintro ⟨l, member, works⟩
      have other : l.1 ≠ x := by
        intro same
        have value : b = l.2 := by simpa [overwrite, same] using works
        apply hit
        have eq : l = (x, b) := Prod.ext same value.symm
        rwa [← eq]
      exact ⟨l, ⟨member, other⟩, by simpa [overwrite, other] using works⟩

theorem restrict_eval (f : CNF V) (x : V) (b : Bool) (a : V → Bool) :
    (restrict f x b).eval a = f.eval (overwrite a x b) := by
  induction f with
  | nil => rfl
  | cons c tail ih =>
    have localEval := eval_restrictClause a x b c
    change CNF.eval a ((c :: tail).filterMap (restrictClause x b)) = _
    change CNF.eval a (tail.filterMap (restrictClause x b)) = _ at ih
    cases step : restrictClause x b c with
    | none =>
      simp only [step, Option.map_none, Option.getD_none] at localEval
      simpa [List.filterMap_cons, step, CNF.eval_cons, ← localEval] using ih
    | some d =>
      simp only [step, Option.map_some, Option.getD_some] at localEval
      simp [step, CNF.eval_cons, ← localEval, ih]

theorem restrict_sat (f : CNF V) (x : V) (b : Bool) (safe : Safe f x b) :
    (restrict f x b).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨overwrite a x b, (restrict_eval f x b a).symm ▸ h⟩
  · rintro ⟨a, h⟩
    exact ⟨a, (restrict_eval f x b a) ▸ safe a h⟩

theorem absent_after_restrict (f : CNF V) (x : V) (b : Bool) :
    ∀ c ∈ restrict f x b, ∀ l ∈ c, l.1 ≠ x := by
  intro c present l hl
  obtain ⟨original, _, fixed⟩ := List.mem_filterMap.mp present
  unfold restrictClause at fixed
  split at fixed
  · contradiction
  · obtain rfl := Option.some.inj fixed
    exact bne_iff_ne.mp (List.mem_filter.mp hl).2

theorem restrict_length (f : CNF V) (x : V) (b : Bool) :
    (restrict f x b).length ≤ f.length :=
  List.length_filterMap_le _ _

theorem restrict_width (f : CNF V) (x : V) (b : Bool) (maxWidth : Nat)
    (width : ∀ c ∈ f, c.length ≤ maxWidth) :
    ∀ c ∈ restrict f x b, c.length ≤ maxWidth := by
  intro c present
  obtain ⟨original, member, fixed⟩ := List.mem_filterMap.mp present
  unfold restrictClause at fixed
  split at fixed
  · contradiction
  · obtain rfl := Option.some.inj fixed
    exact (List.length_filter_le _ _).trans (width original member)

end LocalWitnessRepair

#print axioms LocalWitnessRepair.localCheck_correct
#print axioms LocalWitnessRepair.discover_safe
#print axioms LocalWitnessRepair.local_tests_bound
#print axioms LocalWitnessRepair.full_scan_bound
#print axioms LocalWitnessRepair.restrict_sat
#print axioms LocalWitnessRepair.absent_after_restrict
