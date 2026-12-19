import ForwardKnowledge

/-! Audit an overwrite by reusing a common unit-propagation closure. -/
namespace PropagationRepair

open Cslib.Logic.PL Finset ForwardKnowledge

variable {V : Type} [DecidableEq V]

def opposite (l : Literal V) : Literal V := (l.1, !l.2)

def rule (c : Clause V) (l : Literal V) : Rule (Literal V) :=
  ⟨((c.filter fun x => x != l).map opposite).toFinset, l⟩

def compile (f : CNF V) : List (Rule (Literal V)) :=
  f.flatMap fun c => c.map (rule c)

theorem compile_length (f : CNF V) :
    (compile f).length = (f.map List.length).sum := by
  induction f with
  | nil => rfl
  | cons c tail ih =>
    simp [compile, show List.length (List.flatMap (fun d => List.map (rule d) d) tail) =
      (tail.map List.length).sum from ih]

omit [DecidableEq V] in
private theorem finite_complement (a : V → Bool) (l : Literal V) (different : a l.1 ≠ l.2) :
    a (opposite l).1 = (opposite l).2 := by
  cases ha : a l.1 <;> cases hl : l.2 <;> simp_all [opposite]

theorem original_rule (f : CNF V) (c : Clause V) (l : Literal V)
    (member : c ∈ f) (present : l ∈ c) : rule c l ∈ compile f :=
  List.mem_flatMap.mpr ⟨c, member, List.mem_map.mpr ⟨l, present, rfl⟩⟩

theorem compile_sound (f : CNF V) (a : V → Bool) (model : f.eval a = true) :
    ∀ r ∈ compile f, All (fun l => a l.1 = l.2) r.body → a r.head.1 = r.head.2 := by
  intro r member derived
  obtain ⟨c, inF, hr⟩ := List.mem_flatMap.mp member
  obtain ⟨target, _, rfl⟩ := List.mem_map.mp hr
  have someTrue := (CNF.eval_eq_true_iff _ _).mp model c inF
  obtain ⟨l, present, h⟩ := List.any_eq_true.mp someTrue
  have sign : a l.1 = l.2 := by simpa only [Literal.eval_eq_true_iff] using h
  by_cases same : l = target
  · simpa [rule, same] using sign
  · have refuted : opposite l ∈ (rule c target).body := by
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨present, bne_iff_ne.mpr same⟩, rfl⟩
    have oppositeSign := derived _ refuted
    have impossible : l.2 = !l.2 := sign.symm.trans oppositeSign
    cases hl : l.2 <;> simp [hl] at impossible

def falsify (c : Clause V) : Finset (Literal V) := (c.map opposite).toFinset

def conflict (facts : Finset (Literal V)) : Bool := decide (∃ l ∈ facts, opposite l ∈ facts)

theorem conflict_mono {seed larger : Finset (Literal V)} (subset : seed ⊆ larger)
    (flag : conflict seed = true) : conflict larger = true := by
  obtain ⟨l, yes, no⟩ := of_decide_eq_true flag
  exact decide_eq_true ⟨l, subset yes, subset no⟩

theorem conflict_sound (a : V → Bool) (facts : Finset (Literal V))
    (truth : All (fun l => a l.1 = l.2) facts) (bad : conflict facts = true) : False := by
  obtain ⟨l, yes, no⟩ := of_decide_eq_true bad
  have impossible : l.2 = !l.2 := (truth l yes).symm.trans (truth _ no)
  cases hl : l.2 <;> simp [hl] at impossible

theorem falsify_sound (c : Clause V) (a : V → Bool) (fails : Clause.eval a c = false) :
    All (fun l => a l.1 = l.2) (falsify c) := by
  intro target present
  obtain ⟨l, inClause, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp present)
  apply finite_complement
  intro yes
  have sat : Clause.eval a c = true :=
    List.any_eq_true.mpr ⟨l, inClause, by simpa only [Literal.eval_eq_true_iff] using yes⟩
  rw [fails] at sat
  contradiction

def query (program : List (Rule (Literal V))) (known : Finset (Literal V)) (c : Clause V) : Bool :=
  let seed := known ∪ falsify c
  if conflict seed then true else conflict (close program seed)

theorem query_as_closure (program : List (Rule (Literal V))) (known : Finset (Literal V)) (c : Clause V) :
    query program known c = conflict (close program (known ∪ falsify c)) := by
  unfold query
  cases present : conflict (known ∪ falsify c)
  · simp [present]
  · simp [present, conflict_mono (close_contains program _) present]

theorem query_reuse (program : List (Rule (Literal V))) (seed : Finset (Literal V)) (c : Clause V) :
    query program (close program seed) c = query program seed c := by
  rw [query_as_closure, query_as_closure, reuse]

private theorem seed_conflict_of_fact (known : Finset (Literal V))
    (c : Clause V) (l : Literal V) (fact : l ∈ known) (present : l ∈ c) :
    conflict (known ∪ falsify c) = true := by
  apply decide_eq_true
  have negated : opposite l ∈ falsify c := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, present, rfl⟩)
  exact ⟨l, mem_union_left _ fact, mem_union_right _ negated⟩

theorem query_of_fact (program : List (Rule (Literal V))) (known : Finset (Literal V))
    (c : Clause V) (l : Literal V) (fact : l ∈ known) (present : l ∈ c) :
    query program known c = true := by
  simp [query, seed_conflict_of_fact known c l fact present]

def querySweeps (program : List (Rule (Literal V))) (known : Finset (Literal V)) (c : Clause V) : Nat :=
  let seed := known ∪ falsify c
  if conflict seed then 0 else sweeps program (heads program \ seed).card seed

theorem query_of_fact_skips (program : List (Rule (Literal V))) (known : Finset (Literal V))
    (c : Clause V) (l : Literal V) (fact : l ∈ known) (present : l ∈ c) :
    querySweeps program known c = 0 := by
  simp [querySweeps, seed_conflict_of_fact known c l fact present]

theorem query_of_original (f : CNF V) (known : Finset (Literal V)) (c : Clause V)
    (member : c ∈ f) (nonempty : c ≠ []) : query (compile f) known c = true := by
  obtain ⟨l, tail, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  let seed := known ∪ falsify (l :: tail)
  have full : (rule (l :: tail) l).body ⊆ close (compile f) seed := by
    intro o present
    obtain ⟨source, survives, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp present)
    have negated : opposite source ∈ falsify (l :: tail) :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨source, (List.mem_filter.mp survives).1, rfl⟩)
    exact close_contains _ _ (mem_union_right _ negated)
  have derived := derives_of_closed (close_closed (compile f) seed)
    (original_rule f _ l member (by simp)) full
  rw [query_as_closure]
  apply decide_eq_true
  exact ⟨l, derived, close_contains _ _ (mem_union_right _ (by simp [falsify]))⟩

def branchKnown (f : CNF V) (x : V) (b : Bool) : Finset (Literal V) :=
  close (compile f) {(x, !b)}

theorem branch_closed (f : CNF V) (x : V) (b : Bool) :
    Closed (compile f) (branchKnown f x b) := by
  unfold branchKnown
  exact close_closed (compile f) {(x, !b)}

theorem branch_seed (f : CNF V) (x : V) (b : Bool) : (x, !b) ∈ branchKnown f x b := by
  unfold branchKnown
  exact close_contains (compile f) {(x, !b)} (mem_singleton_self _)

def audit (f : CNF V) (x : V) (b : Bool) : Bool :=
  let program := compile f
  let base := close program {(x, !b)}
  f.any List.isEmpty || (LocalWitnessRepair.restrict f x b).all (query program base)

theorem audit_of_queries (f : CNF V) (x : V) (b : Bool)
    (passes : ∀ c ∈ LocalWitnessRepair.restrict f x b,
      query (compile f) (branchKnown f x b) c = true) : audit f x b = true :=
  Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr passes))

theorem query_entails (f : CNF V) (a : V → Bool) (known : Finset (Literal V)) (c : Clause V)
    (model : f.eval a = true) (holds : All (fun l => a l.1 = l.2) known)
    (passes : query (compile f) known c = true) : Clause.eval a c = true := by
  cases hc : Clause.eval a c
  · have assumption : All (fun l : Literal V => a l.1 = l.2) (known ∪ falsify c) := by
      intro l hl
      exact (mem_union.mp hl).elim (holds l) (falsify_sound c a hc l)
    rw [query_as_closure] at passes
    exact (conflict_sound a _
      (close_sound _ _ (compile_sound f a model) _ assumption) passes).elim
  · rfl

theorem audit_sound (f : CNF V) (x : V) (b : Bool) (passes : audit f x b = true) :
    LocalWitnessRepair.Safe f x b := by
  intro a model
  by_cases unchanged : a x = b
  · have eq : LocalWitnessRepair.overwrite a x b = a := by
      funext v
      by_cases same : v = x
      · subst v
        simp [LocalWitnessRepair.overwrite, unchanged]
      · simp [LocalWitnessRepair.overwrite, same]
    rwa [eq]
  have branch : a x = !b := finite_complement a (x, b) unchanged
  have seed : All (fun l => a l.1 = l.2) ({(x, !b)} : Finset (Literal V)) := by
    intro l hl
    obtain rfl := mem_singleton.mp hl
    exact branch
  have parentTrue := (CNF.eval_eq_true_iff _ _).mp model
  have every : ∀ c ∈ LocalWitnessRepair.restrict f x b, query (compile f) (branchKnown f x b) c = true := by
    rcases Bool.or_eq_true_iff.mp passes with empty | certified
    · obtain ⟨c, member, hc⟩ := List.any_eq_true.mp empty
      have eq : c = [] := List.isEmpty_iff.mp hc
      subst c
      have contradiction := parentTrue [] member
      simp at contradiction
    · exact List.all_eq_true.mp certified
  rw [← LocalWitnessRepair.restrict_eval]
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c member
  have base : All (fun l : Literal V => a l.1 = l.2) (branchKnown f x b) :=
    close_sound _ _ (compile_sound f a model) _ seed
  exact query_entails f a (branchKnown f x b) c model base (every c member)

theorem audited_restriction (f : CNF V) (x : V) (b : Bool) (passes : audit f x b = true) :
    (LocalWitnessRepair.restrict f x b).Satisfiable ↔ f.Satisfiable :=
  LocalWitnessRepair.restrict_sat f x b (audit_sound f x b passes)

end PropagationRepair

#print axioms PropagationRepair.compile_sound
#print axioms PropagationRepair.query_reuse
#print axioms PropagationRepair.query_of_fact_skips
#print axioms PropagationRepair.audit_sound
#print axioms PropagationRepair.audited_restriction
