import ResidualPhaseSharedProduct

namespace CanonicalResidual.ProjectionWidth.SharedProduct

open Cslib.Logic.PL Cslib.Complexity
open Unate (Phases model clause_failed)
open AffineCertificate (assumptions assumptions_false)

abbrev Check := (CNF Nat × CNF Nat) × Clause Nat

def binary (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 2))

theorem binary_spec (f : CNF Nat) :
    binary f = true ↔ ∀ r ∈ f, r.length ≤ 2 := by simp [binary]

def removeLiteral (r : Clause Nat) (l : Literal Nat) : Clause Nat :=
  r.filter (· != l)

def cut (c : CNF Nat) (r : Clause Nat) (l : Literal Nat) : Bool :=
  JointPivot.implies (c ++ [[l]],[removeLiteral r l])

private theorem singletonRow (r : Clause Nat) (a : Nat → Bool) :
    CNF.eval a [r] = r.eval a := by simp [CNF.eval_cons]

theorem cut_exact {c : CNF Nat} (shape : ∀ r ∈ c, r.length ≤ 2) {r : Clause Nat}
    {l : Literal Nat} (check : cut c r l = true) (a : Nat → Bool) (ok : c.eval a = true) :
    (removeLiteral r l).eval a = true ↔ r.eval a = true := by
  have small : ∀ u ∈ c ++ [[l]], u.length ≤ 2 := by
    intro u hu
    rcases List.mem_append.mp hu with hc | hs
    · exact shape u hc
    · cases List.mem_singleton.mp hs
      exact (show (1 : Nat) ≤ 2 by decide)
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨m,hm,w⟩
    exact ⟨m,(List.mem_filter.mp hm).1,w⟩
  · rintro ⟨m,hm,w⟩
    by_cases same : m = l
    · subst m
      have both : CNF.eval a (c ++ [[l]]) = true := by
        simp [CNF.eval_append,ok,Literal.eval,w]
      have forced := (JointPivot.implies_spec _ _ small).mp check a both
      rw [singletonRow] at forced
      exact (Clause.eval_eq_true_iff ..).mp forced
    · exact ⟨m,List.mem_filter.mpr ⟨hm,by simp [same]⟩,w⟩

def shorten (c : CNF Nat) (r : Clause Nat) : CNF Nat :=
  if JointPivot.implies (c,[r]) then [] else
    [((r.find? (cut c r)).map (removeLiteral r)).getD r]

theorem shorten_exact {c : CNF Nat} (shape : ∀ r ∈ c, r.length ≤ 2)
    (r : Clause Nat) (a : Nat → Bool) (ok : c.eval a = true) :
    (shorten c r).eval a = true ↔ r.eval a = true := by
  unfold shorten
  split
  · rename_i valid
    have forced := (JointPivot.implies_spec _ _ shape).mp valid a ok
    rw [singletonRow] at forced
    simp [forced]
  · cases selected : r.find? (cut c r) with
    | none => simp
    | some l =>
      simpa [singletonRow] using cut_exact shape (List.find?_some selected) a ok

def refineRows (c t : CNF Nat) : CNF Nat := t.flatMap (shorten c)

theorem refine_exact {c : CNF Nat} (shape : ∀ r ∈ c, r.length ≤ 2)
    (t : CNF Nat) (a : Nat → Bool) (ok : c.eval a = true) :
    (refineRows c t).eval a = true ↔ t.eval a = true := by
  simp only [refineRows,CNF.eval_flatMap_eq_true_iff,shorten_exact shape _ a ok]
  exact (CNF.eval_eq_true_iff ..).symm

theorem assumptions_exact (r : Clause Nat) (a : Nat → Bool) :
    (assumptions r).eval a = true ↔ r.eval a = false := by
  refine ⟨fun h => clause_failed.mpr ?_,assumptions_false⟩
  intro l hl
  have used : [(l.1,!l.2)] ∈ assumptions r := List.mem_map_of_mem hl
  have pin := (CNF.eval_eq_true_iff ..).mp h _ used
  rcases l with ⟨v,b⟩
  cases hv : a v <;> cases b <;> simp_all [Clause.eval_cons,Literal.eval]

theorem assumptions_binary (r : Clause Nat) : ∀ t ∈ assumptions r, t.length ≤ 2 := by
  intro t ht
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp (show t ∈ r.map _ from ht)
  exact (show (1 : Nat) ≤ 2 by decide)

def pinned (q : Check) : CNF Nat := q.1.1 ++ assumptions q.2

theorem pinned_binary {q : Check} (shape : ∀ r ∈ q.1.1, r.length ≤ 2) :
    ∀ r ∈ pinned q, r.length ≤ 2 := by
  intro r hr
  exact (List.mem_append.mp hr).elim (shape r) (assumptions_binary _ r)

def query (q : Check) : CNF Nat :=
  let c := pinned q
  c ++ refineRows c q.1.2

theorem query_exact {q : Check} (shape : ∀ r ∈ q.1.1, r.length ≤ 2) (a : Nat → Bool) :
    (query q).eval a = true ↔ (q.1.1 ++ q.1.2).eval a = true ∧ q.2.eval a = false := by
  simp only [query,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨pinnedOK,remaining⟩
    have good := (refine_exact (pinned_binary shape) _ _ pinnedOK).mp remaining
    have hp : q.1.1.eval a = true ∧ (assumptions q.2).eval a = true := by
      simpa only [pinned,CNF.eval_append,Bool.and_eq_true] using pinnedOK
    exact ⟨⟨hp.1,good⟩,(assumptions_exact ..).mp hp.2⟩
  · rintro ⟨⟨hc,ht⟩,bad⟩
    have pinnedOK : (pinned q).eval a = true := by
      simp [pinned,CNF.eval_append,hc,(assumptions_exact ..).mpr bad]
    exact ⟨pinnedOK,(refine_exact (pinned_binary shape) _ _ pinnedOK).mpr ht⟩

def decideBinary (f : CNF Nat) : Option Bool :=
  if binary f then some (!TwoSAT.solve f) else none

def probe (q : Check) : Option Bool :=
  if JointPivot.implies (q.1.1,[q.2]) then some true else decideBinary (query q)

theorem probe_exact {q : Check} (shape : ∀ r ∈ q.1.1, r.length ≤ 2) {b : Bool}
    (done : probe q = some b) :
    b = true ↔ ∀ a, (q.1.1 ++ q.1.2).eval a = true → q.2.eval a = true := by
  unfold probe at done
  split at done
  · rename_i easy
    cases Option.some.inj done
    refine ⟨fun _ a ok => ?_,fun _ => rfl⟩
    have hc : q.1.1.eval a = true := by
      rw [CNF.eval_append,Bool.and_eq_true] at ok
      exact ok.1
    have ent := (JointPivot.implies_spec _ _ shape).mp easy a hc
    rwa [singletonRow] at ent
  · unfold decideBinary at done
    split at done
    · rename_i small
      cases Option.some.inj done
      rw [Bool.not_eq_true',Bool.eq_false_iff]
      change (¬ TwoSAT.solve (query q) = true) ↔ _
      rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,
        and_iff_right ((binary_spec _).mp small)]
      constructor
      · intro no a ok
        apply Bool.eq_true_of_not_eq_false
        intro bad
        exact no ⟨a,(query_exact shape a).mpr ⟨ok,bad⟩⟩
      · rintro all ⟨a,hit⟩
        obtain ⟨ok,bad⟩ := (query_exact shape a).mp hit
        exact Bool.false_ne_true (bad.symm.trans (all a ok))
    · contradiction

theorem probe_total {q : Check}
    (h : JointPivot.implies (q.1.1,[q.2]) = true ∨ binary (query q) = true) :
    (probe q).isSome = true := by
  unfold probe
  split
  · rfl
  · rename_i slow
    simp [decideBinary,h.resolve_left slow]

def results (d : Prepared) : List (Option Bool) :=
  d.2.2.map (fun r => probe ((d.1,d.2.1),r))

def decideResults (ts : List (Option Bool)) : Option Bool :=
  if ts.contains (some false) then some false else if ts.contains none then none else some true

def decidePrepared (d : Prepared) : Option Bool := decideResults (results d)

theorem decide_exact {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) {b : Bool}
    (done : decidePrepared d = some b) :
    b = true ↔ ∀ r ∈ d.2.2, ∀ a, (short d).eval a = true → r.eval a = true := by
  unfold decidePrepared decideResults at done
  split at done
  · rename_i rejected
    have no : some false ∈ results d := List.contains_iff_mem.mp rejected
    obtain ⟨r,hr,probeFail⟩ := List.mem_map.mp (show some false ∈ d.2.2.map _ from no)
    cases Option.some.inj done
    exact ⟨fun bad => (Bool.false_ne_true bad).elim,
      fun all => (probe_exact shape probeFail).mpr (all r hr)⟩
  · rename_i noReject
    split at done
    · contradiction
    · rename_i allKnown
      cases Option.some.inj done
      refine ⟨fun _ r hr => ?_,fun _ => rfl⟩
      have good : probe ((d.1,d.2.1),r) = some true := by
        cases trial : probe ((d.1,d.2.1),r) with
        | none =>
          exact (allKnown (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨r,hr,trial⟩))).elim
        | some b =>
          cases b
          · exact (noReject (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨r,hr,trial⟩))).elim
          · rfl
      exact (probe_exact shape good).mp rfl

theorem decide_total {d : Prepared}
    (closed : ∀ r ∈ d.2.2, (probe ((d.1,d.2.1),r)).isSome = true) :
    (decidePrepared d).isSome = true := by
  have no : ¬ (results d).contains none = true := by
    intro found
    have used := List.contains_iff_mem.mp found
    obtain ⟨r,hr,trial⟩ := List.mem_map.mp (show none ∈ d.2.2.map _ from used)
    have yes := closed r hr
    rw [trial] at yes
    contradiction
  unfold decidePrepared decideResults
  rw [ite_eq_right no]
  split <;> rfl

def recognize (p : Phases) : Option Bool :=
  if Mixed.binary p then decidePrepared (prepare (Implicate.pair p)) else none

theorem recognize_exact {p : Phases} {b : Bool} (done : recognize p = some b) :
    b = true ↔ Unate.WidthThree p := by
  unfold recognize at done
  split at done
  · rename_i yes
    have h := (Mixed.binary_spec p).mp yes
    exact (decide_exact (context_binary h) done).trans (width_iff_long_entailed h).symm
  · contradiction

theorem recognize_total {p : Phases} (shape : Implicate.Binary p)
    (closed : let d := prepare (Implicate.pair p)
      ∀ r ∈ d.2.2, JointPivot.implies (d.1,[r]) = true ∨ binary (query ((d.1,d.2.1),r)) = true) :
    (recognize p).isSome = true := by
  rw [recognize,ite_eq_left ((Mixed.binary_spec p).mpr shape)]
  exact decide_total (fun r hr => probe_total (closed r hr))

def output (d : Prepared) : Option (CNF Nat) :=
  if decidePrepared d == some true then some (short d) else none

def summarize (p : Phases) : Option (CNF Nat) :=
  if Mixed.binary p then output (prepare (Implicate.pair p)) else none

theorem summarize_exact {p : Phases} {g : CNF Nat} (done : summarize p = some g) :
    (∀ r ∈ g, r.length ≤ 3) ∧ g.vars ⊆ Unate.names p ∧
      ∀ a, g.eval a = true ↔ model p a := by
  unfold summarize output at done
  split at done
  · rename_i yes
    have h := (Mixed.binary_spec p).mp yes
    split at done
    · rename_i hit
      cases Option.some.inj done
      have accepted := (decide_exact (context_binary h) (beq_iff_eq.mp hit)).mp rfl
      refine ⟨short_width h,short_scope h,fun a => ?_⟩
      constructor
      · intro hs
        exact (prepare_eval h a).mpr ⟨hs,(CNF.eval_eq_true_iff ..).mpr (fun r hr => accepted r hr a hs)⟩
      · exact fun hm => ((prepare_eval h a).mp hm).1
    · contradiction
  · contradiction

end CanonicalResidual.ProjectionWidth.SharedProduct

#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.cut_exact
#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.query_exact
#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.recognize_exact
#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.recognize_total
#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.summarize_exact
