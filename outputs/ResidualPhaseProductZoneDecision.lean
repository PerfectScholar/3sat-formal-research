import ResidualPhaseProductZone

namespace CanonicalResidual.ProjectionWidth.ProductZone

open Cslib.Logic.PL Cslib.Complexity
open Unate (Phases model)
open SharedProduct (Prepared short)

def chooseAnswer (preferred : Bool) (xs : List (Option Bool)) : Option Bool :=
  if xs.contains (some preferred) then some preferred
  else if xs.contains none then none else some (!preferred)

theorem chooseAnswer_exact {α : Type} {xs : List α} {trial : α → Option Bool} {P : α → Prop}
    {preferred b : Bool}
    (correct : ∀ x ∈ xs, ∀ {t}, trial x = some t → (t = preferred ↔ P x))
    (done : chooseAnswer preferred (xs.map trial) = some b) :
    b = preferred ↔ ∃ x ∈ xs, P x := by
  unfold chooseAnswer at done
  split at done
  · rename_i hit
    obtain ⟨x,hx,seen⟩ := List.mem_map.mp (List.contains_iff_mem.mp hit)
    cases Option.some.inj done
    exact ⟨fun h => ⟨x,hx,(correct x hx seen).mp h⟩,fun _ => rfl⟩
  · rename_i noPreferred
    split at done
    · contradiction
    · rename_i allKnown
      cases Option.some.inj done
      constructor
      · intro h
        cases preferred <;> cases h
      · rintro ⟨x,hx,hp⟩
        cases seen : trial x with
        | none =>
          exact (allKnown (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,seen⟩))).elim
        | some t =>
          have same := (correct x hx seen).mpr hp
          subst t
          exact (noPreferred (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,seen⟩))).elim

theorem chooseAnswer_total {α : Type} {xs : List α} {trial : α → Option Bool}
    (preferred : Bool) (known : ∀ x ∈ xs, (trial x).isSome = true) :
    (chooseAnswer preferred (xs.map trial)).isSome = true := by
  have no : ¬ (xs.map trial).contains none = true := by
    intro h
    obtain ⟨x,hx,hv⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    have ok := known x hx
    rw [hv] at ok
    contradiction
  rw [chooseAnswer,ite_eq_right no]
  split <;> rfl

def localProbe (r : Clause Nat) (e : Entry) : Option Bool :=
  SharedProduct.probe (e.2,localTarget e r)

def localAnswers (es : Board) (r : Clause Nat) : List (Option Bool) :=
  (affected es r).map (localProbe r)

def probeBoard (es : Board) (r : Clause Nat) : Option Bool :=
  if Unate.consistent r then chooseAnswer true (localAnswers es r) else some true

theorem probeBoard_exact {d : Prepared} (sat : (short d).Satisfiable)
    (binary : ∀ s ∈ d.1, s.length ≤ 2) {r : Clause Nat} {b : Bool}
    (done : probeBoard (board d) r = some b) : b = true ↔ ¬ Counter (short d) r := by
  unfold probeBoard at done
  split at done
  · rename_i pass
    have correct (e : Entry) (he : e ∈ affected (board d) r) {t : Bool}
        (result : localProbe r e = some t) : t = true ↔ ¬ Counter (formula e) (localTarget e r) := by
      have bounds := local_binary binary (affected_spec.mp he).1
      exact (SharedProduct.probe_exact bounds result).trans not_counter.symm
    have result := chooseAnswer_exact correct done
    rw [counter_iff_affected sat pass]
    constructor
    · intro yes all
      obtain ⟨e,he,hn⟩ := result.mp yes
      exact hn (all e he)
    · intro no
      apply result.mpr
      by_contra! every
      exact no every
  · rename_i impossible
    cases Option.some.inj done
    exact ⟨fun _ bad => impossible (consistent_of_counter bad),fun _ => rfl⟩

theorem probeBoard_total {es : Board} {r : Clause Nat}
    (known : Unate.consistent r = true →
      ∀ e ∈ affected es r, (localProbe r e).isSome = true) :
    (probeBoard es r).isSome = true := by
  unfold probeBoard
  split
  · exact chooseAnswer_total true (known ‹_›)
  · rfl

def runBoard (es : Board) (rs : CNF Nat) : Option Bool :=
  chooseAnswer false (rs.map (probeBoard es))

def run (d : Prepared) : Option Bool := runBoard (board d) d.2.2

theorem run_exact {d : Prepared} (sat : (short d).Satisfiable) (shape : ∀ r ∈ d.1, r.length ≤ 2)
    {b : Bool} (done : run d = some b) :
    b = true ↔ ∀ r ∈ d.2.2, ∀ a, (short d).eval a = true → r.eval a = true := by
  have correct (r : Clause Nat) (_ : r ∈ d.2.2) {t : Bool} (hit : probeBoard (board d) r = some t) :
      t = false ↔ Counter (short d) r := by
    classical
    have yes := probeBoard_exact sat shape hit
    cases t <;> simp_all
  have outcome := chooseAnswer_exact correct done
  constructor
  · intro yes r hr
    apply not_counter.mp
    intro bad
    exact Bool.false_ne_true ((outcome.mpr ⟨r,hr,bad⟩).symm.trans yes)
  · intro all
    cases b
    · obtain ⟨r,hr,contra⟩ := outcome.mp rfl
      exact (not_counter.mpr (all r hr) contra).elim
    · rfl

theorem run_total {d : Prepared}
    (known : ∀ r ∈ d.2.2, Unate.consistent r = true →
      ∀ e ∈ affected (board d) r, (localProbe r e).isSome = true) :
    (run d).isSome = true :=
  chooseAnswer_total false (fun r hr => probeBoard_total (known r hr))

def solvable (p : Phases) : Bool := TwoSAT.solve p.1 || TwoSAT.solve p.2

theorem solvable_exact {p : Phases} (h : Implicate.Binary p) :
    solvable p = true ↔ ∃ a, model p a := by
  rw [solvable,Bool.or_eq_true,TwoSAT.solve_eq_true_iff_mem,TwoSAT.solve_eq_true_iff_mem,
    mem_TwoSAT,mem_TwoSAT,and_iff_right h.1,and_iff_right h.2]
  constructor
  · rintro (⟨a,yes⟩ | ⟨a,yes⟩)
    · exact ⟨a,.inl yes⟩
    · exact ⟨a,.inr yes⟩
  · rintro ⟨a,yes | yes⟩
    · exact .inl ⟨a,yes⟩
    · exact .inr ⟨a,yes⟩

private theorem short_sat {p : Phases} (h : Implicate.Binary p) (sat : solvable p = true) :
    (short (SharedProduct.prepare (Implicate.pair p))).Satisfiable := by
  obtain ⟨a,yes⟩ := (solvable_exact h).mp sat
  exact ⟨a,((SharedProduct.prepare_eval h a).mp yes).1⟩

private theorem empty_summary {p : Phases} (h : Implicate.Binary p) (unsat : ¬ solvable p = true) :
    (∀ r ∈ ([[]] : CNF Nat), r.length ≤ 3) ∧
      (CNF.vars ([[]] : CNF Nat)) ⊆ Unate.names p ∧
      ∀ a, CNF.eval a [[]] = true ↔ model p a := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    cases List.mem_singleton.mp hr
    exact Nat.zero_le 3
  · intro v hv
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hv
    cases List.mem_singleton.mp hr
    exact (List.not_mem_nil lit).elim
  · intro a
    exact ⟨fun h => (Bool.false_ne_true h).elim,
      fun yes => (unsat ((solvable_exact h).mpr ⟨a,yes⟩)).elim⟩

def recognize (p : Phases) : Option Bool :=
  if Mixed.binary p then
    if solvable p then run (SharedProduct.prepare (Implicate.pair p)) else some true
  else none

theorem recognize_exact {p : Phases} {b : Bool} (done : recognize p = some b) :
    b = true ↔ Unate.WidthThree p := by
  unfold recognize at done
  split at done
  · rename_i small
    have h := (Mixed.binary_spec p).mp small
    split at done
    · rename_i sat
      exact (run_exact (short_sat h sat) (SharedProduct.context_binary h) done).trans
        (SharedProduct.width_iff_long_entailed h).symm
    · rename_i unsat
      cases Option.some.inj done
      obtain ⟨width,scope,same⟩ := empty_summary h unsat
      exact ⟨fun _ => ⟨[[]],width,scope,same⟩,fun _ => rfl⟩
  · contradiction

theorem recognize_total {p : Phases} (h : Implicate.Binary p)
    (known : let d := SharedProduct.prepare (Implicate.pair p)
      ∀ r ∈ d.2.2, Unate.consistent r = true →
        ∀ e ∈ affected (board d) r, (localProbe r e).isSome = true) :
    (recognize p).isSome = true := by
  rw [recognize,ite_eq_left ((Mixed.binary_spec p).mpr h)]
  split
  · exact run_total known
  · rfl

def emit (d : Prepared) : Option (CNF Nat) :=
  if run d == some true then some (short d) else none

def summarize (p : Phases) : Option (CNF Nat) :=
  if Mixed.binary p then
    if solvable p then emit (SharedProduct.prepare (Implicate.pair p)) else some [[]]
  else none

theorem summarize_exact {p : Phases} {g : CNF Nat} (done : summarize p = some g) :
    (∀ r ∈ g, r.length ≤ 3) ∧ g.vars ⊆ Unate.names p ∧ ∀ a, g.eval a = true ↔ model p a := by
  unfold summarize at done
  split at done
  · rename_i small
    have h := (Mixed.binary_spec p).mp small
    split at done
    · rename_i sat
      unfold emit at done
      split at done
      · rename_i yes
        have every := (run_exact (short_sat h sat) (SharedProduct.context_binary h)
          (beq_iff_eq.mp yes)).mp rfl
        cases Option.some.inj done
        refine ⟨SharedProduct.short_width h,SharedProduct.short_scope h,fun a => ?_⟩
        constructor
        · intro hs
          exact (SharedProduct.prepare_eval h a).mpr
            ⟨hs,(CNF.eval_eq_true_iff ..).mpr (fun r hr => every r hr a hs)⟩
        · exact fun hm => ((SharedProduct.prepare_eval h a).mp hm).1
      · contradiction
    · rename_i unsat
      cases Option.some.inj done
      exact empty_summary h unsat
  · contradiction

end CanonicalResidual.ProjectionWidth.ProductZone

#print axioms CanonicalResidual.ProjectionWidth.ProductZone.probeBoard_exact
#print axioms CanonicalResidual.ProjectionWidth.ProductZone.run_exact
#print axioms CanonicalResidual.ProjectionWidth.ProductZone.recognize_exact
#print axioms CanonicalResidual.ProjectionWidth.ProductZone.recognize_total
#print axioms CanonicalResidual.ProjectionWidth.ProductZone.summarize_exact
