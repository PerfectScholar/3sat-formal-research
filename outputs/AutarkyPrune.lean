import AutarkyWidth

/-! Greatest-subset search for autarkies compatible with fixed polarities. -/
namespace AutarkyWidth

open Cslib.Logic.PL Finset

variable {V : Type} [DecidableEq V]

/-- Remove a candidate name if one of its incident clauses cannot be
    satisfied by any currently eligible name with the prescribed value. -/
def prune (f : CNF V) (value : V → Bool) (eligible : Finset V) : Finset V :=
  eligible.filter fun v => ∀ c ∈ f, (∃ l ∈ c, l.1 = v) →
    ∃ l ∈ c, l.1 ∈ eligible ∧ value l.1 = l.2

theorem prune_subset (f : CNF V) (value : V → Bool) (eligible : Finset V) :
    prune f value eligible ⊆ eligible := fun _ found => (Finset.mem_filter.mp found).1

theorem autarky_survives {f : CNF V} {value : V → Bool} {assigned eligible : Finset V}
    (safe : Autarky f assigned value) (subset : assigned ⊆ eligible) :
    assigned ⊆ prune f value eligible := by
  intro v picked
  apply Finset.mem_filter.mpr
  refine ⟨subset picked, fun c hc touch => ?_⟩
  obtain ⟨lit, present, rfl⟩ := touch
  obtain ⟨w, hw, hwAssigned, good⟩ := safe c hc ⟨lit, present, picked⟩
  exact ⟨w, hw, subset hwAssigned, good⟩

theorem prune_fixed_iff (f : CNF V) (value : V → Bool) (eligible : Finset V) :
    prune f value eligible = eligible ↔ Autarky f eligible value := by
  constructor
  · intro fixed c hc hit
    obtain ⟨lit, present, used⟩ := hit
    have kept : lit.1 ∈ prune f value eligible := fixed.symm ▸ used
    exact (Finset.mem_filter.mp kept).2 c hc ⟨lit, present, rfl⟩
  · intro safe
    exact Finset.Subset.antisymm (prune_subset f value eligible) (autarky_survives safe (fun _ h => h))

def pruneRounds (f : CNF V) (value : V → Bool) : Nat → Finset V → Finset V
  | 0, eligible => eligible
  | n + 1, eligible => pruneRounds f value n (prune f value eligible)

private theorem rounds_fixed {f : CNF V} {value : V → Bool} {eligible : Finset V}
    (fixed : prune f value eligible = eligible) (rounds : Nat) :
    pruneRounds f value rounds eligible = eligible := by
  induction rounds with
  | zero => rfl
  | succ _ ih => simp only [pruneRounds, fixed, ih]

theorem rounds_subset (f : CNF V) (value : V → Bool) (rounds : Nat) (eligible : Finset V) :
    pruneRounds f value rounds eligible ⊆ eligible := by
  induction rounds generalizing eligible with
  | zero => exact fun _ h => h
  | succ _ ih => exact (ih _).trans (prune_subset f value eligible)

theorem rounds_preserve {f : CNF V} {value : V → Bool} {assigned eligible : Finset V}
    (safe : Autarky f assigned value) (subset : assigned ⊆ eligible) (rounds : Nat) :
    assigned ⊆ pruneRounds f value rounds eligible := by
  induction rounds generalizing eligible with
  | zero => exact subset
  | succ _ ih => exact ih (autarky_survives safe subset)

theorem rounds_enough (f : CNF V) (value : V → Bool) (rounds : Nat) (eligible : Finset V)
    (enough : eligible.card ≤ rounds) : Autarky f (pruneRounds f value rounds eligible) value := by
  induction rounds generalizing eligible with
  | zero =>
    have empty : eligible = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [pruneRounds, empty, Autarky]
  | succ rounds ih =>
    by_cases fixed : prune f value eligible = eligible
    · rw [rounds_fixed fixed]
      exact (prune_fixed_iff f value eligible).mp fixed
    · have smaller := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨prune_subset f value eligible, fixed⟩)
      exact ih _ (by omega)

/-- At most one full pass per occurring name suffices. -/
def greatestAutarky (f : CNF V) (value : V → Bool) : Finset V :=
  let occurring := f.vars.toFinset
  pruneRounds f value occurring.card occurring

theorem greatest_sound (f : CNF V) (value : V → Bool) : Autarky f (greatestAutarky f value) value :=
  rounds_enough f value _ _ le_rfl

theorem greatest_contains {f : CNF V} {value : V → Bool} {assigned : Finset V}
    (safe : Autarky f assigned value) (subset : assigned ⊆ f.vars.toFinset) :
    assigned ⊆ greatestAutarky f value :=
  rounds_preserve safe subset _

theorem uniform_values_counterexample : ∃ f : CNF (Fin 3),
    (∀ c ∈ f, c.length = 3) ∧ greatestAutarky f (fun _ => true) = ∅ ∧
    greatestAutarky f (fun _ => false) = ∅ ∧ Autarky f univ (fun v => decide (v = 0)) := by
  refine ⟨[[(0, true), (1, true), (2, true)], [(0, false), (1, false), (2, false)]], ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · unfold Autarky
    decide

end AutarkyWidth

#print axioms AutarkyWidth.greatest_sound
#print axioms AutarkyWidth.greatest_contains
#print axioms AutarkyWidth.uniform_values_counterexample
