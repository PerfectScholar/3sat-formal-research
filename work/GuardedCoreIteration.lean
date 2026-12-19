import GuardedCoreProjection

/-! Apply the exact interface check to any proposed core, and charge accepted steps. -/
namespace GuardedCoreProjection

open Cslib.Logic.PL SupportBlindRecovery LocalWitnessRepair

variable {V : Type} [DecidableEq V]

def remainder (f : CNF V) : CNF V := f.filter fun c => !active f c

theorem split_eval (f : CNF V) (a : V → Bool) :
    (findPins f ++ remainder f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro all c hc
    apply all c
    rw [List.mem_append]
    cases test : active f c with
    | true => exact Or.inl (List.mem_filter.mpr ⟨hc, test⟩)
    | false => exact Or.inr (List.mem_filter.mpr ⟨hc, by simp [test]⟩)
  · intro all c hc
    rcases List.mem_append.mp hc with core | rest
    · exact all c (List.mem_filter.mp core).1
    · exact all c (List.mem_filter.mp rest).1

theorem split_size (f : CNF V) : (findPins f).length + (remainder f).length = f.length := by
  simpa [findPins, remainder, List.countP_eq_length_filter] using
    (List.length_eq_countP_add_countP (l := f) (active f)).symm

theorem findPins_subset_append (f extra : CNF V) :
    findPins f ⊆ findPins (f ++ extra) := by
  intro c selected
  obtain ⟨present, checked⟩ := List.mem_filter.mp selected
  refine List.mem_filter.mpr ⟨List.mem_append_left _ present, List.all_eq_true.mpr fun l hl => ?_⟩
  have degreeLe : degree f l.1 ≤ degree (f ++ extra) l.1 := by
    simp [degree, List.filter_append]
  have stays : 4 ≤ degree f l.1 := of_decide_eq_true (List.all_eq_true.mp checked l hl)
  exact decide_eq_true (stays.trans degreeLe)

/-- A proposal may fail without changing the formula. The bound is on distinct core variables. -/
def proposal (limit : Nat) (g h : CNF V) : Option (CNF V) :=
  if g.vars.dedup.length ≤ limit then
    let table := modelTable g
    if table.isEmpty then some [[]]
    else
      let names := interface g h
      if rectangular table names then some (h.restrictBy (assignments table names))
      else none
  else none

theorem proposal_sat (limit : Nat) (g h out : CNF V) (passed : proposal limit g h = some out) :
    out.Satisfiable ↔ (g ++ h).Satisfiable := by
  unfold proposal at passed
  split at passed
  · dsimp only at passed
    split at passed
    · rename_i empty
      have gUnsat := (table_empty_iff g).mp (List.isEmpty_iff.mp empty)
      have fullUnsat : ¬ (g ++ h).Satisfiable := by
        rintro ⟨a, entire⟩
        have both : g.eval a = true ∧ h.eval a = true := by
          simpa only [CNF.eval_append, Bool.and_eq_true] using entire
        exact gUnsat ⟨a, both.1⟩
      obtain rfl := Option.some.inj passed
      have emptyClause : ¬ CNF.Satisfiable ([[]] : CNF V) := by simp [CNF.Satisfiable]
      exact iff_of_false emptyClause fullUnsat
    · split at passed
      · rename_i checked
        obtain rfl := Option.some.inj passed
        exact drop_core g h checked
      · contradiction
  · contradiction

theorem proposal_width (limit bound : Nat) (g h out : CNF V)
    (hwidth : ∀ c ∈ h, c.length ≤ bound)
    (passed : proposal limit g h = some out) :
    ∀ c ∈ out, c.length ≤ bound := by
  unfold proposal at passed
  split at passed
  · dsimp only at passed
    split at passed
    · obtain rfl := Option.some.inj passed
      simp
    · split at passed
      · obtain rfl := Option.some.inj passed
        exact CNF.length_le_of_mem_restrictBy hwidth
      · contradiction
  · contradiction

def attempt (limit : Nat) (f : CNF V) : CNF V :=
  (proposal limit (findPins f) (remainder f)).getD f

theorem attempt_sat (limit : Nat) (f : CNF V) :
    (attempt limit f).Satisfiable ↔ f.Satisfiable := by
  unfold attempt
  cases result : proposal limit (findPins f) (remainder f) with
  | none => rfl
  | some out =>
    change out.Satisfiable ↔ f.Satisfiable
    rw [proposal_sat limit _ _ _ result]
    simp only [CNF.Satisfiable, split_eval]

/-- Accept only a strict decrease so the same bound can pay for all recursive rounds. -/
def step (limit : Nat) (f : CNF V) : CNF V :=
  let out := attempt limit f
  if out.length < f.length then out else f

theorem step_sat (limit : Nat) (f : CNF V) :
    (step limit f).Satisfiable ↔ f.Satisfiable := by
  unfold step
  dsimp only
  split
  · exact attempt_sat _ _
  · rfl

theorem step_progress (limit : Nat) (f : CNF V) :
    (step limit f).length < f.length ∨ step limit f = f := by
  unfold step
  dsimp only
  split
  · exact Or.inl (by assumption)
  · exact Or.inr rfl

def iterate (limit : Nat) : Nat → CNF V → CNF V × Nat
  | 0, f => (f, 0)
  | fuel + 1, f =>
    let next := step limit f
    if next.length < f.length then
      let rest := iterate limit fuel next
      (rest.1, rest.2 + 1)
    else (f, 0)

theorem iterate_sat (limit fuel : Nat) (f : CNF V) :
    (iterate limit fuel f).1.Satisfiable ↔ f.Satisfiable := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    unfold iterate
    dsimp only
    split
    · exact (ih _).trans (step_sat limit f)
    · rfl

theorem iterate_budget (limit fuel : Nat) (f : CNF V) :
    (iterate limit fuel f).2 + (iterate limit fuel f).1.length ≤ f.length := by
  induction fuel generalizing f with
  | zero => simp [iterate]
  | succ fuel ih =>
    unfold iterate
    dsimp only
    split
    · rename_i smaller
      have bound := ih (step limit f)
      simp only
      omega
    · simp

theorem iterate_fixed (limit fuel : Nat) (f : CNF V) (enough : f.length ≤ fuel) :
    step limit (iterate limit fuel f).1 = (iterate limit fuel f).1 := by
  induction fuel generalizing f with
  | zero =>
    rcases step_progress limit f with smaller | stops
    · omega
    · exact stops
  | succ fuel ih =>
    unfold iterate
    dsimp only
    split
    · rename_i smaller
      exact ih (step limit f) (by omega)
    · rename_i notSmaller
      exact (step_progress limit f).resolve_left notSmaller

theorem rectangle_pair_budget (g h : CNF V) (limit : Nat) (within : g.vars.dedup.length ≤ limit) :
    (samples (interface g h)).length * (modelTable g).length ≤ 4 ^ limit := by
  have shared : (interface g h).length ≤ limit :=
    (List.length_filter_le _ _).trans within
  rw [samples_length, show (4 : Nat) = 2 * 2 by rfl, Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) shared)
    ((modelTable_bound g).trans (Nat.pow_le_pow_right (by decide) within))

/-- Count candidate pairs, charging zero when the scope cap skips enumeration. -/
def stepPairBudget (limit : Nat) (f : CNF V) : Nat :=
  let g := findPins f
  if g.vars.dedup.length ≤ limit then
    (samples (interface g (remainder f))).length * (modelTable g).length
  else 0

theorem stepPairBudget_le (limit : Nat) (f : CNF V) : stepPairBudget limit f ≤ 4 ^ limit := by
  unfold stepPairBudget
  dsimp only
  split
  · exact rectangle_pair_budget _ _ _ (by assumption)
  · exact Nat.zero_le _

def totalPairBudget (limit : Nat) : Nat → CNF V → Nat
  | 0, _ => 0
  | fuel + 1, f => stepPairBudget limit f +
    if (step limit f).length < f.length then totalPairBudget limit fuel (step limit f) else 0

theorem totalPairBudget_le (limit fuel : Nat) (f : CNF V) :
    totalPairBudget limit fuel f ≤ (f.length + 1) * 4 ^ limit := by
  induction fuel generalizing f with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    unfold totalPairBudget
    split
    · rename_i smaller
      have recurse := (ih (step limit f)).trans
        (Nat.mul_le_mul_right (4 ^ limit) (show (step limit f).length + 1 ≤ f.length by omega))
      calc
        _ ≤ 4 ^ limit + f.length * 4 ^ limit := Nat.add_le_add (stepPairBudget_le _ _) recurse
        _ = (f.length + 1) * 4 ^ limit := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    · simpa only [Nat.add_zero] using (stepPairBudget_le limit f).trans
        (Nat.le_mul_of_pos_left _ (show 0 < f.length + 1 by omega))

end GuardedCoreProjection

#print axioms GuardedCoreProjection.attempt_sat
#print axioms GuardedCoreProjection.iterate_sat
#print axioms GuardedCoreProjection.iterate_budget
#print axioms GuardedCoreProjection.iterate_fixed
#print axioms GuardedCoreProjection.rectangle_pair_budget
#print axioms GuardedCoreProjection.findPins_subset_append
#print axioms GuardedCoreProjection.totalPairBudget_le
