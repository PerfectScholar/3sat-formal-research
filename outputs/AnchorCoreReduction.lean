import GuardedCoreGadget

/-! Search bounded local cuts using pairs of co-occurring variable names. -/
namespace AnchorCoreReduction

open Cslib.Logic.PL GuardedCoreProjection SupportBlindRecovery LocalWitnessRepair

variable {V : Type} [DecidableEq V]

def hit (p : V × V) (c : Clause V) : Bool := touches p.1 c || touches p.2 c

def core (f : CNF V) (p : V × V) : CNF V := f.filter (hit p)

def outside (f : CNF V) (p : V × V) : CNF V := f.filter fun c => !hit p c

omit [DecidableEq V] in
def rowPairs (c : Clause V) : List (V × V) :=
  c.flatMap fun l => c.map fun r => (l.1, r.1)

omit [DecidableEq V] in
def pairs (f : CNF V) : List (V × V) := f.flatMap rowPairs

omit [DecidableEq V] in
theorem pair_mem {f : CNF V} {c : Clause V} (hc : c ∈ f) {l r : Literal V}
    (hl : l ∈ c) (hr : r ∈ c) : (l.1, r.1) ∈ pairs f :=
  List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨r, hr, rfl⟩⟩⟩

omit [DecidableEq V] in
private theorem rowPairs_length (c : Clause V) : (rowPairs c).length = c.length * c.length := by
  have fixed (front : Clause V) :
      (front.flatMap fun l => c.map fun r => (l.1, r.1)).length = front.length * c.length := by
    induction front with
    | nil => simp
    | cons l rest ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  exact fixed c

omit [DecidableEq V] in
theorem pairs_bound (f : CNF V) (width : ∀ c ∈ f, c.length ≤ 3) :
    (pairs f).length ≤ 9 * f.length := by
  induction f with
  | nil => simp [pairs]
  | cons c rest ih =>
    have cBound : c.length * c.length ≤ 9 :=
      Nat.mul_le_mul (width c (by simp)) (width c (by simp))
    have tailBound := ih fun d hd => width d (List.mem_cons_of_mem _ hd)
    simp only [pairs, List.flatMap_cons, List.length_append, rowPairs_length, List.length_cons] at *
    omega

theorem parts_eval (f : CNF V) (p : V × V) (a : V → Bool) :
    (core f p ++ outside f p).eval a = f.eval a := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro all c hc
    apply all c
    rw [List.mem_append]
    cases test : hit p c with
    | true => exact Or.inl (List.mem_filter.mpr ⟨hc, test⟩)
    | false => exact Or.inr (List.mem_filter.mpr ⟨hc, by simp [test]⟩)
  · intro all c hc
    rcases List.mem_append.mp hc with left | right
    · exact all c (List.mem_filter.mp left).1
    · exact all c (List.mem_filter.mp right).1

theorem parts_size (f : CNF V) (p : V × V) :
    (core f p).length + (outside f p).length = f.length := by
  simpa [core, outside, List.countP_eq_length_filter] using
    (List.length_eq_countP_add_countP (l := f) (hit p)).symm

def tryPair (limit : Nat) (f : CNF V) (p : V × V) : Option (CNF V) :=
  match proposal limit (core f p) (outside f p) with
  | some out => if out.length < f.length then some out else none
  | none => none

theorem tryPair_accepted {limit : Nat} {f : CNF V} {p : V × V} {out : CNF V}
    (accepted : tryPair limit f p = some out) :
      proposal limit (core f p) (outside f p) = some out ∧ out.length < f.length := by
  unfold tryPair at accepted
  split at accepted
  · rename_i result resultEq
    split at accepted
    · obtain rfl := Option.some.inj accepted
      exact ⟨resultEq, by assumption⟩
    · contradiction
  · contradiction

def step (limit : Nat) (f : CNF V) : CNF V :=
  ((pairs f).findSome? (tryPair limit f)).getD f

theorem step_sat (limit : Nat) (f : CNF V) : (step limit f).Satisfiable ↔ f.Satisfiable := by
  unfold step
  cases selected : (pairs f).findSome? (tryPair limit f) with
  | none => rfl
  | some out =>
    obtain ⟨p, _, accepted⟩ := List.exists_of_findSome?_eq_some selected
    change out.Satisfiable ↔ f.Satisfiable
    rw [proposal_sat limit _ _ _ (tryPair_accepted accepted).1]
    simp only [CNF.Satisfiable, parts_eval]

theorem step_progress (limit : Nat) (f : CNF V) :
    (step limit f).length < f.length ∨ step limit f = f := by
  unfold step
  cases selected : (pairs f).findSome? (tryPair limit f) with
  | none => exact Or.inr rfl
  | some out =>
    obtain ⟨p, _, accepted⟩ := List.exists_of_findSome?_eq_some selected
    exact Or.inl (tryPair_accepted accepted).2

theorem step_width (limit bound : Nat) (f : CNF V) (input : ∀ c ∈ f, c.length ≤ bound) :
    ∀ c ∈ step limit f, c.length ≤ bound := by
  unfold step
  cases selected : (pairs f).findSome? (tryPair limit f) with
  | none => exact input
  | some out =>
    obtain ⟨p, _, accepted⟩ := List.exists_of_findSome?_eq_some selected
    exact proposal_width limit bound _ _ out (fun c hc => input c (List.mem_filter.mp hc).1)
      (tryPair_accepted accepted).1

theorem step_shorter_of_candidate {f : CNF V} {limit : Nat} {p : V × V} (present : p ∈ pairs f)
    {out : CNF V} (valid : proposal limit (core f p) (outside f p) = some out)
    (smaller : out.length < f.length) : (step limit f).length < f.length := by
  have eligible : tryPair limit f p = some out := by simp [tryPair, valid, smaller]
  rcases step_progress limit f with progresses | noProgress
  · exact progresses
  · unfold step at noProgress
    cases first : (pairs f).findSome? (tryPair limit f) with
    | none =>
      have missing := List.findSome?_eq_none_iff.mp first p present
      simp [eligible] at missing
    | some chosen =>
      obtain ⟨other, _, accepted⟩ := List.exists_of_findSome?_eq_some first
      have drop := (tryPair_accepted accepted).2
      simp only [first, Option.getD_some] at noProgress
      simp [noProgress] at drop

def pairBudget (limit : Nat) (f : CNF V) (p : V × V) : Nat :=
  if (core f p).vars.dedup.length ≤ limit then
    (samples (interface (core f p) (outside f p))).length * (modelTable (core f p)).length
  else 0

theorem pairBudget_le (limit : Nat) (f : CNF V) (p : V × V) : pairBudget limit f p ≤ 4 ^ limit := by
  unfold pairBudget
  split
  · exact rectangle_pair_budget _ _ _ (by assumption)
  · exact Nat.zero_le _

private theorem bounded_sum {A : Type} (xs : List A) (w : A → Nat) (cap : Nat)
    (bound : ∀ x, w x ≤ cap) : (xs.map w).sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (bound x) ih).trans (by rw [Nat.add_comm])

theorem batchBudget_le (limit : Nat) (f : CNF V) (width : ∀ c ∈ f, c.length ≤ 3) :
    ((pairs f).map (pairBudget limit f)).sum ≤ 9 * f.length * 4 ^ limit :=
  (bounded_sum _ _ _ (pairBudget_le limit f)).trans
    (Nat.mul_le_mul_right _ (pairs_bound f width))

theorem iterate_fixed (limit fuel : Nat) (f : CNF V) (enough : f.length ≤ fuel) :
    step limit ((step limit)^[fuel] f) = (step limit)^[fuel] f := by
  induction fuel generalizing f with
  | zero =>
    rcases step_progress limit f with shorter | stays
    · omega
    · exact stays
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    rcases step_progress limit f with shorter | stays
    · exact ih (step limit f) (by omega)
    · rw [stays, Function.iterate_fixed stays fuel]
      exact stays

theorem iterate_sat (limit fuel : Nat) (f : CNF V) :
    ((step limit)^[fuel] f).Satisfiable ↔ f.Satisfiable := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply']
    exact (step_sat limit _).trans ih

/-- The batch sums charge the full scan even when an earlier pair was accepted. -/
def accumulatedBudget (limit : Nat) : Nat → CNF V → Nat
  | 0, _ => 0
  | fuel + 1, f => ((pairs f).map (pairBudget limit f)).sum +
    if (step limit f).length < f.length then accumulatedBudget limit fuel (step limit f) else 0

private theorem accumulatedBudget_le_of_length (limit fuel initial : Nat) (f : CNF V)
    (width : ∀ c ∈ f, c.length ≤ 3) (initialBound : f.length ≤ initial) :
    accumulatedBudget limit fuel f ≤ (f.length + 1) * (9 * initial * 4 ^ limit) := by
  let cap := 9 * initial * 4 ^ limit
  induction fuel generalizing f with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    have here : ((pairs f).map (pairBudget limit f)).sum ≤ cap :=
      (batchBudget_le limit f width).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 initialBound))
    unfold accumulatedBudget
    split
    · rename_i strict
      have rest := ih (step limit f) (step_width limit 3 f width) (by omega)
      have fits : ((step limit f).length + 1) * cap ≤ f.length * cap :=
        Nat.mul_le_mul_right _ (by omega)
      calc
        _ ≤ cap + f.length * cap := Nat.add_le_add here (rest.trans fits)
        _ = (f.length + 1) * cap := by ring
    · simpa only [Nat.add_zero] using here.trans
        (Nat.le_mul_of_pos_left cap (show 0 < f.length + 1 by omega))

theorem accumulatedBudget_le (limit fuel : Nat) (f : CNF V) (width : ∀ c ∈ f, c.length ≤ 3) :
    accumulatedBudget limit fuel f ≤ (f.length + 1) * (9 * f.length * 4 ^ limit) :=
  accumulatedBudget_le_of_length limit fuel f.length f width le_rfl

end AnchorCoreReduction

#print axioms AnchorCoreReduction.step_sat
#print axioms AnchorCoreReduction.step_shorter_of_candidate
#print axioms AnchorCoreReduction.batchBudget_le
#print axioms AnchorCoreReduction.iterate_fixed
#print axioms AnchorCoreReduction.accumulatedBudget_le
