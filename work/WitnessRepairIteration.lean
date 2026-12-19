import LocalWitnessRepair

/-! Iterating certified overwrites strictly reduces the set of occurring variables. -/
namespace WitnessRepairIteration

open Cslib.Logic.PL Finset LocalWitnessRepair

variable {V : Type} [DecidableEq V]

def active (f : CNF V) : Finset V := (scope f []).toFinset

private theorem active_spec {f : CNF V} {v : V} :
    v ∈ active f ↔ ∃ c ∈ f, ∃ l ∈ c, l.1 = v := by
  simp [active, scope]

theorem restrict_active_subset (f : CNF V) (x : V) (b : Bool) :
    active (restrict f x b) ⊆ (active f).erase x := by
  intro v member
  obtain ⟨c, reduced, l, occurs, rfl⟩ := active_spec.mp member
  have diff := absent_after_restrict f x b c reduced l occurs
  obtain ⟨old, original, image⟩ := List.mem_filterMap.mp reduced
  unfold restrictClause at image
  split at image
  · contradiction
  · obtain rfl := Option.some.inj image
    exact mem_erase.mpr ⟨diff, active_spec.mpr ⟨old, original, l, (List.mem_filter.mp occurs).1, rfl⟩⟩

theorem restrict_active_decreases (f : CNF V) (x : V) (b : Bool) (member : x ∈ active f) :
    (active (restrict f x b)).card < (active f).card := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨(restrict_active_subset f x b).trans (erase_subset _ _), ?_⟩
  intro equal
  apply notMem_erase x (active f)
  apply restrict_active_subset f x b
  rwa [equal]

private def choices (f : CNF V) : List (V × Bool) :=
  (scope f []).flatMap fun v => [(v, false), (v, true)]

private theorem choices_spec (f : CNF V) (p : V × Bool) :
    p ∈ choices f ↔ p.1 ∈ active f := by
  constructor
  · intro present
    obtain ⟨v, member, pos⟩ := List.mem_flatMap.mp present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pos
    rcases pos with rfl | rfl <;> exact List.mem_toFinset.mpr member
  · rintro present
    rcases p with ⟨v, b⟩
    refine List.mem_flatMap.mpr ⟨v, List.mem_toFinset.mp present, ?_⟩
    cases b <;> simp

def pick (r : Nat) (f : CNF V) : Option (V × Bool) :=
  (choices f).find? fun p => discover f p.1 p.2 r

theorem pick_some (r : Nat) (f : CNF V) (p : V × Bool) (found : pick r f = some p) :
    p.1 ∈ active f ∧ discover f p.1 p.2 r = true := by
  change (choices f).find? (fun p => discover f p.1 p.2 r) = some p at found
  exact ⟨(choices_spec f p).mp (List.mem_of_find?_eq_some found),
    List.find?_some (p := fun p : V × Bool => discover f p.1 p.2 r) found⟩

theorem pick_none (r : Nat) (f : CNF V) :
    pick r f = none ↔ ∀ v ∈ active f, ∀ b, discover f v b r = false := by
  rw [pick, List.find?_eq_none]
  constructor
  · intro h v member b
    have failed := h (v, b) ((choices_spec f (v, b)).mpr member)
    cases eq : discover f v b r
    · rfl
    · exact (failed eq).elim
  · intro h p member
    rw [h p.1 ((choices_spec _ _).mp member) p.2]
    decide

def iterate (r : Nat) : Nat → CNF V → CNF V × List (V × Bool)
  | 0, f => (f, [])
  | fuel + 1, f =>
    match pick r f with
    | none => (f, [])
    | some (x, b) =>
      let result := iterate r fuel (restrict f x b)
      (result.1, (x, b) :: result.2)

def lift (a : V → Bool) : List (V × Bool) → V → Bool
  | [] => a
  | (x, b) :: tail => overwrite (lift a tail) x b

theorem iterate_lift (r fuel : Nat) (f : CNF V) (a : V → Bool) :
    (iterate r fuel f).1.eval a = f.eval (lift a (iterate r fuel f).2) := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    cases h : pick r f with
    | none => simp [iterate, h, lift]
    | some pair =>
      rcases pair with ⟨x, b⟩
      simp only [iterate, h, lift]
      rw [ih, restrict_eval]

theorem iterate_sat (r fuel : Nat) (f : CNF V) :
    (iterate r fuel f).1.Satisfiable ↔ f.Satisfiable := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    cases h : pick r f with
    | none => simp [iterate, h]
    | some pair =>
      rcases pair with ⟨x, b⟩
      simp only [iterate, h]
      exact (ih _).trans (restrict_sat f x b (discover_safe f x b r (pick_some r f (x, b) h).2))

theorem iterate_closed (r fuel : Nat) (f : CNF V) (enough : (active f).card ≤ fuel) :
    pick r (iterate r fuel f).1 = none := by
  induction fuel generalizing f with
  | zero =>
    apply (pick_none r f).mpr
    have empty := card_eq_zero.mp (Nat.le_zero.mp enough)
    simp [empty]
  | succ fuel ih =>
    cases h : pick r f with
    | none => simp [iterate, h]
    | some pair =>
      rcases pair with ⟨x, b⟩
      have decreases := restrict_active_decreases f x b (pick_some r f (x, b) h).1
      simp only [iterate, h]
      exact ih _ (by omega)

def equality : CNF Bool :=
  [[(false, false), (true, true)], [(false, true), (true, false)]]

private theorem equality_eval (a : Bool → Bool) :
    equality.eval a = true ↔ a false = a true := by
  cases l : a false <;> cases r : a true <;> simp [equality, l, r]

theorem equality_satisfiable : equality.Satisfiable :=
  ⟨fun _ => true, (equality_eval _).mpr rfl⟩

theorem equality_closed (r : Nat) : pick r equality = none := by
  apply (pick_none _ _).mpr
  intro v _ b
  cases found : discover equality v b r
  · rfl
  · have preserved := discover_safe equality v b r found
    let input : Bool → Bool := fun _ => !b
    have holds : equality.eval input = true := (equality_eval _).mpr rfl
    have failure := (equality_eval _).mp (preserved input holds)
    cases v <;> cases b <;> simp [overwrite, input] at failure

theorem equality_joint_repair (a : Bool → Bool) :
    equality.eval (lift a [(false, true), (true, true)]) = true := by
  exact (equality_eval _).mpr rfl

end WitnessRepairIteration

#print axioms WitnessRepairIteration.restrict_active_decreases
#print axioms WitnessRepairIteration.iterate_lift
#print axioms WitnessRepairIteration.iterate_sat
#print axioms WitnessRepairIteration.iterate_closed
#print axioms WitnessRepairIteration.equality_closed
#print axioms WitnessRepairIteration.equality_joint_repair
