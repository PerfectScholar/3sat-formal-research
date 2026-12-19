import DirectedCoverNative

/-! The cost of discovering a proposed translation period in a succinct
    relation, even when the CNF has a known satisfying assignment. -/

namespace AffinePeriodHardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def guard (f : CNF Nat) : CNF Nat :=
  f.map (fun c => (0, false) :: Clause.relabel Nat.succ c)

def core (f : CNF Nat) : CNF Nat := (toThreeSAT (guard f)).relabel Nat.succ

def query (f : CNF Nat) : CNF Nat :=
  core f ++ [[(1, false), (0, true)]]

def flip (a : Nat → Bool) : Nat → Bool
  | 0 => !a 0
  | n + 1 => a (n + 1)

def HasPeriod (f : CNF Nat) : Prop := ∀ a : Nat → Bool, f.eval (flip a) = f.eval a

private theorem guard_eval (f : CNF Nat) (a : Nat → Bool) :
    (guard f).eval a = true ↔ a 0 = false ∨ f.eval (a ∘ Nat.succ) = true := by
  rw [guard, CNF.eval_map_eq_true_iff, CNF.eval_eq_true_iff (a ∘ Nat.succ) f]
  cases h : a 0 <;> simp [Clause.eval_relabel, h]

private theorem core_flip (f : CNF Nat) (a : Nat → Bool) :
    (core f).eval (flip a) = (core f).eval a := by
  rw [core, CNF.eval_relabel, CNF.eval_relabel]
  rfl

private theorem query_eval (f : CNF Nat) (a : Nat → Bool) :
    (query f).eval a = true ↔ (core f).eval a = true ∧ (a 1 = false ∨ a 0 = true) := by
  simp [query]

private def prepend (b : Bool) (a : Nat → Bool) : Nat → Bool
  | 0 => b
  | n + 1 => a n

private theorem core_projects (f : CNF Nat) (a : Nat → Bool) (good : (core f).eval a = true) :
    (guard f).eval (fun k => a (2 * k + 1)) = true := by
  rw [core, CNF.eval_relabel, toThreeSAT, CNF.eval_relabel] at good
  exact CNF.eval_comp_inl_of_eval_to3CNF good

private theorem core_lifts (f : CNF Nat) (a : Nat → Bool)
    (good : (guard f).eval a = true) (z : Bool) :
    ∃ b : Nat → Bool, (core f).eval b = true ∧ b 1 = a 0 ∧ b 0 = z := by
  let extended := (guard f).to3CNFAssignment a
  let middle := Function.extend splitVarToNat extended (fun _ => false)
  let b := prepend z middle
  have values : middle ∘ splitVarToNat = extended :=
    Function.extend_comp splitVarToNat_injective _ _
  refine ⟨b, ?_, ?_, rfl⟩
  · rw [core, CNF.eval_relabel, toThreeSAT, CNF.eval_relabel]
    change (guard f).to3CNF.eval (middle ∘ splitVarToNat) = true
    rw [values]
    exact CNF.eval_to3CNF_to3CNFAssignment good
  · exact congrFun values (.inl 0)

theorem period_iff_unsat (f : CNF Nat) : HasPeriod (query f) ↔ ¬ f.Satisfiable := by
  constructor
  · rintro period ⟨a, model⟩
    let source := prepend true a
    have existsModel : (guard f).eval source = true := (guard_eval f source).mpr (Or.inr model)
    obtain ⟨b, retained, guardOn, zOn⟩ := core_lifts f source existsModel true
    have accepted := (query_eval f b).mpr ⟨retained, Or.inr zOn⟩
    have flipped : (query f).eval (flip b) = true := (period b).trans accepted
    have impossible := ((query_eval f (flip b)).mp flipped).2
    change b 1 = false ∨ (!b 0) = true at impossible
    change b 1 = true at guardOn
    simp [guardOn, zOn] at impossible
  · intro unsat a
    have disabled : (core f).eval a = true → a 1 = false := by
      intro good
      rcases (guard_eval f _).mp (core_projects f a good) with inactive | model
      · exact inactive
      · exact False.elim (unsat ⟨_, model⟩)
    have sameTrue : (query f).eval (flip a) = true ↔ (query f).eval a = true := by
      rw [query_eval, query_eval, core_flip]
      constructor
      · rintro ⟨good, _⟩
        exact ⟨good, Or.inl (disabled good)⟩
      · rintro ⟨good, _⟩
        exact ⟨good, Or.inl (disabled good)⟩
    cases lhs : (query f).eval (flip a) <;> cases rhs : (query f).eval a <;> simp_all

theorem query_sat (f : CNF Nat) : (query f).Satisfiable := by
  let source : Nat → Bool := fun _ => false
  have accepted : (guard f).eval source = true := (guard_eval f _).mpr (Or.inl rfl)
  obtain ⟨a, good, disabled, _⟩ := core_lifts f source accepted false
  exact ⟨a, (query_eval f a).mpr ⟨good, Or.inl disabled⟩⟩

/-- The always satisfiable query encodes the source in the positive guard branch. -/
theorem query_guard_true_iff (f : CNF Nat) :
    (∃ a : Nat → Bool, (query f).eval a = true ∧ a 1 = true) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a, model, activated⟩
    have accepted := (query_eval f a).mp model
    rcases (guard_eval f _).mp (core_projects f a accepted.1) with inactive | sat
    · have disabled : a 1 = false := inactive
      simp [activated] at disabled
    · exact ⟨_, sat⟩
  · rintro ⟨a, sat⟩
    let source := prepend true a
    have accepted : (guard f).eval source = true := (guard_eval f source).mpr (Or.inr sat)
    obtain ⟨b, retained, guardOn, zOn⟩ := core_lifts f source accepted true
    exact ⟨b, (query_eval f b).mpr ⟨retained, Or.inr zOn⟩, guardOn⟩

theorem query_width (f : CNF Nat) : ResidualThresholdCNF.WidthThree (query f) := by
  intro c member
  rcases List.mem_append.mp member with left | right
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp left
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    simpa [Clause.relabel] using CNF.length_le_three_of_mem_to3CNF he
  · obtain rfl := List.mem_singleton.mp right
    simp

theorem query_polynomial : ComputableInPolyTime query encCNF encCNF := by
  have successor : ComputableInPolyTime Nat.succ encNat encNat := by
    change ComputableInPolyTime (fun n : Nat => n + 1) encNat encNat
    fun_prop
  have guarded : ComputableInPolyTime guard encCNF encCNF := by
    let encLit := encPair encNat encBool
    let encInputClause := encClause encNat
    have addGuard :
        ComputableInPolyTime (fun c : Clause Nat => (0, false) :: c) encInputClause encInputClause :=
      ComputableInPolyTime.cons' (ComputableInPolyTime.const (0, false) (encOut := encLit))
        (ComputableInPolyTime.id' (encIn := encInputClause))
    exact ComputableInPolyTime.map (addGuard.comp (Clause.computableInPolyTime_relabel successor))
  have corePoly : ComputableInPolyTime core encCNF encCNF :=
    (CNF.computableInPolyTime_relabel successor).comp (computableInPolyTime_toThreeSAT.comp guarded)
  exact ComputableInPolyTime.listAppend' corePoly (ComputableInPolyTime.const [[(1, false), (0, true)]])

def language : Set (CNF Nat) := {f | HasPeriod f}

theorem period_coNP_hard : coNPHard encCNF language := by
  have reduction : PolyTimeReducible encCNF encCNF UNSAT language :=
    ⟨query, query_polynomial, fun f => mem_UNSAT.trans (period_iff_unsat f).symm⟩
  exact CookLevin.UNSAT_coNPComplete.2.trans reduction

end AffinePeriodHardness

#print axioms AffinePeriodHardness.period_iff_unsat
#print axioms AffinePeriodHardness.query_sat
#print axioms AffinePeriodHardness.query_width
#print axioms AffinePeriodHardness.query_polynomial
#print axioms AffinePeriodHardness.period_coNP_hard
