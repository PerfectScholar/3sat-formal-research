import ResidualScopeGuardMatchingQuotientNative

/-! Lift one shared binary quotient model to an anchor cover, then decide the source CNF. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient

open Cslib.Logic.PL Cslib.Complexity

def planFormula (f : CNF Nat) : Option Board :=
  plan (GuardAnchorSelector.fromFormula f,GuardAnchorSelector.obligations f)

def modelBit (m : Clause Nat) (v : Nat) : Bool := m.contains (v,true)

def useModel (f q : CNF Nat) (a : Aliases) (m : Clause Nat) : Option Bool :=
  if q.eval (modelBit m) then
    GuardAnchorPolarity.solve (f,GuardAnchorSelector.selected f.distinctVars (expand a (modelBit m)))
  else none

def runQuotient (f q : CNF Nat) (a : Aliases) : Option Bool :=
  if q.all GuardFactor.short then useModel f q a (TwoSAT.chosenLiterals q) else none

def finishOriginal (f : CNF Nat) (p : Board) : Option Bool :=
  runQuotient f (compile p) (aliases p.1)

def decideOriginal (f : CNF Nat) : Option Bool := (planFormula f).bind (finishOriginal f)

theorem expand_selector {f : CNF Nat} {p : Board} (made : planFormula f = some p)
    {a : Nat → Bool} (model : (compile p).eval a = true) :
    (GuardAnchorSelector.compile f).eval (expand (aliases p.1) a) = true := by
  have check := plan_exact made
  have exclusions := expand_excludes check.1 a
  have coverage := (compile_eval p a).mp model
  have rows := (CNF.eval_map_eq_true_iff _ _ _).mpr coverage
  have source : (source p).eval (expand (aliases p.1) a) = true := by
    rw [source,GuardAnchorSelector.query,CNF.eval_append,exclusions,rows]
    rfl
  rw [check.2] at source
  exact source

theorem selected_ready {f : CNF Nat} {a : Nat → Bool} (width : ∀ r ∈ f, r.length ≤ 3)
    (passes : (GuardAnchorSelector.compile f).eval a = true) :
    (GuardAnchorPolarity.solve (f,GuardAnchorSelector.selected f.distinctVars a)).isSome = true := by
  have requirements := (GuardAnchorSelector.compile_exact f a).mp passes
  refine (GuardAnchorPolarity.solve_ready _).mpr ⟨?_,requirements.1⟩
  apply List.all_eq_true.mpr
  intro r hr
  by_cases short : r.length ≤ 2
  · simp [GuardFactor.short,short]
  · obtain ⟨l,live,yes⟩ := requirements.2 r hr (Nat.lt_of_not_ge short)
    have slot := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,live⟩)
    have picked := List.mem_filter.mpr ⟨slot,yes⟩
    simp only [GuardFactor.short,short,decide_false,Bool.false_or,width r hr,decide_true,
      Bool.true_and,GuardAnchorPolarity.signed_names]
    exact List.any_eq_true.mpr ⟨l,live,List.contains_iff_mem.mpr picked⟩

theorem decideOriginal_exact {f : CNF Nat} {b : Bool} (got : decideOriginal f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨p,_,answer⟩ := Option.bind_eq_some_iff.mp got
  unfold finishOriginal runQuotient at answer
  split at answer
  · unfold useModel at answer
    split at answer
    · exact GuardAnchorPolarity.solve_exact answer
    · contradiction
  · contradiction

theorem finishOriginal_ready {f : CNF Nat} {p : Board} (width : ∀ r ∈ f, r.length ≤ 3)
    (made : planFormula f = some p) : (finishOriginal f p).isSome = true ↔
    (∀ r ∈ compile p, r.length ≤ 2) ∧ (compile p).Satisfiable := by
  unfold finishOriginal runQuotient
  have short : (compile p).all GuardFactor.short = true ↔ ∀ r ∈ compile p, r.length ≤ 2 := by
    simp [GuardFactor.short,List.all_eq_true]
  constructor
  · intro ready
    split at ready
    · rename_i checked
      unfold useModel at ready
      split at ready
      · rename_i evaluated
        exact ⟨short.mp checked,_,evaluated⟩
      · contradiction
    · contradiction
  · rintro ⟨binary,sat⟩
    have eval : (compile p).eval (modelBit (TwoSAT.chosenLiterals (compile p))) = true :=
      TwoSAT.eval_assignment_of_satisfiable binary sat
    rw [ite_eq_left (short.mpr binary),useModel,ite_eq_left eval]
    exact selected_ready width (expand_selector made eval)

theorem decideOriginal_ready {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    (decideOriginal f).isSome = true ↔
    ∃ p, planFormula f = some p ∧ (∀ r ∈ compile p, r.length ≤ 2) ∧ (compile p).Satisfiable := by
  cases made : planFormula f with
  | none => simp [decideOriginal,made]
  | some p => simpa [decideOriginal,made] using finishOriginal_ready width made

end CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient
