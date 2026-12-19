import ResidualColourTwoPortDiscovery

namespace CanonicalResidual.ColourApexFold.TwoPortProjection.Discovery

private theorem project_shape {cap : Nat} {p : Proposal} {t : Graph} (h : project cap p = some (some t)) :
    t.1.Sublist p.1.1 ∧ t.2.Sublist (PairQuotient.pool t.1) := by
  rw [project_eq] at h
  split at h
  · cases hs : phaseCheck cap (p,true) <;> cases hd : phaseCheck cap (p,false) <;> simp [rewrite,hs,hd] at h
    · subst t
      exact ⟨List.filter_sublist,PairQuotient.normalize_edges _⟩
    · subst t
      exact ⟨List.filter_sublist.trans List.filter_sublist,PairQuotient.normalize_edges _⟩
    · subst t
      exact ⟨List.filter_sublist,PairQuotient.normalize_edges _⟩
  · contradiction

def step (cap : Nat) (g : Graph) : Option Graph :=
  match locate cap g with
  | none => some g
  | some found => (project cap (g,found)).getD (some g)

private theorem project_applies {cap : Nat} {g : Graph} {r : Region} (hit : locate cap g = some r) :
    ∃ state,project cap (g,r) = some state := by
  rw [project_eq,ite_eq_left (locate_sound hit)]
  exact ⟨_,rfl⟩

theorem step_exact (cap : Nat) (g : Graph) : PairQuotient.Feasible (step cap g) ↔ Colourable g 3 := by
  cases hit : locate cap g with
  | none => simp [step,hit,PairQuotient.Feasible]
  | some r =>
    obtain ⟨state,used⟩ := project_applies hit
    simpa [step,hit,used] using project_exact used

theorem step_progress {cap : Nat} {g t : Graph} (h : step cap g = some t) :
    t = g ∨ (t.1.Sublist g.1 ∧ t.2.Sublist (PairQuotient.pool t.1) ∧ t.1.length < g.1.length) := by
  cases hit : locate cap g with
  | none =>
    exact .inl (by simpa [step,hit,eq_comm] using h)
  | some r =>
    obtain ⟨state,used⟩ := project_applies hit
    have eq : state = some t := by simpa [step,hit,used] using h
    subst state
    exact .inr ⟨(project_shape used).1,(project_shape used).2,project_strict used⟩

theorem step_fixed_iff (cap : Nat) (g : Graph) : step cap g = some g ↔ locate cap g = none := by
  cases h : locate cap g with
  | none => simp [step,h]
  | some r =>
    obtain ⟨state,used⟩ := project_applies h
    constructor
    · intro equal
      have eq : state = some g := by simpa [step,h,used] using equal
      subst state
      exact ((Nat.lt_irrefl _) (project_strict used)).elim
    · intro absent
      contradiction

def advance (cap : Nat) (state : Option Graph) : Option Graph := state.bind (step cap)

theorem advance_exact (cap : Nat) (s : Option Graph) :
    PairQuotient.Feasible (advance cap s) ↔ PairQuotient.Feasible s := by
  cases s with
  | none => rfl
  | some g => exact step_exact cap g

theorem advance_within {cap : Nat} {original : Graph} {s : Option Graph} (h : PairQuotient.Within original s) :
    PairQuotient.Within original (advance cap s) := by
  intro t used
  cases s with
  | none => contradiction
  | some g =>
    obtain ⟨v,e⟩ := h g rfl
    rcases step_progress (show step cap g = some t from used) with rfl | ⟨names,edges,_⟩
    · exact ⟨v,e⟩
    · have sub := names.trans v
      exact ⟨sub,edges.trans (PairQuotient.pool_sublist sub)⟩

theorem iterate_exact (cap n : Nat) (s : Option Graph) :
    PairQuotient.Feasible ((advance cap)^[n] s) ↔ PairQuotient.Feasible s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (advance_exact cap _).trans ih

private theorem stable_after (cap n : Nat) (s : Option Graph)
    (budget : ∀ g,s = some g → g.1.length < n) : advance cap ((advance cap)^[n] s) = (advance cap)^[n] s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | none => rfl
    | some g => exact (Nat.not_lt_zero _ (budget g rfl)).elim
  | succ n ih =>
    by_cases equal : advance cap s = s
    · rw [Function.iterate_fixed equal,equal]
    · rw [Function.iterate_succ_apply]
      apply ih
      intro t hit
      cases s with
      | none => contradiction
      | some g =>
        rcases step_progress (show step cap g = some t from hit) with same | ⟨_,_,smaller⟩
        · exact (equal (hit.trans (congrArg some same))).elim
        · have prior := budget g rfl
          omega

def fuel (g : Graph) : Nat := g.1.length+1

def run (cap : Nat) (g : Graph) : Option Graph :=
  (advance cap)^[fuel g] (some (PairQuotient.normalize g))

theorem run_exact (cap : Nat) (g : Graph) : PairQuotient.Feasible (run cap g) ↔ Colourable g 3 :=
  (iterate_exact _ _ _).trans (PairQuotient.normalize_exact _ 3)

theorem run_fixed (cap : Nat) (g : Graph) : advance cap (run cap g) = run cap g := by
  apply stable_after
  intro h load
  have eq := Option.some.inj load
  subst h
  exact Nat.lt_succ_self _

theorem run_exhausts {cap : Nat} {g t : Graph} (h : run cap g = some t) :
    ∀ e r, eligibleRegion cap (t,e,r) = false := by
  have stable := run_fixed cap g
  rw [h] at stable
  have absent := (step_fixed_iff cap t).mp stable
  intro e r
  apply Bool.eq_false_iff.mpr
  intro good
  exact locate_complete good absent

end CanonicalResidual.ColourApexFold.TwoPortProjection.Discovery
