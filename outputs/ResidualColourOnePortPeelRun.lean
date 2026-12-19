import ResidualColourOnePortPeel

namespace CanonicalResidual.ColourApexFold.OnePortPeel

open TwoPortProjection (exterior)

def step (g : Graph) : Graph := (locate g).elim g (exterior g)

def fuel (g : Graph) : Nat := g.1.length+1

def run (g : Graph) : Graph := step^[fuel g] g

def Within (original state : Graph) : Prop := state.1.Sublist original.1 ∧ state.2.Sublist original.2

theorem step_within (g : Graph) : Within g (step g) := by
  cases found : locate g with
  | none => exact ⟨by simp [step,found],by simp [step,found]⟩
  | some r => simp only [step,found,Option.elim]; exact ⟨List.filter_sublist,List.filter_sublist⟩

theorem step_same_iff (g : Graph) : step g = g ↔ locate g = none := by
  cases found : locate g with
  | none => simp [step,found]
  | some r =>
    obtain ⟨⟨p,closed⟩,_⟩ := locate_sound found
    have strict := peel_strict closed
    constructor
    · intro same
      have eq : exterior g r = g := by simpa [step,found] using same
      rw [eq] at strict
      exact (Nat.lt_irrefl _ strict).elim
    · intro impossible
      contradiction

theorem step_exact (g : Graph) : Colourable (step g) 3 ↔ Colourable g 3 := by
  cases found : locate g with
  | none => simp [step,found]
  | some r =>
    obtain ⟨⟨p,closed⟩,bipartite⟩ := locate_sound found
    simpa [step,found] using peel_exact closed bipartite

private theorem stable (n : Nat) (g : Graph) (budget : g.1.length < n) : step (step^[n] g) = step^[n] g := by
  induction n generalizing g with
  | zero => exact (Nat.not_lt_zero _ budget).elim
  | succ n ih =>
    by_cases same : step g = g
    · rw [Function.iterate_fixed same,same]
    · rw [Function.iterate_succ_apply]
      apply ih
      cases found : locate g with
      | none => exact (same ((step_same_iff g).mpr found)).elim
      | some r =>
        obtain ⟨⟨p,closed⟩,_⟩ := locate_sound found
        have smaller : (step g).1.length < g.1.length := by simpa [step,found] using peel_strict closed
        omega

theorem run_fixed (g : Graph) : step (run g) = run g := stable _ _ (Nat.lt_succ_self _)

theorem run_within (g : Graph) : Within g (run g) := by
  have preserves (n : Nat) : Within g (step^[n] g) := by
    induction n with
    | zero => exact ⟨List.Sublist.refl _,List.Sublist.refl _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have after := step_within (step^[n] g)
      exact ⟨after.1.trans ih.1,after.2.trans ih.2⟩
  exact preserves _

theorem run_exact (g : Graph) : Colourable (run g) 3 ↔ Colourable g 3 := by
  have preserves (n : Nat) : Colourable (step^[n] g) 3 ↔ Colourable g 3 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step_exact _).trans ih
  exact preserves _

theorem run_exhausted (g : Graph) {port : Option Nat} {r : List Nat} (closed : Enclosed (run g) port r)
    (bipartite : Colourable (induce (run g) r) 2) : False :=
  locate_complete closed bipartite ((step_same_iff _).mp (run_fixed g))

theorem run_induced {g : Graph} (scope : PairQuotient.ScopedEdges g) : run g = induce g (run g).1 := by
  have atStep (n : Nat) : step^[n] g = induce g (step^[n] g).1 := by
    induction n with
    | zero => exact (induce_self scope).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize h : step^[n] g = old at ih ⊢
      cases found : locate old with
      | none => simpa [step,found] using ih
      | some r =>
        simp only [step,found,Option.elim]
        let kept := old.1.filter fun v => !r.contains v
        change induce old kept = induce g kept
        calc
          induce old kept = induce (induce g old.1) kept := congrArg (fun p => induce p kept) ih
          _ = induce g kept := induce_twice List.filter_sublist.subset
  exact atStep _

end CanonicalResidual.ColourApexFold.OnePortPeel
