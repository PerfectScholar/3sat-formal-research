import ResidualPairFourBoundary

namespace CanonicalResidual.PairProjection.FourBoundary

open Cslib.Logic.PL
open OneBoundary (pairs mem_pairs boundary)

def next (f : CNF Nat) : Option (CNF Nat) :=
  (pairs f).findSome? fun p => contract (f,p)

def step (f : CNF Nat) : CNF Nat := (next f).getD f

def reduce (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem next_some {f out : CNF Nat} (found : next f = some out) :
    ∃ p ∈ pairs f,contract (f,p) = some out :=
  List.exists_of_findSome?_eq_some found

theorem next_none {f : CNF Nat} (stable : next f = none) {p : Nat × Nat} (used : p ∈ pairs f) :
    contract (f,p) = none := List.findSome?_eq_none_iff.mp stable _ used

theorem step_exact (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases h : next f with
  | none => simp [step,h]
  | some g =>
    obtain ⟨p,_,eq⟩ := next_some h
    simpa [step,h] using contract_sat eq

theorem reduce_exact (f : CNF Nat) : (reduce f).Satisfiable ↔ f.Satisfiable := by
  have steps (n : Nat) : (step^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_exact _).trans ih
  exact steps _

theorem next_decreases {f out : CNF Nat} (found : next f = some out) :
    out.distinctVars.length < f.distinctVars.length := by
  obtain ⟨p,allowed,read⟩ := next_some found
  have oldLeft := (mem_pairs.mp allowed).1
  have subset : (p.1 :: out.distinctVars) ⊆ f.distinctVars := by
    intro v used
    apply CNF.mem_distinctVars.mpr
    rcases List.mem_cons.mp used with rfl | later
    · exact oldLeft
    · exact (contract_scope read v (CNF.mem_distinctVars.mp later)).1
  have distinct : (p.1 :: out.distinctVars).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,CNF.nodup_distinctVars _⟩
    exact (contract_scope read _ (CNF.mem_distinctVars.mp h)).2.1 rfl
  have smaller := distinct.length_le_of_subset subset
  simp only [List.length_cons] at smaller
  omega

theorem reduce_stable (f : CNF Nat) : next (reduce f) = none := by
  have closes (n : Nat) (g : CNF Nat) (budget : g.distinctVars.length ≤ n) :
      next (step^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      cases h : next g with
      | none => exact h
      | some out => have less := next_decreases h; omega
    | succ n ih =>
      cases h : next g with
      | none =>
        have stays : step g = g := by simp [step,h]
        simpa only [Function.iterate_fixed stays] using h
      | some out =>
        have smaller := next_decreases h
        rw [Function.iterate_succ_apply,step,h,Option.getD_some]
        exact ih out (by omega)
  exact closes _ _ le_rfl

theorem no_boundary_pair {f : CNF Nat} {p : Nat × Nat} (stable : next f = none)
    (present : p ∈ pairs f) : 3 < (boundary (f,p)).length := by
  by_contra! small
  obtain ⟨out,yes⟩ := summary_exists (f,p) small
  have h := next_none stable present
  simp [contract,yes] at h

theorem stable_four_declines {f : CNF Nat} {p : Nat × Nat} {e : Border}
    (stable : next f = none) (present : p ∈ pairs f) (shape : boundary (f,p) = names e) :
    tryFour (f,p) e = none := by
  have declined := next_none stable present
  simp [contract,summary,summaryOn,shape,names] at declined
  exact declined

theorem step_width {f : CNF Nat} (wide : ∀ c ∈ f,c.length ≤ 3) :
    ∀ c ∈ step f,c.length ≤ 3 := by
  cases h : next f with
  | none => simpa [step,h] using wide
  | some out =>
    obtain ⟨p,_,hit⟩ := next_some h
    simpa [step,h] using contract_width hit wide

theorem step_vars (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := by
  intro v used
  cases h : next f with
  | none => simpa [step,h] using used
  | some out =>
    obtain ⟨_,_,hit⟩ := next_some h
    have inside : v ∈ out.distinctVars := by simpa [step,h] using used
    exact CNF.mem_distinctVars.mpr (contract_scope hit v (CNF.mem_distinctVars.mp inside)).1

theorem reduce_width {f : CNF Nat} (wide : ∀ c ∈ f,c.length ≤ 3) :
    ∀ c ∈ reduce f,c.length ≤ 3 := by
  have stages (n : Nat) : ∀ c ∈ step^[n] f,c.length ≤ 3 := by
    induction n with
    | zero => exact wide
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_width ih
  exact stages _

end CanonicalResidual.PairProjection.FourBoundary
