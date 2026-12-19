
import ResidualPrivateWireContraction

namespace CanonicalResidual.PrivateWireContraction

open Cslib.Logic.PL

def step (f : CNF Nat) : CNF Nat := (first f).elim f (project f)

def prepare (f : CNF Nat) : CNF Nat := step^[f.length] f

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases result : first f with
  | none => simp [step,result]
  | some p => simpa only [step,result,Option.elim_some] using project_sat (first_spec result)

theorem step_rows {f : CNF Nat} {q : WirePair} (ready : first f = some q) :
    (step f).length + 2 = f.length := by
  simpa only [step,ready,Option.elim_some] using project_rows (first_spec ready)

theorem step_width {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3) :
    ∀ r ∈ step f, (r : Clause Nat).length ≤ 3 := by
  cases result : first f with
  | none => simpa [step,result] using width
  | some q =>
    intro r used
    simp only [step,result,Option.elim_some,project,List.mem_append,List.mem_singleton] at used
    rcases used with orig | rfl
    · exact width _ (TwoTerminal.mem_outside.mp orig).1
    · exact merged_width (first_spec result)

private theorem fixed_after (n : Nat) (f : CNF Nat) (enough : f.length ≤ n) :
    first (step^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    cases h : first f with
    | none => exact h
    | some q => have drop := step_rows h; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases h : first f with
    | none =>
      have fixed : step f = f := by simp [step,h]
      have stays (k : Nat) : step^[k] f = f := by
        induction k with
        | zero => rfl
        | succ k ik => rw [Function.iterate_succ_apply',ik,fixed]
      rw [fixed,stays n]
      exact h
    | some q => have drop := step_rows h; exact ih _ (by omega)

theorem prepare_fixed (f : CNF Nat) : first (prepare f) = none :=
  fixed_after _ _ le_rfl

theorem prepare_no_valid (f : CNF Nat) (q : WirePair) : valid (prepare f) q = false := by
  cases h : valid (prepare f) q with
  | false => rfl
  | true =>
    obtain ⟨_,yes⟩ := first_complete h
    rw [prepare_fixed] at yes
    contradiction

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have inv (n : Nat) (g : CNF Nat) : (step^[n] g).Satisfiable ↔ g.Satisfiable := by
    induction n generalizing g with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (step_sat _)
  exact inv _ _

theorem prepare_width {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3) :
    ∀ r ∈ prepare f, (r : Clause Nat).length ≤ 3 := by
  have inv (n : Nat) : ∀ r ∈ step^[n] f, (r : Clause Nat).length ≤ 3 := by
    induction n with
    | zero => exact width
    | succ n ih => rw [Function.iterate_succ_apply']; exact step_width ih
  exact inv _

#print axioms step_rows
#print axioms prepare_no_valid
#print axioms prepare_sat
#print axioms prepare_width

end CanonicalResidual.PrivateWireContraction
