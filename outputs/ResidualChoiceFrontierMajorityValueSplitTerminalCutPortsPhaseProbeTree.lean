import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide.Probes

inductive Tree (α : Type u) where
  | answer (value : Bool)
  | ask (phase : α) (no yes : Tree α)

def run (bits : α → Bool) : Tree α → Bool
  | .answer value => value
  | .ask phase no yes => if bits phase then run bits yes else run bits no

def trace (bits : α → Bool) : Tree α → List α
  | .answer _ => []
  | .ask phase no yes => phase :: (if bits phase then trace bits yes else trace bits no)

def zero (_ : α) : Bool := false

def single [DecidableEq α] (target phase : α) : Bool := if phase = target then true else false

theorem run_agrees {α : Type u} (tree : Tree α) (p q : α → Bool)
    (unchanged : ∀ x ∈ trace p tree, p x = q x) : run p tree = run q tree := by
  induction tree with
  | answer b => rfl
  | ask phase no yes onNo onYes =>
    have same := unchanged phase (by simp [trace])
    cases bit : p phase with
    | false =>
      have qbit := same.symm.trans bit
      simp only [run,bit,qbit,Bool.false_eq_true,ite_false]
      exact onNo (fun x hx => unchanged x (by simp [trace,bit,hx]))
    | true =>
      have qbit := same.symm.trans bit
      simp only [run,bit,qbit,ite_true]
      exact onYes (fun x hx => unchanged x (by simp [trace,bit,hx]))

theorem visits_each_phase {α : Type u} [DecidableEq α] (tree : Tree α)
    (nothing : run zero tree = false) (one : ∀ phase, run (single phase) tree = true) :
    ∀ phase, phase ∈ trace zero tree := by
  intro phase
  by_contra skipped
  have indistinguishable := run_agrees tree zero (single phase) (fun x asked => by
    have other : x ≠ phase := fun eq => skipped (eq ▸ asked)
    simp [zero,single,other])
  rw [nothing,one phase] at indistinguishable
  exact Bool.noConfusion indistinguishable

theorem query_lower {α : Type u} [DecidableEq α] [Fintype α] (tree : Tree α)
    (nothing : run zero tree = false) (one : ∀ phase, run (single phase) tree = true) :
    Fintype.card α ≤ (trace zero tree).length := by
  have all : (trace zero tree).toFinset = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    exact fun x => List.mem_toFinset.mpr (visits_each_phase tree nothing one x)
  have card := List.toFinset_card_le (trace zero tree)
  rwa [all,Finset.card_univ] at card

def scan : List α → Tree α
  | [] => .answer false
  | x :: rest => .ask x (scan rest) (.answer true)

theorem scan_exact (bits : α → Bool) (xs : List α) :
    run bits (scan xs) = true ↔ ∃ x ∈ xs, bits x = true := by
  induction xs with
  | nil => simp [scan,run]
  | cons x xs ih =>
    cases flag : bits x <;> simp [scan,run,flag,ih]

theorem scan_trace_length (bits : α → Bool) (xs : List α) :
    (trace bits (scan xs)).length ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases flag : bits x <;> simp [trace,scan,flag,ih]

theorem scan_zero_trace (xs : List α) : trace zero (scan xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x tail ih => simp [scan,trace,zero,ih]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide.Probes
