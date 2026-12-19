import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointSearch

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin

set_option maxRecDepth 19800
set_option maxHeartbeats 5200000

def scan (s : Board) : Option Board :=
  let candidates := quadruples s.2
  (candidates.findSome? (fun p => prioritized true (s,p))).orElse
    (fun _ => candidates.findSome? (fun p => prioritized false (s,p)))

def step (s : Board) : Option Board := scan (normalize s)

theorem step_cases {s t : Board} (found : step s = some t) :
    ∃ p ∈ quadruples s.2, inspect (normalize s,p) = some t := by
  change ((quadruples s.2).findSome? (fun p => prioritized true (normalize s,p))).orElse
    (fun _ => (quadruples s.2).findSome? (fun p => prioritized false (normalize s,p))) = some t at found
  cases preferred : (quadruples s.2).findSome? (fun p => prioritized true (normalize s,p)) with
  | none =>
    have next : (quadruples s.2).findSome? (fun p => prioritized false (normalize s,p)) = some t := by
      simpa [preferred] using found
    obtain ⟨p,listed,decided⟩ := List.exists_of_findSome?_eq_some next
    exact ⟨p,listed,prioritized_inspect decided⟩
  | some seen =>
    have same : seen = t := by simpa [preferred] using found
    subst seen
    obtain ⟨p,listed,decided⟩ := List.exists_of_findSome?_eq_some preferred
    exact ⟨p,listed,prioritized_inspect decided⟩

theorem step_sat {s t : Board} (found : step s = some t) : BoardSat t ↔ BoardSat s := by
  obtain ⟨_,_,inspectFound⟩ := step_cases found
  exact (inspect_sat inspectFound).trans (normalize_sat s)

theorem step_size {s t : Board} (found : step s = some t) :
    List.Sublist t.2 s.2 ∧ t.2.length < s.2.length ∧ t.1.length ≤ s.1.length+16 ∧
      ∀ e ∈ t.1, e.vars.length ≤ max 4 (XORSAT.labels s.1).length ∧ e.vars ⊆ (carrier s).vars := by
  obtain ⟨p,listed,checked⟩ := step_cases found
  obtain ⟨sub,less,kept,added,eq,prior,gain,each⟩ := inspect_size checked
  have capacity : kept.length ≤ s.1.length := prior.length_le.trans (AffineRows.project_length ..)
  refine ⟨sub,less,?_,fun e used => ?_⟩
  · rw [eq,List.length_append]
    omega
  · rw [eq] at used
    rcases List.mem_append.mp used with old | fresh
    · have held := prior.subset old
      have support := AffineRows.project_board s.1 (affineOnly s) e held
      exact ⟨support.length_le.trans (Nat.le_max_right _ _),fun _ hit => carrier_vars.mpr (.inr (support.subset hit))⟩
    · have live := quadruples_live listed
      exact ⟨(each e fresh).1.trans (Nat.le_max_left _ _),fun x hx =>
        carrier_vars.mpr (.inl (live ((each e fresh).2 hx)))⟩

def tick (s : Board) : Board := (step s).getD s

def run (s : Board) : Nat → Board
  | 0 => s
  | k+1 => match step s with
    | none => s
    | some t => run t k

def close (s : Board) : Board := run s s.2.length

theorem run_agrees (k : Nat) (s : Board) : run s k = tick^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h : step s with
    | none =>
      have fixed : tick s = s := by simp [tick,h]
      simp [run,h,Function.iterate_fixed fixed]
    | some t =>
      rw [Function.iterate_succ_apply]
      simpa only [run,tick,h,Option.getD_some] using ih t

theorem run_sat (k : Nat) (s : Board) : BoardSat (run s k) ↔ BoardSat s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h : step s with
    | none => simp [run,h]
    | some t => simpa [run,h,ih] using step_sat h

theorem close_sat (s : Board) : BoardSat (close s) ↔ BoardSat s := run_sat s.2.length s

theorem run_terminal (k : Nat) (s : Board) (enough : s.2.length ≤ k) : step (run s k) = none := by
  induction k generalizing s with
  | zero =>
    cases h : step s with
    | none => exact h
    | some t => exact (by have less := (step_size h).2.1; omega : False).elim
  | succ k ih =>
    cases h : step s with
    | none => simp [run,h]
    | some t => simpa only [run,h] using ih t (by have less := (step_size h).2.1; omega)

theorem close_terminal (s : Board) : step (close s) = none := run_terminal _ _ le_rfl

def solveBoard (s : Board) : Option Bool := verdict (close s)

theorem solveBoard_exact {s : Board} {b : Bool} (found : solveBoard s = some b) :
    b = true ↔ BoardSat s :=
  (verdict_exact found).trans (close_sat s)

def solve (f : Formula) : Option Bool :=
  (solveBoard ([],f)).orElse (fun _ => Affine.solve f)

theorem solve_exact {f : Formula} {b : Bool} (found : solve f = some b) :
    b = true ↔ f.NAESatisfiable := by
  cases result : solveBoard ([],f) with
  | none => exact Affine.solve_exact (by simpa [solve,result] using found)
  | some out =>
    have exactBoard : b = true ↔ BoardSat ([],f) :=
      solveBoard_exact (result.trans (by simpa [solve,result] using found))
    simpa [BoardSat,AffineSystem.Holds,CNF.NAESatisfiable] using exactBoard

theorem solves_prior {f : Formula} {b : Bool} (old : Affine.solve f = some b) : solve f = some b := by
  cases now : solveBoard ([],f) with
  | none => simp [solve,now,old]
  | some a =>
    have oldBoard : b = true ↔ BoardSat ([],f) := by
      simpa [BoardSat,AffineSystem.Holds,CNF.NAESatisfiable] using Affine.solve_exact old
    have same : (a = true) ↔ b = true := (solveBoard_exact now).trans oldBoard.symm
    cases a <;> cases b <;> simp_all [solve]

#print axioms step_sat
#print axioms step_size
#print axioms close_sat
#print axioms close_terminal
#print axioms solveBoard_exact
#print axioms solve_exact
#print axioms solves_prior

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint
