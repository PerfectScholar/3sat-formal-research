import ResidualNAEQuadraticCliqueCubic
import ResidualNAEQuadraticCliqueResidual

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Cubic.Closure

open Cslib.Logic.PL
open Iteration (Feasible)
open FourBoundary.Closure (Preserved ScanState advanceWith intermediateWith)

set_option maxHeartbeats 5500000

def potential (e : Energy) : Nat := e.2.length + (liveNames e.2).length

def next (clauses : Nat) (e : Energy) : Option Energy :=
  (Cubic.next e).orElse (fun _ => FiveBoundary.Closure.next clauses e)

private theorem names_count {e r : Energy} (h : Preserved e r) :
    (liveNames r.2).length ≤ (liveNames e.2).length := (Iteration.live_nodup _).length_le_of_subset h.names

theorem next_properties {clauses : Nat} {e r : Energy} (hit : next clauses e = some r) :
    potential r < potential e ∧ Preserved e r ∧ Fixed.Canonical r.2 := by
  cases choice : Cubic.next e with
  | some x =>
    have got : Cubic.next e = some r := by simpa [next,choice] using hit
    obtain ⟨h,vertices,canon⟩ := Cubic.next_properties got
    exact ⟨Nat.add_lt_add_of_le_of_lt h.count vertices,h,canon⟩
  | none =>
    have got : FiveBoundary.Closure.next clauses e = some r := by simpa [next,choice] using hit
    obtain ⟨edges,h⟩ := FiveBoundary.Closure.next_properties got
    exact ⟨Nat.add_lt_add_of_lt_of_le edges (names_count h),h,CliqueBalance.Residual.next_canonical got⟩

def intermediate (clauses : Nat) : Energy → Nat → ScanState := intermediateWith (next clauses)

def close (clauses : Nat) (e : Energy) : Energy := (intermediate clauses e (potential e)).1

theorem close_properties (clauses : Nat) (e : Energy) : Preserved e (close clauses e) :=
  FourBoundary.Closure.intermediate_with_properties (fun hit => (next_properties hit).2.1) e (potential e)

theorem close_canonical (clauses : Nat) (e : Energy) : Fixed.Canonical (close clauses e).2 := by
  have invariant (i : Nat) : Fixed.Canonical (intermediate clauses e i).1.2 := by
    induction i with
    | zero => exact Fixed.normalize_canonical e
    | succ i ih =>
      rw [intermediate,intermediateWith,Function.iterate_succ_apply']
      let s := intermediate clauses e i
      change Fixed.Canonical (advanceWith (next clauses) s).1.2
      cases active : s.2 with
      | false => simpa [advanceWith,active] using ih
      | true =>
        cases choice : next clauses s.1 with
        | none => simpa [advanceWith,active,choice] using ih
        | some r => simpa [advanceWith,active,choice] using (next_properties choice).2.2
  exact invariant _

theorem close_fixed (clauses : Nat) (e : Energy) : next clauses (close clauses e) = none := by
  have budget : potential (Budget.normalize e) ≤ potential e :=
    Nat.add_le_add (Budget.transport_count [] e) ((Iteration.live_nodup _).length_le_of_subset (Budget.normalize_names e))
  exact FourBoundary.Closure.measured_fixed (fun hit => (next_properties hit).1) e budget

theorem close_no_cubic (clauses : Nat) (e : Energy) {v : Nat} (live : v ∈ liveNames (close clauses e).2) :
    (spokes v (close clauses e).2).length ≠ 3 := by
  intro three
  let r := close clauses e
  have exhausted := close_fixed clauses e
  cases old : Cubic.next r with
  | some p => simp [next,show Cubic.next (close clauses e) = some p from old] at exhausted
  | none =>
    obtain ⟨out,works⟩ := canonical_cubic_total (close_canonical clauses e) three
    have no := List.findSome?_eq_none_iff.mp old v live
    rw [works] at no
    contradiction

theorem close_both_fixed (clauses : Nat) (e : Energy) :
    Cubic.next (close clauses e) = none ∧ FiveBoundary.Closure.next clauses (close clauses e) = none := by
  have stopped := close_fixed clauses e
  cases h : Cubic.next (close clauses e) with
  | none => exact ⟨rfl,by simpa [next,h] using stopped⟩
  | some r => simp [next,h] at stopped

def afterClose (clauses : Nat) (e : Energy) : Option Bool :=
  (CliqueBalance.Residual.terminal (clauses,close clauses e)).orElse
    (fun _ => CliqueBalance.Residual.run (clauses,e))

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (CliqueBalance.TwoClasses.fast e).orElse (fun _ => afterClose clauses e)

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

theorem run_exact {clauses : Nat} {e : Energy} {b : Bool} (hit : run clauses e = some b) : b = true ↔ Feasible e := by
  cases first : CliqueBalance.TwoClasses.fast e with
  | some a => exact CliqueBalance.TwoClasses.fast_exact (show CliqueBalance.TwoClasses.fast e = some b by
      simpa [run,first] using hit)
  | none =>
    have later : afterClose clauses e = some b := by simpa [run,first] using hit
    cases last : CliqueBalance.Residual.terminal (clauses,close clauses e) with
    | some a =>
      have ended : CliqueBalance.Residual.terminal (clauses,close clauses e) = some b := by
        simpa [afterClose,last] using later
      exact (CliqueBalance.Residual.terminal_exact ended).trans (close_properties clauses e).feasible
    | none =>
      have result : CliqueBalance.Residual.run (clauses,e) = some b := by simpa [afterClose,last] using later
      exact CliqueBalance.Residual.run_exact result

theorem run_refines {clauses : Nat} {e : Energy} {b : Bool} (hit : CliqueBalance.Residual.run (clauses,e) = some b) :
    run clauses e = some b := by
  cases first : CliqueBalance.TwoClasses.fast e with
  | some a =>
    have chosen : run clauses e = some a := by simp [run,first]
    have eq : a = b := Bool.eq_iff_iff.mpr ((run_exact chosen).trans (CliqueBalance.Residual.run_exact hit).symm)
    exact eq ▸ chosen
  | none =>
    cases last : CliqueBalance.Residual.terminal (clauses,close clauses e) with
    | none => simpa [run,first,afterClose,last] using hit
    | some a =>
      have chosen : run clauses e = some a := by simp [run,first,afterClose,last]
      have eq : a = b := Bool.eq_iff_iff.mpr ((run_exact chosen).trans (CliqueBalance.Residual.run_exact hit).symm)
      exact eq ▸ chosen

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases source : compile f with
  | none => simp [solve,source] at hit
  | some e =>
    have result : run f.length e = some b := by simpa [solve,source] using hit
    exact (run_exact result).trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mpr ha⟩⟩

#print axioms next_properties
#print axioms close_properties
#print axioms close_canonical
#print axioms close_fixed
#print axioms close_no_cubic
#print axioms close_both_fixed
#print axioms run_refines
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Cubic.Closure
