import ResidualNAEQuadraticCliqueFourRewrite
import ResidualNAEQuadraticCliqueBoundaryClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary

open Cslib.Logic.PL
open Iteration (Feasible)

set_option maxHeartbeats 2300000

def follow (clauses : Nat) (e : Energy) : Option Bool := (next clauses e).bind (BoundaryClosure.run clauses)

def afterSmaller (clauses : Nat) (e : Energy) : Option Bool :=
  (PairBoundary.run clauses e).orElse (fun _ => follow clauses e)

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (TripleBoundary.run clauses e).orElse (fun _ => afterSmaller clauses (BoundaryClosure.close clauses e))

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

theorem follow_exact {clauses : Nat} {e : Energy} {ans : Bool} (h : follow clauses e = some ans) :
    ans = true ↔ Feasible e := by
  cases choice : next clauses e with
  | none => simp [follow,choice] at h
  | some r =>
    have reply : BoundaryClosure.run clauses r = some ans := by simpa [follow,choice] using h
    exact (BoundaryClosure.run_exact reply).trans (next_exact choice)

theorem after_smaller_exact {clauses : Nat} {e : Energy} {ans : Bool} (h : afterSmaller clauses e = some ans) :
    ans = true ↔ Feasible e := by
  cases base : PairBoundary.run clauses e with
  | none => exact follow_exact (by simpa [afterSmaller,base] using h)
  | some b =>
    have chosen : PairBoundary.run clauses e = some ans := by simpa [afterSmaller,base] using h
    have output : PairBoundary.Summary.run clauses e = some ans := by simp [PairBoundary.Summary.run,chosen]
    exact PairBoundary.Summary.run_exact output

theorem run_exact {clauses : Nat} {e : Energy} {ans : Bool} (h : run clauses e = some ans) : ans = true ↔ Feasible e := by
  cases base : TripleBoundary.run clauses e with
  | some b => exact TripleBoundary.run_exact (show TripleBoundary.run clauses e = some ans by simpa [run,base] using h)
  | none =>
    have reply : afterSmaller clauses (BoundaryClosure.close clauses e) = some ans := by simpa [run,base] using h
    exact (after_smaller_exact reply).trans (BoundaryClosure.close_exact clauses e)

theorem solve_exact {f : CNF Nat} {ans : Bool} (h : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases source : compile f with
  | none => simp [solve,source] at h
  | some e =>
    have result : run f.length e = some ans := by simpa [solve,source] using h
    exact (run_exact result).trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mpr ha⟩⟩

#print axioms follow_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary
