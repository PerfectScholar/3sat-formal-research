import ResidualNAEQuadraticCliqueTripleRewrite
import ResidualNAEQuadraticCliquePairSummarySweep

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary

open Cslib.Logic.PL
open Iteration (Feasible)

set_option maxHeartbeats 2400000

def follow (clauses : Nat) (e : Energy) : Option Bool := (next clauses e).bind (PairBoundary.Summary.run clauses)

def afterPairs (clauses : Nat) (e : Energy) : Option Bool :=
  (PairBoundary.run clauses e).orElse (fun _ => follow clauses e)

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (PairBoundary.run clauses e).orElse (fun _ => afterPairs clauses (PairBoundary.Summary.close clauses e))

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

theorem follow_exact {clauses : Nat} {e : Energy} {ans : Bool} (hit : follow clauses e = some ans) :
    ans = true ↔ Feasible e := by
  cases choice : next clauses e with
  | none => simp [follow,choice] at hit
  | some r =>
    have result : PairBoundary.Summary.run clauses r = some ans := by simpa [follow,choice] using hit
    exact (PairBoundary.Summary.run_exact result).trans (next_exact choice)

private theorem base_exact {clauses : Nat} {e : Energy} {ans : Bool}
    (h : PairBoundary.run clauses e = some ans) : ans = true ↔ Feasible e := by
  have result : PairBoundary.Summary.run clauses e = some ans := by simp [PairBoundary.Summary.run,h]
  exact PairBoundary.Summary.run_exact result

theorem after_pairs_exact {clauses : Nat} {e : Energy} {ans : Bool}
    (hit : afterPairs clauses e = some ans) : ans = true ↔ Feasible e := by
  cases base : PairBoundary.run clauses e with
  | some b => exact base_exact (show PairBoundary.run clauses e = some ans by simpa [afterPairs,base] using hit)
  | none => exact follow_exact (by simpa [afterPairs,base] using hit)

theorem run_exact {clauses : Nat} {e : Energy} {ans : Bool} (hit : run clauses e = some ans) : ans = true ↔ Feasible e := by
  cases base : PairBoundary.run clauses e with
  | some b => exact base_exact (show PairBoundary.run clauses e = some ans by simpa [run,base] using hit)
  | none =>
    have reply : afterPairs clauses (PairBoundary.Summary.close clauses e) = some ans := by simpa [run,base] using hit
    exact (after_pairs_exact reply).trans (PairBoundary.Summary.close_exact clauses e)

theorem solve_exact {f : CNF Nat} {ans : Bool} (hit : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases source : compile f with
  | none => simp [solve,source] at hit
  | some e =>
    have result : run f.length e = some ans := by simpa [solve,source] using hit
    exact (run_exact result).trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mpr ha⟩⟩

#print axioms follow_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary
