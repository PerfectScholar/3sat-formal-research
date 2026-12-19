import ResidualNAEQuadraticCliqueBridge

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Bridge

open Cslib.Logic.PL
open Iteration (Feasible)
open ComponentMinimum (groups annotate piece Supported)

set_option maxHeartbeats 1500000

def fast (clauses : Nat) (e : Energy) : Option Bool :=
  ComponentMinimum.fastCanonical clauses (strip (Budget.normalize e))

def fallback (clauses : Nat) (e : Energy) : Option Bool :=
  (ComponentMinimum.fast clauses e).orElse (fun _ => Recover.run 1 e)

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (fast clauses e).orElse (fun _ => fallback clauses e)

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

theorem fast_exact {clauses : Nat} {e : Energy} {ans : Bool} (reply : fast clauses e = some ans) :
    ans = true ↔ Feasible e := by
  let c := Budget.normalize e
  have normalized : Fixed.Canonical c.2 := Fixed.normalize_canonical e
  have rest : Fixed.Canonical (strip c).2 := remaining_canonical normalized
  exact (ComponentMinimum.fast_canonical_exact rest reply).trans
    ((strip_exact normalized).trans (Budget.normalize_feasible e))

theorem compiled_total {f : CNF Nat} {e : Energy} (h : compile f = some e)
    (ready : ∀ k ∈ groups (annotate (strip (Budget.normalize e)).2),
      Supported (piece (annotate (strip (Budget.normalize e)).2) k)) : ∃ ans, fast f.length e = some ans := by
  let c := Budget.normalize e
  have within : absoluteMass (strip c).2 ≤ absoluteMass c.2 :=
    List.Sublist.sum_le_sum ((remaining_sublist c.2).map _) (fun _ _ => Nat.zero_le _)
  exact ComponentMinimum.canonical_total (remaining_canonical (Fixed.normalize_canonical e))
    (within.trans (Scaled.compiled_edge_mass h)) ready

private theorem fallback_exact {clauses : Nat} {e : Energy} {ans : Bool}
    (reply : fallback clauses e = some ans) : ans = true ↔ Feasible e := by
  cases h : ComponentMinimum.fast clauses e with
  | none => exact Recover.run_exact (by simpa only [fallback,h,Option.orElse_none] using reply)
  | some v =>
    have eq : v = ans := Option.some.inj (by simpa only [fallback,h,Option.orElse_some] using reply)
    exact ComponentMinimum.fast_exact (eq ▸ h)

theorem run_exact {clauses : Nat} {e : Energy} {ans : Bool} (reply : run clauses e = some ans) :
    ans = true ↔ Feasible e := by
  cases h : fast clauses e with
  | none => exact fallback_exact (by simpa only [run,h,Option.orElse_none] using reply)
  | some v =>
    have eq : v = ans := Option.some.inj (by simpa only [run,h,Option.orElse_some] using reply)
    exact fast_exact (eq ▸ h)

theorem solve_exact {f : CNF Nat} {ans : Bool} (reply : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases input : compile f with
  | none => simp [solve,input] at reply
  | some e =>
    have answer : run f.length e = some ans := by simpa [solve,input] using reply
    exact (run_exact answer).trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a input).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a input).2.mpr ha⟩⟩

#print axioms fast_exact
#print axioms compiled_total
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Bridge
