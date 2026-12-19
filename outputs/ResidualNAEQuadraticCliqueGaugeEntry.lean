import ResidualNAEQuadraticCliqueGauge

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Gauge

open Cslib.Logic.PL
open Iteration (Feasible)

set_option maxHeartbeats 2000000

def signedCanonical (clauses : Nat) (e : Energy) : Option Bool :=
  if switchable true e.2 then some (decide (Budget.floor e.2 ≤ e.1))
  else if switchable false e.2 then Scaled.fastCanonical clauses (e.1,magnitudes e.2)
  else none

def fast (clauses : Nat) (e : Energy) : Option Bool := signedCanonical clauses (Budget.normalize e)

def solve (f : CNF Nat) : Option Bool :=
  (compile f).bind (fun e => (fast f.length e).orElse (fun _ => Recover.run 1 e))

theorem canonical_exact {clauses : Nat} {e : Energy} {ans : Bool} (norm : Fixed.Canonical e.2)
    (reply : signedCanonical clauses e = some ans) : ans = true ↔ Feasible e := by
  cases negative : switchable true e.2 with
  | true =>
    obtain ⟨a,possible⟩ := (switchable_exact true e.2).mp negative
    have flags : decide (Budget.floor e.2 ≤ e.1) = ans := Option.some.inj (by simpa [signedCanonical,negative] using reply)
    rw [← flags,decide_eq_true_eq]
    exact (all_preferred_floor possible).symm
  | false =>
    cases positive : switchable false e.2 with
    | false => simp [signedCanonical,negative,positive] at reply
    | true =>
      obtain ⟨g,possible⟩ := (switchable_exact false e.2).mp positive
      have found : Scaled.fastCanonical clauses (e.1,magnitudes e.2) = some ans := by
        simpa [signedCanonical,negative,positive] using reply
      exact (Scaled.fast_canonical_exact (magnitude_canonical norm) found).trans (feasible_magnitudes possible)

theorem fast_exact {clauses : Nat} {e : Energy} {ans : Bool} (reply : fast clauses e = some ans) :
    ans = true ↔ Feasible e := (canonical_exact (Fixed.normalize_canonical e) reply).trans (Budget.normalize_feasible e)

theorem canonical_total_positive {clauses : Nat} {e : Energy} (norm : Fixed.Canonical e.2)
    (mass : absoluteMass e.2 ≤ 3*clauses) (compatible : switchable false e.2 = true)
    (enough : 3 ≤ (liveNames e.2).length) (shape : Scaled.Representable (magnitudes e.2) (liveNames e.2)) :
    ∃ ans, signedCanonical clauses e = some ans := by
  cases negative : switchable true e.2 with
  | true => exact ⟨decide (Budget.floor e.2 ≤ e.1),by simp [signedCanonical,negative]⟩
  | false =>
    have bound : absoluteMass (magnitudes e.2) ≤ 3*clauses := by simpa using mass
    have enough' : 3 ≤ (liveNames (magnitudes e.2)).length := by simpa using enough
    have shape' : Scaled.Representable (magnitudes e.2) (liveNames (magnitudes e.2)) := by simpa using shape
    simpa [signedCanonical,negative,compatible] using (Scaled.canonical_total (magnitude_canonical norm) bound enough' shape')

theorem compiled_total_positive {f : CNF Nat} {e : Energy} (h : compile f = some e)
    (compatible : switchable false (Budget.normalize e).2 = true)
    (enough : 3 ≤ (liveNames (Budget.normalize e).2).length)
    (shape : Scaled.Representable (magnitudes (Budget.normalize e).2) (liveNames (Budget.normalize e).2)) :
    ∃ ans, fast f.length e = some ans :=
  canonical_total_positive (Fixed.normalize_canonical e) (Scaled.compiled_edge_mass h) compatible enough shape

theorem fast_total_negative {clauses : Nat} {e : Energy}
    (compatible : switchable true (Budget.normalize e).2 = true) :
    fast clauses e = some (decide (Budget.floor (Budget.normalize e).2 ≤ (Budget.normalize e).1)) := by
  simp [fast,signedCanonical,compatible]

theorem solve_exact {f : CNF Nat} {ans : Bool} (reply : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases source : compile f with
  | none => simp [solve,source] at reply
  | some e =>
    have chosen : (fast f.length e).orElse (fun _ => Recover.run 1 e) = some ans := by
      simpa [solve,source] using reply
    have verdict : ans = true ↔ Feasible e := by
      cases first : fast f.length e with
      | none => exact Recover.run_exact (by simpa only [first,Option.orElse_none] using chosen)
      | some out =>
        have eq : out = ans := Option.some.inj (by simpa only [first,Option.orElse_some] using chosen)
        exact fast_exact (eq ▸ first)
    exact verdict.trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mpr ha⟩⟩

#print axioms fast_exact
#print axioms compiled_total_positive
#print axioms fast_total_negative
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Gauge
