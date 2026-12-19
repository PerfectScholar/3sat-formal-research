import ResidualNAEQuadraticParityCoreStep

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore

open Cslib.Logic.PL
open Budget (OptionFeasible rank rounds mass)
open Iteration (Feasible fuel)
open Alternating (potential)

set_option maxHeartbeats 1750000

def pass (s : Option Energy) : Option Energy := TrianglePacking.pass (s.bind step)

def close (e : Energy) : Option Energy := pass^[rounds e] (some (Budget.normalize e))

theorem pass_exact (s : Option Energy) : OptionFeasible (pass s) ↔ OptionFeasible s := by
  have prep : OptionFeasible (s.bind step) ↔ OptionFeasible s := by
    cases s with
    | none => rfl
    | some e => exact step_exact e
  exact (TrianglePacking.pass_exact _).trans prep

theorem close_exact (e : Energy) : OptionFeasible (close e) ↔ Feasible e := by
  have exactN (s : Option Energy) (n : Nat) : OptionFeasible (pass^[n] s) ↔ OptionFeasible s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',pass_exact,ih]
  exact (exactN ..).trans (Budget.normalize_feasible e)

private theorem prior_rank (s : Option Energy) : rank (TrianglePacking.pass s) ≤ rank s := by
  rcases TrianglePacking.pass_progress s with stable | short
  · rw [stable]
  · exact short.le

theorem pass_progress (s : Option Energy) : pass s = s ∨ rank (pass s) < rank s := by
  cases s with
  | none => exact Or.inl rfl
  | some e =>
    rcases step_progress e with stay | short
    · simpa only [pass,Option.bind_some,stay] using TrianglePacking.pass_progress (some e)
    · exact Or.inr ((prior_rank (step e)).trans_lt short)

private theorem bounded_fixed (s : Option Energy) (n : Nat) (h : rank s ≤ n) :
    pass (pass^[n] s) = pass^[n] s := by
  induction n generalizing s with
  | zero =>
    rcases pass_progress s with stable | short
    · exact stable
    · omega
  | succ n ih =>
    rcases pass_progress s with stable | short
    · simpa only [Function.iterate_fixed stable] using stable
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem close_joint {e r : Energy} (h : close e = some r) :
    step r = some r ∧ TrianglePacking.pass (some r) = some r := by
  have fit : rank (some (Budget.normalize e)) ≤ rounds e :=
    Nat.add_le_add_right (Alternating.fuel_le (Budget.normalize_names e)) 1
  have stable : pass (close e) = close e := bounded_fixed _ _ fit
  rw [h] at stable
  rcases step_progress r with stay | short
  · exact ⟨stay,by simpa only [pass,Option.bind_some,stay] using stable⟩
  · have lt : rank (pass (some r)) < rank (some r) := (prior_rank (step r)).trans_lt short
    rw [stable] at lt
    omega

theorem pass_resources {e r : Energy} (h : pass (some e) = some r) :
    potential r ≤ potential e ∧ mass r ≤ 256*mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  cases prep : step e with
  | none => simp [pass,prep,TrianglePacking.pass,Dominance.pass,Alternating.pass] at h
  | some s =>
    have post : TrianglePacking.pass (some s) = some r :=
      by simpa only [pass,Option.bind_some,prep] using h
    obtain ⟨a,b,c⟩ := step_resources prep
    obtain ⟨d,f,g⟩ := TrianglePacking.pass_resources post
    exact ⟨d.trans a,f.trans (Nat.mul_le_mul_left _ b),fun _ h => c (g h)⟩

theorem reachable_resources (e : Energy) (i : Nat) {r : Energy}
    (h : pass^[i] (some (Budget.normalize e)) = some r) :
    potential r ≤ potential e ∧ mass r ≤ 256^i * mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  induction i generalizing r with
  | zero => exact TrianglePacking.reachable_resources e 0 h
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    cases status : pass^[i] (some (Budget.normalize e)) with
    | none => simp [status,pass,TrianglePacking.pass,Dominance.pass,Alternating.pass] at h
    | some q =>
      obtain ⟨priorRows,priorMass,priorNames⟩ := ih status
      rw [status] at h
      obtain ⟨rows,mag,names⟩ := pass_resources h
      refine ⟨rows.trans priorRows,?_,fun _ v => priorNames (names v)⟩
      exact mag.trans ((Nat.mul_le_mul_left _ priorMass).trans_eq (by rw [pow_succ']; ac_rfl))

def run (e : Energy) : Option Bool := Alternating.finish (close e)

def solve (f : CNF Nat) : Option Bool := (compile f).bind run

theorem run_exact {e : Energy} {ans : Bool} (h : run e = some ans) : ans = true ↔ Feasible e :=
  (Alternating.finish_exact h).trans (close_exact e)

theorem solve_exact {f : CNF Nat} {ans : Bool} (h : solve f = some ans) :
    ans = true ↔ f.Satisfiable := by
  cases eq : compile f with
  | none => simp [solve,eq] at h
  | some e =>
    have reply : run e = some ans := by simpa [solve,eq] using h
    rw [run_exact reply]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a eq).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a eq).2.mpr ha⟩⟩

#print axioms close_joint
#print axioms reachable_resources
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore
