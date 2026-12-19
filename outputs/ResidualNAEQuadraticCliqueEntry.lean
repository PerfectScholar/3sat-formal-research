import ResidualNAEQuadraticCliqueBalance
import ResidualNAEQuadraticPaidCoreClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance

open Cslib.Logic.PL
open Iteration (Feasible)

set_option maxHeartbeats 1550000

def uniformWeight (e : Energy) : Int := (e.2.headD ((0,0),1)).2

def fits (w : Int) (actual template : List Coupling) : Bool :=
  decide (0 ≤ w) && (actual.length == template.length) && actual.all template.contains

def request (e : Energy) (w : Int) (xs : List Nat) : Option Bool :=
  if fits w e.2 (uniform xs w) then some (decide (minimum w xs.length ≤ e.1)) else none

def fast (e : Energy) : Option Bool :=
  let c := Budget.normalize e
  request c (uniformWeight c) (liveNames c.2)

def run (e : Energy) : Option Bool := (fast e).orElse (fun _ => PaidCore.run e)

def solve (f : CNF Nat) : Option Bool := (compile f).bind run

theorem request_exact {e : Energy} {w : Int} {xs : List Nat} {out : Bool}
    (norm : Fixed.Canonical e.2) (unique : xs.Nodup) (h : request e w xs = some out) :
    out = true ↔ Feasible e := by
  by_cases ok : fits w e.2 (uniform xs w) = true
  · have reply : decide (minimum w xs.length ≤ e.1) = out := Option.some.inj (by simpa [request,ok] using h)
    obtain ⟨start,entries⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨positive,card⟩ := Bool.and_eq_true_iff.mp start
    have shape : e.2.Perm (uniform xs w) := by
      have noDup : e.2.Nodup := List.Nodup.of_map Prod.fst norm.1
      have covered : e.2 ⊆ uniform xs w := fun r hr => List.contains_iff_mem.mp (List.all_eq_true.mp entries r hr)
      exact (noDup.subperm covered).perm_of_length_le (beq_iff_eq.mp card).symm.le
    rw [← reply,decide_eq_true_eq]
    exact (uniform_decision_of_shape unique (of_decide_eq_true positive) shape).symm
  · simp [request,ok] at h

theorem fast_exact {e : Energy} {out : Bool} (h : fast e = some out) : out = true ↔ Feasible e :=
  (request_exact (Fixed.normalize_canonical e) (Iteration.live_nodup _) h).trans
    (Budget.normalize_feasible e)

theorem run_exact {e : Energy} {out : Bool} (h : run e = some out) : out = true ↔ Feasible e := by
  cases first : fast e with
  | none => exact PaidCore.run_exact (by simpa only [run,first,Option.orElse_none] using h)
  | some a =>
    have eq : a = out := Option.some.inj (by simpa only [run,first,Option.orElse_some] using h)
    exact fast_exact (eq ▸ first)

theorem solve_exact {f : CNF Nat} {ans : Bool} (h : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases eq : compile f with
  | none => simp [solve,eq] at h
  | some e =>
    have reply : run e = some ans := by simpa [solve,eq] using h
    rw [run_exact reply]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a eq).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a eq).2.mpr ha⟩⟩

#print axioms request_exact
#print axioms fast_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance
