import ResidualNAEQuadraticPaidCoreChoices
import ResidualNAEQuadraticParityCoreClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.PaidCore

open Cslib.Logic.PL Cslib.Complexity
open Budget (OptionFeasible rank rounds mass)
open Iteration (Feasible fuel)
open Alternating (potential)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations)

set_option maxHeartbeats 1850000

def select (e : Energy) (x : Option (List ParityCore.Pin)) : Option Energy :=
  match x with
  | none => none
  | some ps =>
    if ps.isEmpty then some e
    else if XORSAT.solve (equations ps) then some (Budget.contract e ps) else none

def step (e : Energy) : Option Energy := select e (feedback e)

theorem step_exact (e : Energy) : OptionFeasible (step e) ↔ Feasible e := by
  cases reply : feedback e with
  | none =>
    have bad : ¬ Feasible e := fun ⟨a,ha⟩ => by
      obtain ⟨ps,eq,_⟩ := feedback_models ha
      rw [reply] at eq
      cases eq
    simpa only [step,reply,select,OptionFeasible,false_iff] using bad
  | some ps =>
    have fits (a : Nat → Bool) (h : energyCost a e.2 ≤ (e.1 : ℚ)) : (equations ps).Holds a := by
      obtain ⟨qs,eq,model⟩ := feedback_models h
      have same : ps = qs := Option.some.inj (reply.symm.trans eq)
      exact same.symm ▸ model
    cases empty : ps.isEmpty
    · cases yes : XORSAT.solve (equations ps)
      · have bad : ¬ Feasible e := fun ⟨a,ha⟩ => by
          have witness := (XORSAT.solve_eq_true_iff _).mpr ⟨a,fits a ha⟩
          rw [yes] at witness
          contradiction
        simpa only [step,reply,select,empty,Bool.false_eq_true,ite_false,yes,OptionFeasible,false_iff] using bad
      · simpa only [step,reply,select,empty,Bool.false_eq_true,ite_false,yes,ite_true,OptionFeasible]
          using Budget.contract_exact_of_fit fits
    · simp [step,reply,select,empty,OptionFeasible]

private theorem step_progress (e : Energy) : step e = some e ∨ rank (step e) < rank (some e) := by
  cases reply : feedback e with
  | none =>
    right
    simp [step,reply,select,rank,rounds]
  | some ps =>
    cases empty : ps.isEmpty
    · cases yes : XORSAT.solve (equations ps)
      · right
        simp [step,reply,select,empty,yes,rank,rounds]
      · have present : ps ≠ [] := by intro h; simp [h] at empty
        obtain ⟨p,rest,eq⟩ := List.exists_cons_of_ne_nil present
        have used : p ∈ ps := by rw [eq]; exact List.mem_cons_self
        obtain ⟨r,hr,off,same⟩ := feedback_sources reply used
        have included : (r.1,p.2) ∈ ps := by rw [← same]; exact used
        have short := Budget.contract_strict_of_edge included hr off
        right
        simpa [step,reply,select,empty,yes,rank,rounds] using short
    · left
      simp [step,reply,select,empty]

private theorem step_resources {e r : Energy} (h : step e = some r) :
    potential r ≤ potential e ∧ mass r ≤ mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  cases reply : feedback e with
  | none => simp [step,reply,select] at h
  | some ps =>
    cases empty : ps.isEmpty
    · cases yes : XORSAT.solve (equations ps)
      · simp [step,reply,select,empty,yes] at h
      · have same : Budget.contract e ps = r := by simpa [step,reply,select,empty,yes] using h
        subst r
        have names : liveNames (Budget.contract e ps).2 ⊆ liveNames e.2 :=
          fun _ hv => (Budget.contract_names hv).1
        have rows : (Budget.contract e ps).2.length ≤ e.2.length := Budget.transport_count ..
        have count := Alternating.fuel_le names
        refine ⟨?_,Budget.transport_mass ..,names⟩
        unfold potential
        omega
    · have same : e = r := by simpa [step,reply,select,empty] using h
      subst r
      exact ⟨le_rfl,le_rfl,List.Subset.refl _⟩

def pass (s : Option Energy) : Option Energy := ParityCore.pass (s.bind step)

def close (e : Energy) : Option Energy := pass^[rounds e] (some (Budget.normalize e))

private theorem pass_exact (s : Option Energy) : OptionFeasible (pass s) ↔ OptionFeasible s := by
  have prep : OptionFeasible (s.bind step) ↔ OptionFeasible s := by
    cases s with
    | none => rfl
    | some e => exact step_exact e
  exact (ParityCore.pass_exact _).trans prep

theorem close_exact (e : Energy) : OptionFeasible (close e) ↔ Feasible e := by
  have exactN (s : Option Energy) (n : Nat) : OptionFeasible (pass^[n] s) ↔ OptionFeasible s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',pass_exact,ih]
  exact (exactN ..).trans (Budget.normalize_feasible e)

private theorem prior_rank (s : Option Energy) : rank (ParityCore.pass s) ≤ rank s := by
  rcases ParityCore.pass_progress s with stable | short
  · rw [stable]
  · exact short.le

private theorem pass_progress (s : Option Energy) : pass s = s ∨ rank (pass s) < rank s := by
  cases s with
  | none => exact Or.inl rfl
  | some e =>
    rcases step_progress e with stay | short
    · simpa only [pass,Option.bind_some,stay] using ParityCore.pass_progress (some e)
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
    step r = some r ∧ ParityCore.pass (some r) = some r := by
  have fit : rank (some (Budget.normalize e)) ≤ rounds e :=
    Nat.add_le_add_right (Alternating.fuel_le (Budget.normalize_names e)) 1
  have stable : pass (close e) = close e := bounded_fixed _ _ fit
  rw [h] at stable
  rcases step_progress r with stay | short
  · exact ⟨stay,by simpa only [pass,Option.bind_some,stay] using stable⟩
  · have lt : rank (pass (some r)) < rank (some r) := (prior_rank (step r)).trans_lt short
    rw [stable] at lt
    omega

private theorem pass_resources {e r : Energy} (h : pass (some e) = some r) :
    potential r ≤ potential e ∧ mass r ≤ 256*mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  cases prep : step e with
  | none => simp [pass,prep,ParityCore.pass,TrianglePacking.pass,Dominance.pass,Alternating.pass] at h
  | some s =>
    have post : ParityCore.pass (some s) = some r :=
      by simpa only [pass,Option.bind_some,prep] using h
    obtain ⟨a,b,c⟩ := step_resources prep
    obtain ⟨d,f,g⟩ := ParityCore.pass_resources post
    exact ⟨d.trans a,f.trans (Nat.mul_le_mul_left _ b),fun _ h => c (g h)⟩

theorem reachable_resources (e : Energy) (i : Nat) {r : Energy}
    (h : pass^[i] (some (Budget.normalize e)) = some r) :
    potential r ≤ potential e ∧ mass r ≤ 256^i * mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  induction i generalizing r with
  | zero => exact ParityCore.reachable_resources e 0 h
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    cases status : pass^[i] (some (Budget.normalize e)) with
    | none => simp [status,pass,ParityCore.pass,TrianglePacking.pass,Dominance.pass,Alternating.pass] at h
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

#print axioms step_exact
#print axioms close_joint
#print axioms reachable_resources
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.PaidCore
