import ResidualNAEQuadraticTrianglePacking
import ResidualNAEQuadraticDominanceClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.TrianglePacking

open Cslib.Logic.PL Cslib.Complexity
open Budget (OptionFeasible rank rounds floor defect preferred mass)
open Iteration (Feasible fuel)
open Alternating (potential)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins equations pins_hold)

set_option maxHeartbeats 1900000

def slack (e : Energy) (ts : List Triangle) : Int := e.1 - floor e.2 - baseline ts

def mark (ts : List Triangle) (s : Int) (r : Coupling) : Bool :=
  (r.1.1 != r.1.2) && decide (s < (surcharge ts r : Int))

def pinsAt (ts : List Triangle) (s : Int) (es : List Coupling) : Pins :=
  (es.filter (mark ts s)).map (fun r => (r.1,preferred r))

def pins (e : Energy) : Pins :=
  let ts := selected e.2
  pinsAt ts (slack e ts) e.2

def step (e : Energy) : Option Energy :=
  let ts := selected e.2
  let s := slack e ts
  if s < 0 then none
  else
    let ps := pinsAt ts s e.2
    if ps.isEmpty then some e
    else if XORSAT.solve (equations ps) then some (Budget.contract e ps) else none

theorem floor_rejects {e : Energy} (h : slack e (selected e.2) < 0) : ¬ Feasible e := by
  rintro ⟨a,ha⟩
  rw [← Iteration.evalInteger_exact] at ha
  have yes : Iteration.evalInteger e.2 a ≤ e.1 := by exact_mod_cast ha
  rw [Budget.score_decomposition] at yes
  have lb := baseline_bound a e.2
  unfold slack at h
  omega

theorem pin_source {e : Energy} {p : (Nat × Nat) × Bool} (h : p ∈ pins e) :
    ∃ r ∈ e.2, r.1.1 ≠ r.1.2 ∧ slack e (selected e.2) < (surcharge (selected e.2) r : Int) ∧
      p = (r.1,preferred r) := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨used,marked⟩ := List.mem_filter.mp hr
  obtain ⟨off,high⟩ := Bool.and_eq_true_iff.mp marked
  exact ⟨r,used,bne_iff_ne.mp off,of_decide_eq_true high,rfl⟩

theorem pins_fit {e : Energy} {a : Nat → Bool} (h : energyCost a e.2 ≤ (e.1 : ℚ)) :
    (equations (pins e)).Holds a := by
  apply (pins_hold _ _).mpr
  intro p hp
  obtain ⟨r,used,off,high,rfl⟩ := pin_source hp
  by_contra wrong
  have bad : defect a r = penalty r := by simp [defect,penalty,off,wrong]
  have lb := surcharge_bound a used bad
  rw [← Iteration.evalInteger_exact] at h
  have yes : Iteration.evalInteger e.2 a ≤ e.1 := by exact_mod_cast h
  rw [Budget.score_decomposition] at yes
  unfold slack at high
  omega

private theorem variables_shrink {e : Energy} (nonempty : pins e ≠ []) :
    fuel (Budget.contract e (pins e)) < fuel e := by
  obtain ⟨p,ps,eq⟩ := List.exists_cons_of_ne_nil nonempty
  have used : p ∈ pins e := by rw [eq]; exact List.mem_cons_self
  obtain ⟨r,hr,off,_,rfl⟩ := pin_source used
  exact Budget.contract_strict_of_edge used hr off

private theorem inconsistent_rejects {e : Energy} (h : XORSAT.solve (equations (pins e)) = false) : ¬ Feasible e := by
  rintro ⟨a,ha⟩
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,pins_fit ha⟩
  rw [h] at yes
  contradiction

private theorem step_form (e : Energy) :
    step e = if slack e (selected e.2) < 0 then none
      else if (pins e).isEmpty then some e
      else if XORSAT.solve (equations (pins e)) then some (Budget.contract e (pins e)) else none := rfl

theorem step_exact (e : Energy) : OptionFeasible (step e) ↔ Feasible e := by
  rw [step_form]
  by_cases low : slack e (selected e.2) < 0
  · simpa only [ite_eq_left low,OptionFeasible,false_iff] using floor_rejects low
  · cases empty : (pins e).isEmpty
    · cases ready : XORSAT.solve (equations (pins e))
      · simpa only [ite_eq_right low,empty,Bool.false_eq_true,ite_false,ready,OptionFeasible,false_iff]
          using inconsistent_rejects ready
      · simpa only [ite_eq_right low,empty,Bool.false_eq_true,ite_false,ready,ite_true,OptionFeasible]
          using (Budget.contract_exact_of_fit (fun _ h => pins_fit h))
    · simp [low,OptionFeasible]

theorem step_progress (e : Energy) : step e = some e ∨ rank (step e) < rank (some e) := by
  rw [step_form]
  by_cases low : slack e (selected e.2) < 0
  · right
    simp [low,rank,rounds]
  · cases empty : (pins e).isEmpty
    · cases ready : XORSAT.solve (equations (pins e))
      · right
        simp [low,rank,rounds]
      · have nonempty : pins e ≠ [] := by intro h; simp [h] at empty
        right
        simpa [low,empty,ready,rank,rounds] using variables_shrink nonempty
    · left
      simp [low]

theorem step_resources {e r : Energy} (h : step e = some r) :
    potential r ≤ potential e ∧ mass r ≤ mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  rw [step_form] at h
  by_cases low : slack e (selected e.2) < 0
  · simp [low] at h
  · cases empty : (pins e).isEmpty
    · cases ready : XORSAT.solve (equations (pins e))
      · simp [low,empty,ready] at h
      · have same : Budget.contract e (pins e) = r := by simpa [low,empty,ready] using h
        subst r
        have names : liveNames (Budget.contract e (pins e)).2 ⊆ liveNames e.2 :=
          fun _ hv => (Budget.contract_names hv).1
        have rows : (Budget.contract e (pins e)).2.length ≤ e.2.length := Budget.transport_count ..
        have count := Alternating.fuel_le names
        refine ⟨?_,Budget.transport_mass ..,names⟩
        unfold potential
        omega
    · have same : e = r := by simpa [low,empty] using h
      subst r
      exact ⟨le_rfl,le_rfl,List.Subset.refl _⟩

def pass (s : Option Energy) : Option Energy := Dominance.pass (s.bind step)

def close (e : Energy) : Option Energy := pass^[rounds e] (some (Budget.normalize e))

theorem pass_exact (s : Option Energy) : OptionFeasible (pass s) ↔ OptionFeasible s := by
  have prep : OptionFeasible (s.bind step) ↔ OptionFeasible s := by
    cases s with
    | none => rfl
    | some e => exact step_exact e
  exact (Dominance.pass_exact _).trans prep

theorem close_exact (e : Energy) : OptionFeasible (close e) ↔ Feasible e := by
  have exactN (s : Option Energy) (n : Nat) : OptionFeasible (pass^[n] s) ↔ OptionFeasible s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',pass_exact,ih]
  exact (exactN ..).trans (Budget.normalize_feasible e)

private theorem prior_rank (s : Option Energy) : rank (Dominance.pass s) ≤ rank s := by
  rcases Dominance.pass_progress s with stable | short
  · rw [stable]
  · exact short.le

theorem pass_progress (s : Option Energy) : pass s = s ∨ rank (pass s) < rank s := by
  cases s with
  | none => exact Or.inl rfl
  | some e =>
    rcases step_progress e with stay | short
    · simpa only [pass,Option.bind_some,stay] using Dominance.pass_progress (some e)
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
    step r = some r ∧ Dominance.pass (some r) = some r := by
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
  | none => simp [pass,prep,Dominance.pass,Alternating.pass] at h
  | some s =>
    have post : Dominance.pass (some s) = some r := by simpa only [pass,Option.bind_some,prep] using h
    obtain ⟨pr,pm,pn⟩ := step_resources prep
    obtain ⟨sr,sm,sn⟩ := Dominance.pass_resources post
    exact ⟨sr.trans pr,sm.trans (Nat.mul_le_mul_left _ pm),fun _ v => pn (sn v)⟩

theorem reachable_resources (e : Energy) (i : Nat) {r : Energy}
    (h : pass^[i] (some (Budget.normalize e)) = some r) :
    potential r ≤ potential e ∧ mass r ≤ 256^i * mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  induction i generalizing r with
  | zero =>
    exact Dominance.reachable_resources e 0 h
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    cases eq : pass^[i] (some (Budget.normalize e)) with
    | none => simp [eq,pass,Dominance.pass,Alternating.pass] at h
    | some q =>
      obtain ⟨p,m,ids⟩ := ih eq
      rw [eq] at h
      obtain ⟨sr,sm,sn⟩ := pass_resources h
      refine ⟨sr.trans p,?_,fun _ v => ids (sn v)⟩
      exact sm.trans ((Nat.mul_le_mul_left _ m).trans_eq (by rw [pow_succ']; ac_rfl))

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

#print axioms pins_fit
#print axioms step_exact
#print axioms step_progress
#print axioms close_joint
#print axioms reachable_resources
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.TrianglePacking
