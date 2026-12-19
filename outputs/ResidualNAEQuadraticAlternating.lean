import ResidualNAEQuadraticBudgetClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Alternating

open Cslib.Logic.PL
open Budget (OptionFeasible rank rounds)
open Iteration (tick fuel advance Feasible)

set_option maxHeartbeats 1750000

def pass (s : Option Energy) : Option Energy := (s.bind Budget.step).map tick

def close (e : Energy) : Option Energy := pass^[rounds e] (some (Budget.normalize e))

theorem pass_exact (s : Option Energy) : OptionFeasible (pass s) ↔ OptionFeasible s := by
  have same : OptionFeasible ((Budget.sweep s).map tick) ↔ OptionFeasible (Budget.sweep s) := by
    cases Budget.sweep s with
    | none => rfl
    | some e => exact Iteration.tick_exact e
  exact same.trans (Budget.sweep_exact s)

theorem close_exact (e : Energy) : OptionFeasible (close e) ↔ Feasible e := by
  have exactN (s : Option Energy) (n : Nat) : OptionFeasible (pass^[n] s) ↔ OptionFeasible s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',pass_exact,ih]
  exact (exactN ..).trans (Budget.normalize_feasible e)

theorem fuel_le {a b : Energy} (h : liveNames a.2 ⊆ liveNames b.2) : fuel a ≤ fuel b := by
  have sub : (liveNames a.2).toFinset ⊆ (liveNames b.2).toFinset := fun _ hv =>
    List.mem_toFinset.mpr (h (List.mem_toFinset.mp hv))
  have le := Finset.card_le_card sub
  rwa [List.toFinset_card_of_nodup (Iteration.live_nodup _),
    List.toFinset_card_of_nodup (Iteration.live_nodup _)] at le

theorem tick_le (e : Energy) : fuel (tick e) ≤ fuel e := fuel_le (Iteration.tick_live e)

theorem tick_strict {e : Energy} {r : Iteration.Round} (h : advance e = some r) :
    fuel (tick e) < fuel e := by
  obtain ⟨cs,next⟩ := r
  simpa [tick,h] using Iteration.advance_strict h

theorem pass_progress (s : Option Energy) : pass s = s ∨ rank (pass s) < rank s := by
  cases s with
  | none => exact Or.inl rfl
  | some e =>
    cases ph : Budget.step e with
    | none => exact Or.inr (by simp [pass,ph,rank,rounds])
    | some r =>
      have eq : pass (some e) = some (tick r) := by simp [pass,ph]
      rw [eq]
      rcases Budget.sweep_progress (some e) with stable | short
      · have eq' : r = e := Option.some.inj (by simpa only [Budget.sweep,Option.bind_some,ph] using stable)
        subst r
        cases ah : advance e with
        | none => exact Or.inl (by simp [tick,ah])
        | some next =>
          have le := tick_strict ah
          exact Or.inr (by simpa only [rank,rounds,Nat.add_lt_add_iff_right] using le)
      · have shorter : fuel r < fuel e := by simpa [Budget.sweep,ph,rank,rounds] using short
        have le := (tick_le r).trans_lt shorter
        exact Or.inr (by simpa only [rank,rounds,Nat.add_lt_add_iff_right] using le)

theorem bounded_fixed (s : Option Energy) (n : Nat) (h : rank s ≤ n) :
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

theorem pass_fixed_iff (e : Energy) :
    pass (some e) = some e ↔ Budget.step e = some e ∧ advance e = none := by
  constructor
  · intro fixed
    cases ph : Budget.step e with
    | none => simp [pass,ph] at fixed
    | some r =>
      have eq : tick r = e := Option.some.inj (by simpa only [pass,Option.bind_some,ph,
        Option.map_some] using fixed)
      have le : fuel e ≤ fuel r := eq ▸ tick_le r
      have same : r = e := by
        rcases Budget.sweep_progress (some e) with stable | short
        · exact Option.some.inj (by simpa only [Budget.sweep,Option.bind_some,ph] using stable)
        · have bad : fuel r < fuel e := by simpa [Budget.sweep,ph,rank,rounds] using short
          omega
      subst r
      refine ⟨rfl,?_⟩
      cases ah : advance e with
      | none => rfl
      | some next =>
        have short := tick_strict ah
        rw [eq] at short
        omega
  · rintro ⟨ph,ah⟩
    simp [pass,ph,tick,ah]

theorem close_joint {e r : Energy} (h : close e = some r) :
    Budget.step r = some r ∧ advance r = none := by
  have fit : rank (some (Budget.normalize e)) ≤ rounds e :=
    Nat.add_le_add_right (fuel_le (Budget.normalize_names e)) 1
  have stable : pass (close e) = close e := bounded_fixed _ _ fit
  rw [h] at stable
  exact (pass_fixed_iff r).mp stable

def finish : Option Energy → Option Bool
  | none => some false
  | some r => Iteration.terminal r

def solve (f : CNF Nat) : Option Bool := (compile f).bind (fun e => finish (close e))

theorem finish_exact {s : Option Energy} {ans : Bool} (h : finish s = some ans) :
    ans = true ↔ OptionFeasible s := by
  cases s with
  | none =>
    have eq : false = ans := Option.some.inj h
    simp [← eq,OptionFeasible]
  | some e => exact Iteration.terminal_exact h

theorem solve_exact {f : CNF Nat} {ans : Bool} (h : solve f = some ans) :
    ans = true ↔ f.Satisfiable := by
  cases decoded : compile f with
  | none => simp [solve,decoded] at h
  | some e =>
    have exit : finish (close e) = some ans := by simpa [solve,decoded] using h
    rw [finish_exact exit,close_exact]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a decoded).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a decoded).2.mpr ha⟩⟩

#print axioms pass_exact
#print axioms pass_progress
#print axioms pass_fixed_iff
#print axioms close_joint
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.Alternating
