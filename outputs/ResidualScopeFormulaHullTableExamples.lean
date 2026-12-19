import ResidualScopeFormulaHullTableDecision

/-! Exact falsifier summaries can coincide even on formulas with opposite SAT answers. -/
namespace CanonicalResidual.PinSummary.ClauseHull.Formula.TableHull.Examples

open Cslib.Logic.PL

def live : CNF Nat := [[(0,true)],[(1,true)]]

def dead : CNF Nat := live ++ [[(0,false)]]

theorem live_sat : live.Satisfiable := ⟨fun _ => true,by decide +kernel⟩

theorem dead_unsat : ¬ dead.Satisfiable := by
  rintro ⟨a,yes⟩
  have first := (CNF.eval_eq_true_iff _ _).mp yes [(0,true)] (by simp [dead,live])
  have last := (CNF.eval_eq_true_iff _ _).mp yes [(0,false)] (by simp [dead,live])
  have one : a 0 = true := by simpa using first
  have zero : a 0 = false := by simpa using last
  exact Bool.false_ne_true (zero.symm.trans one)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem same_table : table live = table dead := by
  decide +kernel

theorem same_hull : hull live = hull dead := by
  ext x
  obtain ⟨a,rfl⟩ := raw_surjective x
  have w₁ : ∀ c ∈ live, c.length ≤ 3 := by decide +kernel
  have w₂ : ∀ c ∈ dead, c.length ≤ 3 := by decide +kernel
  change raw a ∈ hull live ↔ raw a ∈ hull dead
  rw [table_reads live w₁,table_reads dead w₂,same_table]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem no_outside_live : outside live = none := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem one_pin_witness : outside [[(0,true)]] = some [(0,true)] := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem scope_pair_stays_open : run [[(0,true),(1,true)],[(0,false),(2,true)]] = some false := by
  decide +kernel

end CanonicalResidual.PinSummary.ClauseHull.Formula.TableHull.Examples
