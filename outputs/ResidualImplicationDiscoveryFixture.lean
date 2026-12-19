import ResidualImplicationSweepNative

/-! Automatic discovery with reversed clauses, and an overlapping-neighborhood obstruction. -/
namespace CanonicalResidual.ImplicationDiscovery

open Cslib.Logic.PL SharedImplication

private def square : Edges := rectangle [1,2,3] [4,5,6]
private def other : Clause Nat := [(7,false),(8,true),(9,true)]
def sample : CNF Nat := other :: (rows square).map List.reverse

theorem discovers_reversed_rows :
    sample.length = 10 ∧ (pick sample).isSome = true ∧
    (Sweep.tryGroup (potential sample,sample)).map List.length = some 7 := by
  decide

theorem factor_first_on_sample :
    (Sweep.step (potential sample,sample)).length = 7 := by
  have count := discovers_reversed_rows.2.2
  cases h : Sweep.tryGroup (potential sample,sample) with
  | none => simp [h] at count
  | some g => simpa [Sweep.step,h] using count

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem full_sweep_clears_sample : Sweep.prepare sample = [] := by decide

private def overlap : CNF Nat := rows (square ++ [(1,7),(2,8),(3,9)])

theorem whole_neighborhood_limit :
    pick overlap = none ∧ complete square = true ∧ saves square = true := by
  decide

end CanonicalResidual.ImplicationDiscovery

#print axioms CanonicalResidual.ImplicationDiscovery.discovers_reversed_rows
#print axioms CanonicalResidual.ImplicationDiscovery.full_sweep_clears_sample
#print axioms CanonicalResidual.ImplicationDiscovery.whole_neighborhood_limit
