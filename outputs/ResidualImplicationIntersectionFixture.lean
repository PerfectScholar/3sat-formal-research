import ResidualImplicationIntersectionSweepNative
import ResidualImplicationDiscoveryFixture

/-! Recover the missed overlap and exercise both orientations of pair search. -/
namespace CanonicalResidual.ImplicationIntersection

open Cslib.Logic.PL SharedImplication

def overlap : CNF Nat := rows (rectangle [1,2,3] [4,5,6] ++ [(1,7),(2,8),(3,9)])

theorem recovers_previous_overlap :
    ImplicationDiscovery.pick overlap = none ∧ overlap.length = 12 ∧
      (Sweep.tryRectangle (potential overlap,overlap)).map List.length = some 11 := by decide

theorem sweep_uses_overlap :
    (Sweep.step (potential overlap,overlap)).length = 11 := by
  have count := recovers_previous_overlap.2.2
  cases h : Sweep.tryRectangle (potential overlap,overlap) with
  | none => simp [h] at count
  | some g =>
    have no : ImplicationDiscovery.Sweep.tryGroup (potential overlap,overlap) = none := by
      simp [ImplicationDiscovery.Sweep.tryGroup,recovers_previous_overlap.1]
    simpa [Sweep.step,no,h] using count

def reverseOnly : CNF Nat := rows (rectangle [1,2,3] [4,5] ++ [(1,7),(2,8),(3,9)])

theorem needs_target_pairs :
    leftBlock (ImplicationDiscovery.read reverseOnly) = none ∧
    (find (ImplicationDiscovery.read reverseOnly)).map (fun b => (b.1.length,b.2.length)) = some (3,2) ∧
    (Sweep.tryRectangle (potential reverseOnly,reverseOnly)).map List.length = some 8 := by decide

theorem retains_larger_equal_group :
    (Sweep.step (potential ImplicationDiscovery.sample,ImplicationDiscovery.sample)).length = 7 := by
  have count := ImplicationDiscovery.discovers_reversed_rows.2.2
  cases h : ImplicationDiscovery.Sweep.tryGroup (potential ImplicationDiscovery.sample,
      ImplicationDiscovery.sample) with
  | none => simp [h] at count
  | some g => simpa [Sweep.step,h] using count

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem overlap_sweep_clears : Sweep.prepare overlap = [] := by decide

end CanonicalResidual.ImplicationIntersection

#print axioms CanonicalResidual.ImplicationIntersection.recovers_previous_overlap
#print axioms CanonicalResidual.ImplicationIntersection.needs_target_pairs
#print axioms CanonicalResidual.ImplicationIntersection.retains_larger_equal_group
#print axioms CanonicalResidual.ImplicationIntersection.overlap_sweep_clears
