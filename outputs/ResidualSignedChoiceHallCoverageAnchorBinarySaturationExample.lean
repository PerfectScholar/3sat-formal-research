import ResidualSignedChoiceHallCoverageAnchorBinarySaturationNative
import ResidualSignedChoiceHallCoverageAnchorBinaryConflictExample
import ResidualSignedChoiceHallCoverageAnchorDoubleExamples

/-! The stronger batch removes an old wide row and can finish on binary feedback. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation

open Cslib.Logic.PL

theorem close_wide_strict {f : CNF Nat} (active : BinaryConflict.upgradedLearned f ≠ []) :
    wideCount (close f) < wideCount f := by
  have less := wide_count_strict _ projectedCorrect active
  have nonzero : wideCount f ≠ 0 := by omega
  obtain ⟨k,steps⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  change wideCount (((advance BinaryConflict.upgradedLearned)^[wideCount f] (f,false)).1) < _
  rw [(operational_iteration _ _ _).1,steps,Function.iterate_succ_apply]
  rw [steps] at less
  exact (iteration_wide_count _ projectedCorrect _ k).trans_lt less

attribute [local irreducible] BinaryConflict.balancedGuarded

theorem guarded_wide_strict :
    wideCount (close BinaryConflict.balancedGuarded) < wideCount BinaryConflict.balancedGuarded := by
  apply close_wide_strict
  intro empty
  have hit := BinaryConflict.guard_learns_new_binary.1
  rw [empty] at hit
  exact List.not_mem_nil hit

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
theorem entry_retains_cube_pair :
    run (cubeQuery false) = some true ∧ run (cubeQuery true) = some false := by
  have accept : DoublePhases.run (cubeQuery false) = some true := by
    simp [DoublePhases.run,PureCleanup.resume,cube_query_comparison.2.2.1]
  have reject : DoublePhases.run (cubeQuery true) = some false := by
    simp [DoublePhases.run,PureCleanup.resume,cube_query_comparison.2.2.2]
  exact ⟨retains_run (Stabilized.retains_run accept),retains_run (Stabilized.retains_run reject)⟩

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation
