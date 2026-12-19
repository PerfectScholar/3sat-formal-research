import ResidualEmptyAffineBinaryFeedbackNative
import ResidualLinearPivotUnitBinaryControls

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.EmptyAffine.Controls

open CanonicalResidual.LinearPivotUnitBinary.Controls

set_option maxHeartbeats 6000000
set_option maxRecDepth 23000

theorem passes_disagree (flipped : Bool) :
    rejects (fixture flipped) [] target = false ∧ deepTest (fixture flipped) [] target = !flipped := by
  cases flipped <;> decide +kernel

theorem original_learns_target :
    target ∈ close (fixture false) := by
  have inPool : target ∈ pool (fixture false) := by decide +kernel
  have nonempty : 0 < (pool (fixture false)).length :=
    List.length_pos_iff.mpr (fun eq => by simp [eq] at inPool)
  have stays (i : Nat) : target ∈ rounds (fixture false) (i + 1) := by
    induction i with
    | zero =>
      exact List.mem_filter.mpr
        ⟨inPool,Bool.or_eq_true_iff.mpr (.inr (passes_disagree false).2)⟩
    | succ i earlier =>
      rw [rounds,Function.iterate_succ_apply']
      exact List.mem_filter.mpr
        ⟨inPool,Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr earlier))⟩
  unfold close
  obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt nonempty)
  rw [eq]
  exact stays i

#eval [false,true].map fun flipped =>
  let f := fixture flipped
  let p := prepared f [] target
  (flipped,p.length,(refresh f p).length,rejects f [] target,deepTest f [] target)

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.EmptyAffine.Controls
