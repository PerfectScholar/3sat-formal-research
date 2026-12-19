import ResidualChoiceFrontierMajorityValueSplitSignedOrientationHard
import ResidualChoiceFrontierMajorityValueSplitSignedSharingExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation

theorem one_valid_sample_never_rejects {f : Form} {b : List Nat} (model : Source f b.contains) :
    check (f,[b]) = false := by
  let chosen := findOrder f b.contains
  have passes : (compile f [b]).eval chosen = true := (compile_exact f [b] chosen).mpr (by
    intro sample used
    rw [List.mem_singleton.mp used]
    exact findOrder_agrees model)
  apply Bool.eq_false_iff.mpr
  intro refuses
  exact ((check_exact f [b]).mp refuses).2 ⟨chosen,passes⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem fan_two_samples_reject : check (fan,[[1],[3]]) = true := by decide +kernel

theorem fan_no_fixed_order : NoOrder fan := check_sound fan_two_samples_reject

theorem shared_pair_fixed_order : ∃ choose,Faithful (orient sharedPair choose) := by
  have eq : orient sharedPair (fun _ => false) = sharedPair := rfl
  exact ⟨_,eq.symm ▸ sharedPair_faithful⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation
