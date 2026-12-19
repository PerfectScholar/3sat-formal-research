import ResidualChoiceBundleCompiledPigeonGrouping

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledPigeon

open ConflictTransversal ConflictTransversal.ClassRelaxation
open Interface (Cell)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 39000 in
private theorem normalized_exact : Support.normalize (family frozen) = reduced := by
  rw [raw_exact,Support.normalize]
  apply Interface.normalizeBy_eq_fixed (n := 1)
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 24000 in
theorem block_split : Support.split (family frozen) = partition := by
  rw [Support.split,normalized_exact]
  apply beq_iff_eq.mp
  decide +kernel

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 24000 in
theorem other_blocks_offer_empty :
    (before ++ after).all (fun i => (indexed i).2.contains []) = true := by decide +kernel

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledPigeon
