import ResidualClosedComponentSaturationEntry
import ResidualClosedComponentSqueezeExample
import ResidualSignedChoiceHallCoverageAnchorBinarySaturationExample

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Repeated

open OccurrenceComponentCount (image)
open TriangleBarrier (balancedAnchor)

theorem inherited_covering_results :
    run 9 (image balancedAnchor) = some true ∧
      run 9 (cubeQuery false) = some true ∧ run 9 (cubeQuery true) = some false := by
  obtain ⟨accept,reject⟩ := BatchSaturation.entry_retains_cube_pair
  exact ⟨retains_run ClosedComponents.anchor_covering_comparison.2,
    retains_run (ClosedComponents.retains_run 9 accept),retains_run (ClosedComponents.retains_run 9 reject)⟩

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Repeated
