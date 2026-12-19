import ResidualAffineDenialOrbitProjectionFeedbackControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.FeedbackLoop.Controls

/-- info: (false, 27, true, true) -/
#guard_msgs in
#eval let first := Projection.scan input
  let code := program input
  (first.1,first.2.length,blocks code (initial code first.2),finish input first)

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.FeedbackLoop.Controls
