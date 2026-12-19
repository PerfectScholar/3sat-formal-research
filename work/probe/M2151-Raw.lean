import ResidualAffineDenialOrbitProjectionFeedbackControls
import ResidualAffineDenialOrbitCollectiveCoverSolve
import ResidualAffineCoverBranchHullAgenda

open CanonicalResidual.AffinePrivateDenialPair
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.FeedbackLoop.Controls (raw)

/-- info: some false -/
#guard_msgs in
#eval CollectiveCover.closureRun (BranchHullExit.encode (raw,[]))
