import ResidualAffineDenialOrbitSparseHullControls
import ResidualAffineDenialOrbitCollectiveCoverSolve
import ResidualAffineCoverBranchHullAgenda

open CanonicalResidual.AffinePrivateDenialPair
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.SparseHull.Controls (raw)

/-- info: some false -/
#guard_msgs in
#eval CollectiveCover.closureRun (BranchHullExit.encode (raw,[]))
