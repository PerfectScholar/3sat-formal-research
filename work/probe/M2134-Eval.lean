import ResidualAffineDenialOrbitCellsControls
import ResidualAffineCoverSlackClosureAgenda

open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.Controls (holes full sparse)
open CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit (cover)

/-- info: (some true, some false, some true) -/
#guard_msgs in
#eval (cover ([],holes.2),cover ([],full.2),cover ([],(sparse 20).2))
