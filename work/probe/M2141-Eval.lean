import ResidualAffineDenialOrbitKeyCoverControls
import ResidualAffineCoverSlackClosureAgenda

open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.KeyCover.Controls (raw)
open CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit (cover)

/-- info: (some true, some true) -/
#guard_msgs in
#eval (cover (raw true,[]),cover (raw false,[]))
