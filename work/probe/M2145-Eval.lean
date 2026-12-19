import ResidualAffineDenialOrbitAffineComplementPartialControls
import ResidualAffineCoverSlackClosureAgenda

open CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit (cover)
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Partial.Controls (raw)

/-- info: (some false, some true) -/
#guard_msgs in
#eval (cover (raw true,[]),cover (raw false,[]))
