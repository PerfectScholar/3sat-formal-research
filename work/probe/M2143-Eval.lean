import ResidualAffineDenialOrbitAffineComplementControls
import ResidualAffineCoverSlackClosureAgenda

open CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit (cover)
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Controls (raw)

/-- info: (some true, some true) -/
#guard_msgs in
#eval (cover (raw false,[]),cover (raw true,[]))
