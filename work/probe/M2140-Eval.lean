
import ResidualAffineDenialOrbitPeriodReclassifyControls
import ResidualAffineCoverSlackClosureAgenda

open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient.Reclassify.Controls (raw)
open CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit (cover)

/-- info: (some true, some false) -/
#guard_msgs in
#eval (cover (raw 1 true,[]),cover (raw 1 false,[]))
