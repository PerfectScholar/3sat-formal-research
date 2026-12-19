
import ResidualAffineDenialOrbitPeriodQuotientControls
import ResidualAffineCoverSlackClosureAgenda

open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ParityObservation (raw oneParity)
open CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit (cover)

/-- info: (some true, some false) -/
#guard_msgs in
#eval (cover (raw 4 (oneParity 4),[]),cover (raw 4 (!(oneParity 4)),[]))
