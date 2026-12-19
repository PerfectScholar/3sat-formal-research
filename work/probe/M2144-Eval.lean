import ResidualAffineDenialOrbitAffineComplementFeedbackControls
import ResidualAffineCoverSlackClosureAgenda

open CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit (cover)
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Feedback.Controls (raw)

/-- info: (some true, some true) -/
#guard_msgs in
#eval (cover (raw true,[]),cover (raw false,[]))
