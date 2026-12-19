import ResidualAffineDenialOrbitCollectiveCoverControls
import ResidualAffineCoverSlackClosureAgenda

open CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit (cover)
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.CollectiveCover.Controls
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells

/-- info: (some true, some true, false, true) -/
#guard_msgs in
#eval (cover ([[(0,true),(1,true)],[(0,true),(2,true)],[(1,true),(2,false)]],[]),
  CollectiveCover.run KeyCover.Controls.collective,
  CollectiveCover.certified (point,triangle false),CollectiveCover.certified (point,withNoise))
