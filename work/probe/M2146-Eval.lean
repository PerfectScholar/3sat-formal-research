import ResidualAffineDenialOrbitPairHullControls
import ResidualAffineCoverSlackClosureAgenda

open CanonicalResidual.AffinePrivateDenialPair
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairHull.Controls
  (point target family raw)

/-- info: (none, none, false, false) -/
#guard_msgs in
#eval (Partial.run (point,family true), Partial.run (point,family false),
  CollectiveCover.certified (point,family true), CollectiveCover.certified (point,family false))

/-- info: (some false, none) -/
#guard_msgs in
#eval (PairHull.run (point,family true),PairHull.run (point,family false))

/-- info: (false, true) -/
#guard_msgs in
#eval let p : CollectiveCover.Work := ([],target :: family true)
  (CollectiveCover.testWith CollectiveCover.partialCheck p target point.2,
    CollectiveCover.testWith CollectiveCover.pairCheck p target point.2)

/-- info: (some false, some true, some false, some true) -/
#guard_msgs in
#eval (CollectiveCover.partialFinish (BranchHullExit.encode (raw true,[])),
  CollectiveCover.partialFinish (BranchHullExit.encode (raw false,[])),
  SlackClosureExit.cover (raw true,[]),SlackClosureExit.cover (raw false,[]))
