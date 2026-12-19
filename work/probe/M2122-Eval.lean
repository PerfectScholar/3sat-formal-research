import ResidualAffinePrivateDenialControls

open CanonicalResidual
open CanonicalResidual.AffinePrivateDenialPair
open CanonicalResidual.AffinePrivateDenialPair.Controls

/-- info: (none, some true, none, some false) -/
#guard_msgs in
#eval (AffineDenialHullFeedback.decide compatible,AffinePrivateDenialPair.decide compatible,
  AffineDenialHullFeedback.decide opposing,AffinePrivateDenialPair.decide opposing)

/-- info: (3, none) -/
#guard_msgs in
#eval ((shrink sharedThree).length,finish sharedThree)

/-- info: (8, 2, 0, none, some true) -/
#guard_msgs in
#eval let closed := AffineDenialHullFeedback.close rawDemands
      (closed.2.length,(normalized closed.2).length,(shrink closed).length,
        AffineDenialHullFeedback.inspect closed,finish closed)
