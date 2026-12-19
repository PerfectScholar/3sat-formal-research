import ResidualAffineDenialOrbitLocalBinaryFeedback
import ResidualHornPairLinearFixtures

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback

open Cslib.Logic.PL

private def stage (f : CNF Nat) : Bool :=
  scheduled f [(0,2),(1,2),(1,28),(19,21)] [(0,1)]

/-- info: true -/
#guard_msgs in
#eval stage HornPair.exampleUnsat

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback
