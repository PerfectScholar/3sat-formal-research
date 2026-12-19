import ResidualBinaryTorsoTwoCutEarlyNative
import ResidualSymmetryAgainst480

open CanonicalResidual.BinaryTorsoPath.TwoCut
open ResidualSymmetryAgainst480

/-- info: (some true, some true) -/
#guard_msgs in
#eval (Early.solve case1, Early.solve case4)
