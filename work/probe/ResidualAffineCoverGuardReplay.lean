import ResidualAffineCoverGuardControls

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRelativeBasis (select)

set_option maxRecDepth 12000
set_option maxHeartbeats 0

/-- info: (1, true, true, false) -/
#guard_msgs in
#eval ((select [] (guard [] firstPair)).length,
  XORSAT.solve (firstPair.1 ++ firstPair.2),
  impossible (cycle true) (guard [] firstPair),
  impossible ([],[firstPair.1,firstPair.2]) (guard [] firstPair))

/-- info: (none, none, some false, some true) -/
#guard_msgs in
#eval (AffineCoverClosure.run (cycle true), AffineCoverClosure.run (cycle false),
  run (cycle true), run (cycle false))

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Controls
