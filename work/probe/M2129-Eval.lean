import ResidualAffineCoverSlackClosureControls

open Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineCoverSlackHull.Closure
open AffineCoverSlackHull.Closure.Controls

set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

/-- info: (none, none) -/
#guard_msgs in
#eval (AffineCoverSlackHull.run (positive 7),AffineCoverSlackHull.run (negative 7))

/-- info: (1, 2, 2, none, some true) -/
#guard_msgs in
#eval let q := positive 7
      let p := AffineCoverBranchHull.plan q
      let first := rounds q 1
      let next := advance p first
      let fixed := advance p next
      (first.length,next.length,fixed.length,solveReduced (first,q.2),solveReduced (next,q.2))

/-- info: (1, 3, 3, true, none, some false) -/
#guard_msgs in
#eval let q := negative 7
      let p := AffineCoverBranchHull.plan q
      let first := rounds q 1
      let next := advance p first
      let fixed := advance p next
      (first.length,next.length,fixed.length,XORSAT.solve first,
       solveReduced (first,q.2),solveReduced (next,q.2))
