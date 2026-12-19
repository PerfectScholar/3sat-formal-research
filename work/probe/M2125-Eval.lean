import ResidualAffineCoverTwoParentsControls
import ResidualAffineCoverTwoParentsAgenda

open CanonicalResidual
open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineCoverTwoParents
open AffineCoverTwoParents.Controls

/-- info: (none, none, some true, some false, none) -/
#guard_msgs in
#eval (AffineCoverLeaf.run positive,AffineCoverLeaf.run negative,
       run positive,run negative,run wideNeighborhood)

/-- info: (0, 8, 0, 9) -/
#guard_msgs in
#eval let a := sweep positive
      let b := sweep negative
      (a.1.2.length,a.2.length,b.1.2.length,b.2.length)

/-- info: (false, true) -/
#guard_msgs in
#eval ((AffineCoverLeaf.parent parentContext).isSome,(pickParents parentContext).isSome)

/-- info: (some false, some false) -/
#guard_msgs in
#eval (AffineCoverLeaf.run AffineCoverBranchHull.Controls.cube,
       run AffineCoverBranchHull.Controls.cube)

/-- info: (some true, some false) -/
#guard_msgs in
#eval (AffinePrivateDenialPair.TwoParentExit.cover ([],positive.2),
       AffinePrivateDenialPair.TwoParentExit.cover ([],negative.2))
