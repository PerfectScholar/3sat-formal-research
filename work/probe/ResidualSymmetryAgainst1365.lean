import ResidualSameScopeBinaryLeafSolve
import ResidualSymmetryAgainst480

namespace ResidualSymmetryAgainst1365

open Cslib.Logic.PL
open CanonicalResidual.SameScopeTrim.BinaryClosure
open ResidualSymmetryAgainst480

theorem cases_have_no_binary_scaffold_or_first_leaf :
    scaffold (tables case1) = [] ∧ Leaf.pick (tables case1) = none ∧
      scaffold (tables case4) = [] ∧ Leaf.pick (tables case4) = none := by
  decide +kernel

/-- info: [(4, 4, none), (8, 8, none)] -/
#guard_msgs in
#eval [case1,case4].map fun f =>
  let fixed := close (tables f)
  (fixed.length,(Leaf.peel fixed).length,Leaf.solvePrepared fixed)

end ResidualSymmetryAgainst1365

