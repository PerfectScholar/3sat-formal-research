import ResidualCyclicWindowAffineMarginalInterfaceControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open Marginal.Controls

private def checkMatched (rightLast odd : Bool) : IO Unit := do
  let s := matched rightLast odd
  let prior := Pair.solveResidual 0 s
  let rank := (Marginal.interfaceRows s).length
  let answer := Marginal.solveResidual 0 s
  let expected := if rightLast then none else some (!odd)
  IO.println s!"matched right-last {rightLast}, odd {odd} = {repr (prior,rank,answer)}"
  unless prior == expected && rank == 2 && answer == some (!odd) do
    throw (IO.userError "matched residual returned an unexpected trace")

def main : IO Unit := do
  checkMatched false false
  checkMatched false true
  checkMatched true false
  checkMatched true true
  let rank := (Marginal.interfaceRows threeDirections).length
  let answer := Marginal.solveResidual 0 threeDirections
  IO.println s!"three necessary directions = {repr (rank,answer)}"
  unless rank == 3 && answer == none do
    throw (IO.userError "rank-three residual returned an unexpected trace")
