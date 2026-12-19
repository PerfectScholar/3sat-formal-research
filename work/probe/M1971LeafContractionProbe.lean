import ResidualCyclicWindowAffineLeafContractionControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open LeafContraction.Controls (doubleHub leftHub rightHub chosen replayStage)
open Marginal.Controls (threeDirections)

private def checkDouble (bad : Bool) : IO Unit := do
  let s := doubleHub bad
  let old := OneBitBranch.solveResidual 0 s
  let steps := [0,1,2,3,4,5,6]
  let ranks := steps.map fun n =>
    let rs := (replayStage 0 s n).1.1
    ((CutStream.cutRows rs leftHub).length,(CutStream.cutRows rs rightHub).length)
  let order := steps.map (chosen s)
  let remaining := (LeafContraction.close 0 s).1.2.length
  let answer := LeafContraction.solveResidual 0 s
  IO.println s!"two hubs conflict {bad} = {repr (old,ranks,remaining,answer)}"
  IO.println s!"contraction choices conflict {bad} = {repr order}"
  unless old == none && ranks == [(3,3),(3,2),(3,1),(2,1),(1,1),(0,0),(0,0)] &&
      order == [some [9],some [8],some [7],some [6],some rightHub,some leftHub,none] &&
      remaining == 0 && answer == some (!bad) do
    throw (IO.userError "unexpected two-hub contraction result")

def main : IO Unit := do
  checkDouble false
  checkDouble true
  let state := LeafContraction.close 0 threeDirections
  let answer := LeafContraction.solveResidual 0 threeDirections
  IO.println s!"rank-three stop = {repr (state.2,state.1.2.length,answer)}"
  unless state.2 && state.1.2 == threeDirections.2 && answer == none do
    throw (IO.userError "unexpected decision for the rank-three stopping case")
