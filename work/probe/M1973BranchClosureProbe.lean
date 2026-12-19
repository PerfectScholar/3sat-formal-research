import ResidualCyclicWindowAffineBranchClosureControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BranchClosure
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BranchClosure.Controls (relay traceAt)
open Marginal.Controls (threeDirections)

def main : IO Unit := do
  for bad in [false,true] do
    let s := relay bad
    let states := [0,1,2,3].map (traceAt s)
    let ranks := states.map fun p => (CutStream.cutRows p.1.1 [2,3,4,5]).length
    let counts := states.map fun p => p.1.2.length
    let sealed := (BranchClosure.update 0 (BranchClosure.names s) (BranchClosure.run 0 s).1).isNone
    let old := TwoBitContraction.solveResidual 0 s
    let answer := BranchClosure.solveResidual 0 s
    IO.println s!"relay conflict {bad} = {repr (ranks,counts,old,answer,sealed)}"
    unless ranks.take 2 == [4,2] && counts == [8,7,4,0] && old == none &&
        answer == some (!bad) && sealed do
      throw (IO.userError "unexpected relay closure")
  let stopped := BranchClosure.run 0 threeDirections
  let fallback := BranchClosure.solveResidual 0 threeDirections
  IO.println s!"rank-three fixed point = {repr (stopped.1.2.length,fallback)}"
  unless stopped.1.2 == threeDirections.2 && fallback == none do
    throw (IO.userError "unexpected rank-three result")
