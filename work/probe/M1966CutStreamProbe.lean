import ResidualCyclicWindowAffineCutStreamControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CutStream.Controls

private def checkChain (scramble bad : Bool) : IO Unit := do
  let s := chain scramble bad
  let globalRank := (Marginal.interfaceRows s).length
  let cutRanks := ranks s
  let prior := Marginal.solveResidual 0 s
  let answer := CutStream.solveResidual 0 s
  let expected := if scramble then none else some (!bad)
  IO.println s!"chain scramble {scramble}, endpoint conflict {bad} = {repr (globalRank,cutRanks,prior,answer)}"
  unless globalRank == 3 && prior == none && answer == expected do
    throw (IO.userError "unexpected chain answer")

def main : IO Unit := do
  checkChain false false
  checkChain false true
  checkChain true false
  checkChain true true
