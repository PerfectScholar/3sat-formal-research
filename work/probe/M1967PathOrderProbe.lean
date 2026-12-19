import ResidualCyclicWindowAffinePathOrderControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open PathOrder.Controls
open CutStream.Controls (chain)

private def checkChain (bad : Bool) : IO Unit := do
  let s := chain true bad
  let before := CutStream.solveResidual 0 s
  let rs := suggestedRanks s
  let after := PathOrder.solveResidual 0 s
  IO.println s!"scrambled endpoint conflict {bad} = {repr ((linkView s).length,rs,before,after)}"
  unless (linkView s).length == 3 && rs == some [0,1,1,1,0] && before == none && after == some (!bad) do
    throw (IO.userError "unexpected path reconstruction answer")

private def checkThird (extra : Bool) : IO Unit := do
  let s := hiddenThird extra
  let ls := (linkView s).length
  let accepted := coverage s
  let decision := PathOrder.solveResidual 0 s
  let expected : Option Bool := if extra then none else some true
  IO.println s!"extra three-component condition {extra} = {repr (ls,accepted,decision)}"
  unless ls == 3 && accepted == !extra && decision == expected do
    throw (IO.userError "unexpected reconstruction test")

def main : IO Unit := do
  checkChain false
  checkChain true
  checkThird false
  checkThird true
