import ResidualCyclicWindowAffineExteriorGateControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ExteriorGate.Controls (leftSide rightSide guarded pinned scanned originalComplete)

def main : IO Unit := do
  let s := guarded false
  for g in [leftSide,rightSide] do
    let counters := (ThreeBitBranch.axes s.1 g).map fun p =>
      let before := ThreeBitBranch.replies 0 s g p
      let after := ExteriorGate.report 0 s g p
      ((before.zip after).countP fun q => q.1.2.isNone && q.2.2.isNone,
        before.countP fun q => q.2.isNone)
    IO.println s!"guarded {repr g} = {repr (originalComplete s g,scanned s g,counters)}"
  for bad in [false,true] do
    let s := pinned bad
    let trace := scanned s leftSide
    let before := LiftedBranch.solveResidual 0 s
    let answer := ExteriorGate.solveResidual 0 s
    let accepted := (ExteriorGate.offer 0 s leftSide).map fun x => (x.1.length,x.2.length)
    IO.println s!"pinned {bad} = {repr (trace,accepted,before,answer)}"
    unless answer == some (!bad) do
      throw (IO.userError "unexpected decision after the exterior filter")
