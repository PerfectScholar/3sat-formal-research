import ResidualCyclicWindowAffineLocalRebaseControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase.Controls

def main : IO Unit := do
  let old := PartialJoin.Controls.fixture false false
  let g := PartialJoin.Controls.side false false
  let change := rankChange old g
  IO.println s!"prior guarded fixture ranks={repr change}"
  unless change == (3,1) do
    throw (IO.userError "unexpected reduction on guarded fixture")
  for n in [4,6] do
    let s := coupled n false
    let g := side n
    let (before,after) := rankChange s g
    IO.println s!"chain width={n} before={before} after={after}"
    unless (before,after) == (n,1) do
      throw (IO.userError "unexpected equality-chain rank")
  let sat := pick 1 0 (coupled 2 false)
  let unsat := pick 1 0 (coupled 4 true)
  IO.println s!"untwisted width=2 automatic={repr sat}"
  IO.println s!"twisted width=4 automatic={repr unsat}"
  unless sat == some true && unsat == some false do
    throw (IO.userError "unexpected automatic verdict")
