import ResidualCyclicWindowAffinePartialJoinControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PartialJoin
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PartialJoin.Controls

def main : IO Unit := do
  let g := side false false
  let s := fixture false false
  let p := prepare s g
  for w in agenda 3 p.2 do
    let l := leftReply 0 p w
    let r := rightReply 0 p w
    IO.println s!"word={repr w} left={repr l} right={repr r} meet={repr (meet (l,r))}"
  for bad in [false,true] do
    let ans := pick 3 0 (fixture bad false)
    IO.println s!"rank3 automatic bad={bad} answer={repr ans}"
    unless ans == some (!bad) do
      throw (IO.userError "unexpected rank-three decision")
  let extra := fixture false true
  let g4 := side false true
  let below := offer 3 0 extra g4
  let hit := offer 4 0 extra g4
  IO.println s!"rank4 selected cut cap3={repr below} cap4={repr hit}"
  unless below.isNone && hit == some true do
    throw (IO.userError "unexpected rank-four decision")
