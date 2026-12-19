import ResidualCyclicWindowAffineThreeBitBranchControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ThreeBitBranch.Controls (front unprunedCount conflicting wider allButZero holeSide)
open Marginal.Controls (threeDirections)

def main : IO Unit := do
  let inherited := (ThreeBitBranch.offer 0 threeDirections front).map fun s => (s.1.length,s.2.length)
  let after := ThreeBitBranch.solveResidual 0 threeDirections
  IO.println s!"prior fixed point = {repr (BranchClosure.solveResidual 0 threeDirections,unprunedCount threeDirections front,inherited,after)}"
  unless inherited == some (0,2) && after == some true do
    throw (IO.userError "unexpected inherited rank-three result")
  let bad := ThreeBitBranch.solveResidual 0 conflicting
  let reduced := (ThreeBitBranch.pick 0 (BranchClosure.run 0 conflicting).1).map fun s => (s.1.length,s.2.length)
  IO.println s!"conflict = {repr (BranchClosure.solveResidual 0 conflicting,reduced,bad)}"
  unless bad == some false do
    throw (IO.userError "unexpected conflict result")
  let wide := (ThreeBitBranch.offer 0 wider [0,1,2,6]).map fun s => (s.1.length,s.2.length)
  let seen := (ThreeBitBranch.axes allButZero.1 holeSide).map fun a =>
    let r := ThreeBitBranch.replies 0 allButZero holeSide a
    (ThreeBitBranch.Encoding.complete r,(ThreeBitBranch.Encoding.admitted r).length)
  let rejected := (ThreeBitBranch.offer 0 allButZero holeSide).isNone
  IO.println s!"three recycled names = {repr wide}"
  IO.println s!"one missing corner = {repr (seen,rejected)}"
  unless wide == some (3,4) && seen == some (true,7) && rejected do
    throw (IO.userError "unexpected parity-table result")
