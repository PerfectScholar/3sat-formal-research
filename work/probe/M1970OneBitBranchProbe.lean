import ResidualCyclicWindowAffineOneBitBranchControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open OneBitBranch.Controls (hub star)
open Marginal.Controls (threeDirections)

private def checkStar (bad : Bool) : IO Unit := do
  let s := star bad
  let entries := OneBitBranch.book 0 s
  let center := OneBitBranch.chooseCenter entries
  let arms := (OneBitBranch.withoutCenter entries hub).length
  let before := Seam.solveResidual 0 s
  let after := OneBitBranch.solveResidual 0 s
  IO.println s!"star conflict {bad} = {repr (center,arms,before,after)}"
  unless center == some hub && arms == 5 && before == none && after == some (!bad) do
    throw (IO.userError "unexpected one-bit branch verdict")

def main : IO Unit := do
  checkStar false
  checkStar true
  let missing := ((OneBitBranch.book 0 threeDirections).filter (fun x => x.2.isNone)).length
  let decision := OneBitBranch.solveResidual 0 threeDirections
  IO.println s!"two large sides = {repr (missing,decision)}"
  unless missing == 2 && decision == none do
    throw (IO.userError "unexpected decision for two large sides")
