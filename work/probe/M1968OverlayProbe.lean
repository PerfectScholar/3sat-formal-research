import ResidualCyclicWindowAffineHigherOverlayControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open Overlay.Controls
open PathOrder.Controls (hiddenThird)

private def checkHidden (extra : Bool) : IO Unit := do
  let s := hiddenThird extra
  let count := (Overlay.higher s).length
  let before := PathOrder.solveResidual 0 s
  let after := Overlay.solveResidual 0 s
  IO.println s!"three-component condition {extra} = {repr (count,before,after)}"
  unless count == extra.toNat && before == (if extra then none else some true) && after == some (!extra) do
    throw (IO.userError "unexpected result for the omitted condition")

private def checkBatch (interleave bad : Bool) : IO Unit := do
  let s := tripleBatch interleave bad
  let count := (Overlay.higher s).length
  let ranks := preparedRanks s
  let result := Overlay.solveResidual 0 s
  IO.println s!"three rows interleaved {interleave}, conflict {bad} = {repr (count,ranks,result)}"
  unless count == 3 && result == (if interleave then none else some (!bad)) do
    throw (IO.userError "unexpected batch result")

def main : IO Unit := do
  checkHidden false
  checkHidden true
  checkBatch false false
  checkBatch false true
  checkBatch true false
  checkBatch true true
