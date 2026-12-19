import ResidualCyclicWindowAffineZeroSeamsControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open Seam.Controls (mixedBatch)
open Overlay.Controls (tripleBatch preparedRanks)
open Marginal.Controls (threeDirections)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

private def checkBatch (mixed bad : Bool) : IO Unit := do
  let s := if mixed then mixedBatch bad else tripleBatch true bad
  let raw := (Joint.groups (Seam.frame s)).map List.length
  let actual := (Seam.regions s).map List.length
  let previous := Overlay.solveResidual 0 s
  let decision := Seam.solveResidual 0 s
  IO.println s!"batch mixed {mixed}, conflict {bad} = {repr (raw,actual,previous,decision)}"
  let localRanks := ((Seam.packets s).drop 1).map preparedRanks
  unless raw == (if mixed then [9] else [3,3,3]) && actual == [3,3,3] &&
      localRanks == List.replicate 3 (some [0,1,1,0]) && previous == none && decision == some (!bad) do
    throw (IO.userError s!"unexpected batch result, local ranks {repr localRanks}")

def main : IO Unit := do
  checkBatch false false
  checkBatch false true
  checkBatch true false
  checkBatch true true
  let actual := (Seam.regions threeDirections).map List.length
  let decision := Seam.solveResidual 0 threeDirections
  IO.println s!"coupled three directions = {repr (actual,decision)}"
  unless actual == [6] && decision == none do
    throw (IO.userError "unexpected coupled case")
