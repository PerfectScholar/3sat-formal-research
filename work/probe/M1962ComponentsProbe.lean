
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeComponentsControls
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeOrientationControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths
open Orientation.Component (tryCNF)
open Orientation.Component.Controls (view separated linked blocked bankCounts)

private def timed {α : Type} [Repr α] (label : String) (action : Unit → α) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s!"Started {label}"
  out.flush
  let start ← IO.monoMsNow
  let result := reprStr (action ())
  let stop ← IO.monoMsNow
  out.putStrLn s!"{label} = {result} ({stop-start} ms)"
  out.flush

def main : IO Unit := do
  timed "separated banks" (fun _ => bankCounts separated)
  timed "separated global cap 1" (fun _ => Boundary.finish 1 (view separated false))
  timed "separated component cap 1" (fun _ => tryCNF 1 separated)
  timed "linked banks" (fun _ => bankCounts linked)
  timed "linked component cap 1" (fun _ => tryCNF 1 linked)
  timed "blocked component cap 1" (fun _ => tryCNF 1 blocked)
  let previous := Boundary.Controls.additionalTargetPin
  timed "historical component verdict" (fun _ => Orientation.Component.attempt 1 previous)
