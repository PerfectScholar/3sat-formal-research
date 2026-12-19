
import ResidualCyclicWindowRelativeBinaryArmParityBridgePairControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component
open Bridge
open Pair (tryRows basis strip pack)
open Pair.Controls (twoLinks redundancyCase redundant independentThree rankThree)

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
  timed "single row even" (fun _ => Bridge.solveResidual 0 (twoLinks false))
  timed "single row odd" (fun _ => Bridge.solveResidual 0 (twoLinks true))
  timed "automatic two rows even" (fun _ => Pair.solveResidual 0 (twoLinks false))
  timed "automatic two rows odd" (fun _ => Pair.solveResidual 0 (twoLinks true))
  timed "three nominal rank two" (fun _ =>
    let s := redundancyCase false
    let rs := redundant false
    (rs.length,(basis (strip s rs) rs).length,tryRows 0 s rs))
  timed "three nominal rank two odd" (fun _ => tryRows 0 (redundancyCase true) (redundant true))
  timed "rank three declined" (fun _ => tryRows 0 rankThree independentThree)
