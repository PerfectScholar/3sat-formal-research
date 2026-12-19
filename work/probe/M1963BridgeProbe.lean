
import ResidualCyclicWindowRelativeBinaryArmParityBridgeControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component
open Bridge (without supportCount rowOrder)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open Bridge.Controls (spanning firstAnswer)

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
  timed "three groups even" (fun _ => firstAnswer 0 (spanning false))
  timed "three groups odd" (fun _ => firstAnswer 0 (spanning true))
  timed "linked candidate order" (fun _ =>
    let q := Joint.normalized (Controls.view Controls.linked false)
    (rowOrder q.1).filterMap fun e =>
      let count := supportCount e (Joint.groups (without q e))
      if 2 ≤ count then some (e.vars,e.rhs,count) else none)
  timed "linked first bridge cap 1" (fun _ => firstAnswer 1 (Controls.view Controls.linked false))
  timed "linked new cap 1" (fun _ => Bridge.tryCNF 1 Controls.linked)
  timed "linked prior cap 1" (fun _ => tryCNF 1 Controls.linked)
