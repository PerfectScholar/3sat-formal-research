import ResidualCyclicWindowAffineDirectedCapacityCoverageControls

open Cslib.Logic.PL
open CanonicalResidual CanonicalResidual.PhaseJoin
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed (trial trialCovers decideOn)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Coverage
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Coverage.Controls

set_option compiler.extract_closed false in
@[noinline] def replayWheel (opened : Bool) : IO Unit := do
  let out ← IO.getStdout
  let s := if opened then openedWheel else closedWheel
  let p := trial s
  let covered := trialCovers p
  let width := isThree (render p)
  let verdict := decideOn s
  out.putStrLn s!"wheel rim edge removed={opened} signed demands={p.2.length} complete={covered} compiled width at most three={width} signed result={repr verdict}"
  out.flush
  unless p.2.length == 6 && covered && width && verdict.isNone do
    throw (IO.userError "the admitted wheel comparison changed")

def main (args : List String) : IO Unit :=
  if args == ["closed"] then replayWheel false
  else if args == ["opened"] then replayWheel true
  else throw (IO.userError "expected closed or opened")
