import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisControls

open Cslib.Logic.PL
open CanonicalResidual CanonicalResidual.PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis (synthesize rules chooseModel projectRows inspect direct)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Controls
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Controls (positiveState gate)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch (condition)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed (recover)

set_option compiler.extract_closed false in
@[noinline] def runFixed : IO Unit := do
  let solution := synthesize localContext localSeeds
  let impossible := chooseModel (rules impossibleContext impossibleSeeds)
  IO.println s!"fixed feasible={solution.isSome} impossible={impossible.isNone}"
  unless solution.isSome && impossible.isNone do throw (IO.userError "unexpected fixed-choice decision")

set_option compiler.extract_closed false in
@[noinline] def runPhase : IO Unit := do
  let o := GuardImplicationTable.build candidateFrame
  let p := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.prepare (o,gate) controlDemands
  let selected := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.plans p
  let before := (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.projectRows (o,gate) controlDemands).isSome
  let after := (projectRows (o,gate) controlDemands).isSome
  let oldHit := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.inspect o controlDemands gate
  let newHit := inspect o controlDemands gate
  IO.println s!"phase plans={selected.length} prior_projection={before} synthesized_projection={after} prior_refutes={oldHit} synthesized_refutes={newHit}"
  unless selected.length == 4 && !before && after && !oldHit && newHit do
    throw (IO.userError "unexpected choice-synthesis projection")

set_option compiler.extract_closed false in
@[noinline] def runState (positive : Bool) : IO Unit := do
  let s := if positive then positiveState else candidateState
  let q := condition s []
  let ms := recover q
  let out ← IO.getStdout
  out.putStrLn s!"positive={positive} recovered={repr ms}"
  out.flush
  let before := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.direct s
  out.putStrLn s!"positive={positive} prior={repr before}"
  out.flush
  let after := direct s
  out.putStrLn s!"positive={positive} synthesized={repr after}"
  out.flush
  unless before == none && after == (if positive then none else some false) do
    let dead := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.reports (GuardImplicationTable.build q.2) ms
    out.putStrLn s!"prior_refuted={repr dead}"
    throw (IO.userError "unexpected result from the mixed-state entry")

def main (args : List String) : IO Unit :=
  if args == ["fixed"] then runFixed
  else if args == ["phase"] then runPhase
  else if args == ["closed"] then runState false
  else if args == ["positive"] then runState true
  else throw (IO.userError "expected fixed, phase, closed, or positive")
