import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableControls

open Cslib.Logic.PL
open CanonicalResidual CanonicalResidual.PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached (prepare plans)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable (projectRows inspect direct together)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Controls
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch (condition)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed (recover)

set_option compiler.extract_closed false in
@[noinline] def runLocal : IO Unit := do
  let o := GuardImplicationTable.build hiddenConflict
  let reopened := GuardImplicationTable.build restored
  let before := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.together (o,gate) pair.1 pair.2
  let after := together (o,gate) pair.1 pair.2
  let real := together (reopened,gate) pair.1 pair.2
  IO.println s!"local prior={before} guarded={after} restored_collision={real}"
  unless !before && after && !real do throw (IO.userError "unexpected local compatibility results")

set_option compiler.extract_closed false in
@[noinline] def runPhase : IO Unit := do
  let o := GuardImplicationTable.build crossed
  let selected := plans (prepare (o,gate) demands)
  let before := (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.projectRows (o,gate) demands).isSome
  let after := (projectRows (o,gate) demands).isSome
  let oldHit := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.inspect o demands gate
  let newHit := inspect o demands gate
  IO.println s!"phase plans={selected.length} prior_projection={before} guarded_projection={after} prior_refutes={oldHit} guarded_refutes={newHit}"
  unless selected.length == 4 && !before && after && !oldHit && newHit do
    throw (IO.userError "unexpected witness projection from the crossed example")

set_option compiler.extract_closed false in
@[noinline] def runState (positive : Bool) : IO Unit := do
  let s := if positive then positiveState else closedState
  let q := condition s []
  let ms := recover q
  let out ← IO.getStdout
  out.putStrLn s!"positive={positive} recovered={repr ms}"
  out.flush
  let before := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.direct s
  out.putStrLn s!"positive={positive} prior={repr before}"
  out.flush
  let after := direct s
  out.putStrLn s!"positive={positive} guarded={repr after}"
  out.flush
  unless before == none && after == (if positive then none else some false) do
    let oracle := GuardImplicationTable.build q.2
    let dead := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.reports oracle ms
    out.putStrLn s!"prior_refuted={repr dead}"
    out.flush
    throw (IO.userError "unexpected result from the mixed-state entry")

def main (args : List String) : IO Unit :=
  if args == ["local"] then runLocal
  else if args == ["phase"] then runPhase
  else if args == ["closed"] then runState false
  else if args == ["positive"] then runState true
  else throw (IO.userError "expected local, phase, closed, or positive")
