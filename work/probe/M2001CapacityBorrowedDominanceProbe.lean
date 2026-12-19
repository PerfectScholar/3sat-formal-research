import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceControls

open Cslib.Logic.PL
open CanonicalResidual CanonicalResidual.PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance (elect inspect direct winner)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.Controls
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Controls (gate positiveState)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch (condition)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed (recover)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed (witness)

set_option compiler.extract_closed false in
@[noinline] def runPhase : IO Unit := do
  let o := GuardImplicationTable.build expanded
  let p := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.prepare (o,gate) fullDemands
  let seeds := (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.plans p).dedup
  let chosen := elect p seeds
  let before := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.inspect o fullDemands gate
  let after := inspect o fullDemands gate
  let names := chosen.map witness
  IO.println s!"phase plans={seeds.length} old_refutes={before} elected_refutes={after} witnesses={repr names}"
  unless !before && after && names.contains alternate do throw (IO.userError "unexpected witness election phase")

set_option compiler.extract_closed false in
@[noinline] def runIncomparable : IO Unit := do
  let ok := winner switchPosition switchPeers [useProxy,useAlternate]
  IO.println s!"incomparable winner={ok.isSome}"
  unless ok.isNone do throw (IO.userError "the incompatible profiles must retain both alternatives")

set_option compiler.extract_closed false in
@[noinline] def runState (positive : Bool) : IO Unit := do
  let s := if positive then positiveState else closedState
  let q := condition s []
  let ms := recover q
  let out ← IO.getStdout
  out.putStrLn s!"positive={positive} recovered={repr ms}"
  out.flush
  let before := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.direct s
  out.putStrLn s!"positive={positive} prior={repr before}"
  out.flush
  let after := direct s
  out.putStrLn s!"positive={positive} elected={repr after}"
  out.flush
  unless before == none && after == (if positive then none else some false) do
    let dead := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.reports (GuardImplicationTable.build q.2) ms
    out.putStrLn s!"prior_refuted={repr dead}"
    out.flush
    throw (IO.userError "unexpected result from the mixed-state entry")

def main (args : List String) : IO Unit :=
  if args == ["phase"] then runPhase
  else if args == ["incomparable"] then runIncomparable
  else if args == ["closed"] then runState false
  else if args == ["positive"] then runState true
  else throw (IO.userError "expected phase, incomparable, closed, or positive")
