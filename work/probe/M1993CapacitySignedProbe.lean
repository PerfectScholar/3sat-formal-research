import ResidualCyclicWindowAffineDirectedCapacitySignedControls

open Cslib.Logic.PL
open CanonicalResidual CanonicalResidual.PhaseJoin
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch (condition)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Controls (denied)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Controls (matched)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Controls

set_option compiler.extract_closed false in
@[noinline] def matchedControl (extra : Bool) : IO Unit := do
  let out ← IO.getStdout
  let s := matched extra
  let p := trial (condition s denied)
  let old := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.decideDenied s denied
  let answer := decideDenied s denied
  let complete := trialCovers p
  let checkRow := p.2.contains [(13,false),(14,true)]
  out.putStrLn s!"same ordinary frame extra={extra} old={repr old} signed demands={p.2.length} complete={complete} recovered equality={checkRow} result={repr answer}"
  out.flush
  let previous := if extra then none else some true
  let expected := if extra then some false else some true
  unless old == previous && p.2.length == (if extra then 4 else 3) && complete && checkRow == extra && answer == expected do
    throw (IO.userError "the signed route did not recover the lost equality")

set_option compiler.extract_closed false in
@[noinline] def homogeneousControl (remove : Bool) : IO Unit := do
  let out ← IO.getStdout
  let s := homogeneous remove
  let p := trial (condition s [])
  let old := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.decideDenied s []
  let answer := direct s
  let complete := trialCovers p
  let checkRow := p.2.contains [(1,true),(2,true),(3,false)]
  out.putStrLn s!"homogeneous board edge removed={remove} old={repr old} signed demands={p.2.length} complete={complete} recovered complement={checkRow} result={repr answer}"
  out.flush
  let expected := if remove then none else some true
  unless old.isNone && p.2.length == (if remove then 0 else 1) && complete == !remove &&
    checkRow == !remove && answer == expected do
    throw (IO.userError "one missing exclusion should prevent this signed presentation")

def main (args : List String) : IO Unit :=
  if args == ["plain"] then matchedControl false
  else if args == ["extra"] then matchedControl true
  else if args == ["linked"] then homogeneousControl false
  else if args == ["missing"] then homogeneousControl true
  else throw (IO.userError "expected plain, extra, linked, or missing")
