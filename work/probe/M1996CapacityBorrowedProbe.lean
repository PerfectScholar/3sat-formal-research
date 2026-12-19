import ResidualCyclicWindowAffineDirectedCapacityBorrowedControls

open Cslib.Logic.PL
open CanonicalResidual CanonicalResidual.PhaseJoin
open AffineAbsorption (State)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Controls
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch (condition)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed (recover)

set_option compiler.extract_closed false in
@[noinline] def runHub (isOpen : Bool) : IO Unit := do
  let out ← IO.getStdout
  let s := if isOpen then openedCore else closedCore
  let q := condition s []
  let ms := recover q
  let hub : Clause Nat := [(30,true),(31,true),(32,true)]
  unless ms.contains hub do throw (IO.userError "hub row not recovered")
  for l in hub do
    let position := prepare (pinned q.2 l) ms
    let chosen := plans position
    let checks := chosen.all fun w => chosen.all (together position.1 w)
    let refused := inspect q.2 ms l
    out.putStrLn s!"opened={isOpen} hub={l.1} targets={position.2.1.length} witnesses={position.2.2.length} plans={chosen.length} simultaneous={checks} refuted={refused} removed={repr (chosen.map dropped)}"
    out.flush
    unless isOpen || refused do throw (IO.userError "closed phase was not refuted")
    unless !isOpen || l.1 != 32 || !refused do throw (IO.userError "witnessed open phase was refuted")

set_option compiler.extract_closed false in
@[noinline] def runFull (isOpen : Bool) : IO Unit := do
  let out ← IO.getStdout
  let s := if isOpen then openedCore else closedCore
  out.putStrLn s!"running direct on opened={isOpen}"
  out.flush
  let answer := direct s
  out.putStrLn s!"opened={isOpen} direct={repr answer}"
  out.flush
  let expected : Option Bool := if isOpen then none else some false
  unless answer == expected do throw (IO.userError "unexpected direct result")

def main (args : List String) : IO Unit :=
  if args == ["closed"] then runHub false
  else if args == ["opened"] then runHub true
  else if args == ["full-closed"] then runFull false
  else if args == ["full-opened"] then runFull true
  else throw (IO.userError "expected closed, opened, full-closed or full-opened")
