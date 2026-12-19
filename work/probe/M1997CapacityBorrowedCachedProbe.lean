import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedControls

open Cslib.Logic.PL
open CanonicalResidual CanonicalResidual.PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed (Lit pinned)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Controls (closedCore openedCore)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached (projectRows overlay inspect direct)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch (condition)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed (recover)

set_option compiler.extract_closed false in
@[noinline] def comparePhase (isOpen : Bool) (p : Lit) : IO Unit := do
  let stdout ← IO.getStdout
  let s := if isOpen then openedCore else closedCore
  let q := condition s []
  let ms := recover q
  let cacheStart ← IO.monoMsNow
  let o := GuardImplicationTable.build q.2
  stdout.putStr s!"opened={isOpen} pin={p.1} base_rows={o.2.length}"
  let before ← IO.monoMsNow
  let newResult := inspect o ms p
  stdout.putStr s!" shared={newResult}"
  let cachedMs ← IO.monoMsNow
  let oldResult := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.inspect q.2 ms p
  stdout.putStr s!" old={oldResult}"
  let oldMs ← IO.monoMsNow
  let some extra := projectRows (o,p) ms
    | throw (IO.userError "witness plans did not merge")
  let activeVertices := (overlay o ([p] :: extra)).1.length
  let fullVertices := (GuardImplicationTable.vertices (pinned q.2 p ++ extra)).length
  let wanted := if isOpen then 10 else 22
  stdout.putStrLn s!" vertices={activeVertices}/{fullVertices} rows={extra.length} base_ms={before-cacheStart} cached_ms={cachedMs-before} baseline_ms={oldMs-cachedMs}"
  stdout.flush
  unless newResult == oldResult && newResult == !isOpen && activeVertices == wanted && fullVertices == 66 do
    throw (IO.userError "unexpected projection or disagreement")

set_option compiler.extract_closed false in
@[noinline] def checkEntry (isOpen : Bool) : IO Unit := do
  let stdout ← IO.getStdout
  let s := if isOpen then openedCore else closedCore
  let before ← IO.monoMsNow
  let answer := direct s
  stdout.putStr s!"opened={isOpen} direct={repr answer}"
  let after ← IO.monoMsNow
  stdout.putStrLn s!" elapsed_ms={after-before}"
  stdout.flush
  unless answer == (if isOpen then none else some false) do throw (IO.userError "unexpected cached direct result")

def main (args : List String) : IO Unit :=
  if args == ["closed-phase"] then comparePhase false (30,true)
  else if args == ["opened-phase"] then comparePhase true (32,true)
  else if args == ["closed-full"] then checkEntry false
  else if args == ["opened-full"] then checkEntry true
  else throw (IO.userError "expected a phase or full control")
