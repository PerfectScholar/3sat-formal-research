import ResidualCyclicWindowAffineDirectedCapacityTransposedControls

open Cslib.Logic.PL
open CanonicalResidual CanonicalResidual.PhaseJoin
open AffineAbsorption (State)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Transposed
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Transposed.Controls
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Coverage.Controls (closedWheel openedWheel)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch (condition)

set_option compiler.extract_closed false in
@[noinline] def runFixture (label : String) (s : State) (count : Nat) (centre : Bool) (answer : Option Bool) : IO Unit := do
  let out ← IO.getStdout
  let q := condition s []
  let extra := learned q
  let pos := positions (q.1 ++ extra)
  let centres := [15,16,17].all fun v => pos.2.contains (AffineClauseLearning.pin (v,true))
  let seen := direct s
  out.putStrLn s!"{label}: learned={extra.length} affine live={pos.1} positive units={pos.2.length} centre forced={centres} result={repr seen}"
  out.flush
  unless extra.length == count && pos.1 && centres == centre &&
    pos.2.length == (if centre then 3 else 0) && seen == answer do
    throw (IO.userError "unexpected result from transposed exact-one rows")

def main (args : List String) : IO Unit :=
  if args == ["closed"] then runFixture "closed wheel" closedWheel 15 true (some false)
  else if args == ["opened"] then runFixture "opened rim" openedWheel 12 false none
  else if args == ["triangle-free"] then runFixture "triangle-free mixed core" triangleFreeCore 0 false none
  else throw (IO.userError "expected closed, opened, or triangle-free")
