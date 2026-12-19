import ResidualCyclicWindowAffineDirectedCapacityRecoveryControls

open Cslib.Logic.PL
open CanonicalResidual CanonicalResidual.PhaseJoin
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch (condition)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Controls (denied)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Controls

set_option compiler.extract_closed false in
@[noinline] def hiddenColor (n : Nat) (expected : Bool) : IO Unit := do
  let out ← IO.getStdout
  let s := mixed n
  let q := condition s denied
  let p := trial q
  let old := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.decideDenied s denied
  let before := (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.demands q).length
  let recovered := p.2.length
  let span := trialCovers p
  let answer := decideDenied s denied
  out.putStrLn s!"mixed color n={n} old={repr old} printed demands={before} recovered={recovered} complete={span} result={repr answer}"
  out.flush
  unless old.isNone && before == 1 && recovered == n && span && answer == some expected do
    throw (IO.userError "failed to recover the original color demand presentation")

set_option compiler.extract_closed false in
@[noinline] def matchedControl (extra : Bool) : IO Unit := do
  let out ← IO.getStdout
  let s := matched extra
  let q := condition s denied
  let p := trial q
  let recovered := p.2.length
  let span := trialCovers p
  let relaxedAnswer := WidePairSupport.Capacity.inspect (trialFormula p)
  let answer := decideDenied s denied
  let wanted := if extra then none else some true
  out.putStrLn s!"same ordinary frame extra={extra} recovered={recovered} complete={span} relaxed={repr relaxedAnswer} result={repr answer}"
  out.flush
  unless recovered == 3 && span == !extra && relaxedAnswer == some true && answer == wanted do
    throw (IO.userError "the implication check did not distinguish the extra even row")

def main (args : List String) : IO Unit :=
  if args == ["four"] then hiddenColor 4 false
  else if args == ["three"] then hiddenColor 3 true
  else if args == ["plain"] then matchedControl false
  else if args == ["extra"] then matchedControl true
  else throw (IO.userError "expected four, three, plain, or extra")
