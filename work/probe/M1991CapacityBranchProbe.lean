import ResidualCyclicWindowAffineDirectedCapacityBranchControls

open Cslib.Logic.PL
open CanonicalResidual CanonicalResidual.PhaseJoin
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Controls

set_option compiler.extract_closed false in
@[noinline] def colorControl (n : Nat) (expected : Bool) : IO Unit := do
  let out ← IO.getStdout
  let s := base (guarded n) focus
  let q := condition s denied
  if n == 4 then
    let rows := s.1 ++ CanonicalResidual.PhaseJoin.AffineClauseVolume.deny denied
    let hiddenLast := AffineAbsorption.hidden ((rows,s.2),[]) ++ denied.map Prod.fst
    let last := (AffineRows.project rows hiddenLast,q.2)
    let oldCount := (demands last).length
    let oldGate := ready last
    out.putStrLn s!"guarded color with pins appended: demands={oldCount} gate={oldGate}"
    out.flush
    unless oldCount == 1 && !oldGate do
      throw (IO.userError "the demand-mixing comparison changed")
  let relaxedCNF := relaxed q
  let demandCount := (demands q).length
  let gate := ready q
  let oldRejected := WidePairSupport.rejects relaxedCNF
  let answer := decideDenied s denied
  out.putStrLn s!"guarded color n={n} demands={demandCount} gate={gate} prior wide rejected={oldRejected} result={repr answer}"
  out.flush
  unless demandCount == n && gate && !oldRejected && answer == some expected do
    throw (IO.userError "the conditioned capacity route did not separate the paired color instances")

set_option compiler.extract_closed false in
@[noinline] def evenControl : IO Unit := do
  let out ← IO.getStdout
  let q := condition remainingEven []
  let relaxedResult := WidePairSupport.Capacity.inspect (relaxed q)
  let gate := ready q
  let actual := decideDenied remainingEven []
  out.putStrLn s!"even row outside gate: relaxed={repr relaxedResult} gate={gate} mixed={repr actual}"
  out.flush
  unless relaxedResult == some true && !gate && actual.isNone do
    throw (IO.userError "accepted a positive relaxation without its lifting conditions")

set_option compiler.extract_closed false in
@[noinline] def maskControl (n : Nat) : IO Unit := do
  let out ← IO.getStdout
  let s := guarded n
  let answer := mask s focus
  out.putStrLn s!"guarded n={n} fixed-frame mask={repr answer}"
  out.flush
  let fixed := ShortRepair.fix s focus
  let model := AffineRows.test fixed.1 pivotModel && fixed.2.eval pivotModel
  out.putStrLn s!"guarded n={n} fixed-residual model accepted={model}"
  out.flush
  unless answer == some true && model do
    throw (IO.userError "failed to consume the capacity obstruction in a verified mask")

def main (args : List String) : IO Unit :=
  if args == ["four"] then colorControl 4 false
  else if args == ["three"] then colorControl 3 true
  else if args == ["even"] then evenControl
  else if args == ["mask"] then maskControl 4
  else throw (IO.userError "expected four, three, even, or mask")
