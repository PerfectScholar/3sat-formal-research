import ResidualCyclicWindowAffineDirectedUnitExchangeControls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask (source)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange.Controls
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Fixed.Controls (stall)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope.Controls (focus)

set_option compiler.extract_closed false in
@[noinline] def six : IO Unit := do
  let out ← IO.getStdout
  let c := prepare (stall.1,source stall.2 focus)
  let before := consistent c deniedGuard
  let learnt := step (c,deniedGuard) []
  let after := consistent c (deniedGuard ++ learnt)
  out.putStrLn s!"six-name guard before transfer={before} after one round={after}"
  out.flush
  unless before && !after do throw (IO.userError "the binary-forced affine contradiction did not replay")
  let verdict := mask stall focus
  out.putStrLn s!"six-name fixed-frame mask={repr verdict}"
  out.flush
  unless verdict == some true do throw (IO.userError "the new mask entry did not recover the repair")
  let fixed := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ShortRepair.fix stall focus
  let verified := AffineRows.test fixed.1 sixWitness && fixed.2.eval sixWitness
  out.putStrLn s!"six-name fixed residual admits SAT witness={verified}"
  out.flush
  unless verified do throw (IO.userError "the fixed residual rejected its witness")

set_option compiler.extract_closed false in
@[noinline] def chain : IO Unit := do
  let out ← IO.getStdout
  let c := prepare (relayChain.1,source relayChain.2 focus)
  let p := (c,deniedGuard)
  let a := step p []
  let b := step p a
  let g := step p b
  let versions := [consistent c deniedGuard, consistent c (deniedGuard ++ a),
    consistent c (deniedGuard ++ b), consistent c (deniedGuard ++ g)]
  out.putStrLn s!"two relays separate consistency at rounds 0/1/2/3={repr versions}"
  out.flush
  unless versions == [true,true,true,false] do
    throw (IO.userError "the two-way exchange trace did not replay")

set_option compiler.extract_closed false in
@[noinline] def unresolved : IO Unit := do
  let out ← IO.getStdout
  let c := prepare (oddPair.1,source oddPair.2 focus)
  let p := (c,deniedGuard)
  let first := step p []
  let live := consistent c (deniedGuard ++ first)
  let stable := step p first == first
  out.putStrLn s!"two odd groups learned={first.length} stable={stable} separately consistent={live}"
  out.flush
  unless stable && live do throw (IO.userError "the unit-exchange limitation did not replay")

def main (args : List String) : IO Unit :=
  if args == ["chain"] then chain else if args == ["unresolved"] then unresolved else six
