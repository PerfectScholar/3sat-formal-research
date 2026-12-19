import ResidualCyclicWindowAffineDirectedCollectiveControls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask (source)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Collective
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Collective.Controls
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange.Controls (oddPair deniedGuard)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope.Controls (focus)

set_option compiler.extract_closed false in
@[noinline] def oddControl : IO Unit := do
  let out ← IO.getStdout
  let c := prepare (oddPair.1,source oddPair.2 focus)
  let known := deniedGuard ++ CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange.close (c.1,deniedGuard)
  let before := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange.consistent c.1 known
  let added := learn c known
  let rejected := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange.search c.1 (known ++ added)
  out.putStrLn s!"odd pair before collective transfer={before} learned={added.length} refuted after transfer={rejected}"
  out.flush
  unless before && rejected do
    throw (IO.userError "whole witness groups did not expose the prior obstruction")

set_option compiler.extract_closed false in
@[noinline] def maskControl : IO Unit := do
  let out ← IO.getStdout
  let answer := mask oddPair focus
  out.putStrLn s!"odd pair fixed-frame mask={repr answer}"
  out.flush
  unless answer == some true do throw (IO.userError "the mask entry did not recover the repair")
  let fixed := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ShortRepair.fix oddPair focus
  let witness := AffineRows.test fixed.1 pinnedModel && fixed.2.eval pinnedModel
  out.putStrLn s!"odd pair fixed residual admits SAT witness={witness}"
  out.flush
  unless witness do throw (IO.userError "the fixed residual rejected its witness")

set_option compiler.extract_closed false in
@[noinline] def matchedControl : IO Unit := do
  let out ← IO.getStdout
  let yes := search (prepare oneMissing) deniedGuard
  let keeps := AffineRows.test oneMissing.1 cornerModel && oneMissing.2.eval cornerModel
  out.putStrLn s!"one cross exclusion deleted refuted={yes} witness accepted={keeps}"
  out.flush
  unless !yes && keeps do throw (IO.userError "the matched live source was lost")

set_option compiler.extract_closed false in
@[noinline] def cliqueControl : IO Unit := do
  let out ← IO.getStdout
  let c := prepare clique
  let known := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange.close (c.1,[])
  let live := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange.consistent c.1 known
  let extra := learn c known
  out.putStrLn s!"four-vertex three-color obstruction unit pins={known.length} collective pins={extra.length} separately consistent={live}"
  out.flush
  unless known.isEmpty && extra.isEmpty && live do
    throw (IO.userError "the intended group-transfer limitation did not replay")

def main (args : List String) : IO Unit :=
  if args == ["mask"] then maskControl
  else if args == ["matched"] then matchedControl
  else if args == ["clique"] then cliqueControl
  else oddControl
