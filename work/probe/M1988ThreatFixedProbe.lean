import ResidualCyclicWindowAffineDirectedThreatFixedControls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Fixed
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Fixed.Controls
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Controls (escape escapePhantom)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope.Controls (focus)

set_option compiler.extract_closed false in
@[noinline] def replayEscape : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn "replaying fixed-point source feedback"
  out.flush
  let raw := plan escape focus
  let one := step raw []
  let two := step raw one
  let three := step raw two
  let closed := close raw
  let phantomBefore := (frameFor raw one).2.eval escapePhantom
  let phantomAfter := !(frameFor raw closed).2.eval escapePhantom
  let law := mask escape focus
  out.putStrLn s!"two-parity gap pool={raw.2.length} learned=0/{one.length}/{two.length}/{three.length} closed={closed.length} old phantom={phantomBefore} new phantom removed={phantomAfter} fixed mask={repr law}"
  out.flush
  unless phantomBefore && phantomAfter && law == some true && one.length < two.length &&
      two.length == three.length && closed.length == two.length do
    throw (IO.userError "the earlier two-parity case did not settle at the expected fixed point")
  let pinned := ShortRepair.fix escape focus
  let valid := AffineRows.test pinned.1 escapeWitness && pinned.2.eval escapeWitness
  out.putStrLn s!"two-parity designated pin admits SAT witness={valid}"
  out.flush
  unless valid do
    throw (IO.userError "the fixed residual rejected its witness")

set_option compiler.extract_closed false in
@[noinline] def replayGuarded : IO Unit := do
  let out ← IO.getStdout
  let hard := plan stall focus
  out.putStrLn s!"checking the guarded parity case with {hard.2.length} readings"
  out.flush
  let learnedHard := step hard []
  out.putStrLn s!"guarded parity first round learned={learnedHard.length}"
  out.flush
  let stable := step hard learnedHard == learnedHard
  let remains := (frameFor hard learnedHard).2.eval stallPhantom
  out.putStrLn s!"guarded parity fixed point pool={hard.2.length} learned={learnedHard.length} stable={stable} phantom retained={remains}"
  out.flush
  unless hard.2.length ≥ 1 && stable && remains do
    throw (IO.userError "the fixed-point limitation did not replay")

def main (args : List String) : IO Unit :=
  if args == ["guarded"] then replayGuarded else replayEscape
