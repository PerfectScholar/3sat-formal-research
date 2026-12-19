import ResidualCyclicWindowAffineDirectedThreatClosureControls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Controls
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope.Controls (focus gap phantom negative)

set_option compiler.extract_closed false in
def main : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn "replaying the four-name repair"
  out.flush
  let extra := learned gap focus
  let before := SourceEnvelope.mask gap focus
  let after := ThreatClosure.mask gap focus
  let rejected := !(SourceEnvelope.envelope gap focus ++ extra : CNF Nat).eval phantom
  let candidates := (threats gap focus).length
  let excluded := extra.length
  out.putStrLn s!"four-name gap old mask={repr before} new mask={repr after} phantom removed={rejected} distinct readings={candidates} excluded={excluded}"
  out.flush
  unless before == some false && after == some true && rejected do
    throw (IO.userError "the known strict envelope case was not recovered")
  let noMask := ThreatClosure.mask negative focus
  out.putStrLn s!"exact negative mask={repr noMask}"
  out.flush
  unless noMask == some false do throw (IO.userError "the previous exact negative did not replay")
  let learnedForEscape := learned escape focus
  let strengthened := SourceEnvelope.envelope escape focus ++ learnedForEscape
  let remains := strengthened.eval escapePhantom
  let tested := (threats escape focus).length
  let removed := learnedForEscape.length
  out.putStrLn s!"two-parity gap phantom retained={remains} distinct readings={tested} excluded={removed}"
  out.flush
  unless remains do throw (IO.userError "the two-parity gap did not replay")
  let rescan := rejects (Conditional.setup (escape.1,strengthened))
    [(1,true),(2,false)]
  out.putStrLn s!"two-parity gap offending reading refuted after feeding back learned clauses={rescan}"
  out.flush
  unless rescan do throw (IO.userError "feedback did not expose the predicted conditioned contradiction")
  let decided := ThreatClosure.finish gap
  let cut := ThreatClosure.offer gap [1]
  out.putStrLn s!"four-name pin and solve={repr decided} affine cut result={repr cut}"
  out.flush
  unless decided == some true && cut == some true do throw (IO.userError "the pin or cut did not replay")
