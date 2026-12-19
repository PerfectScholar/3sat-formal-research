import ResidualCyclicWindowAffineDirectedPortMaskFrozenCoreControls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask (source compile tryMask)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.FrozenCore
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.FrozenCore.Controls

def boardEval (g : XORSAT.System) (a : Nat → Bool) : Bool :=
  g.all fun e => (e.vars.map a).sum == e.rhs

def main : IO Unit := do
  let out ← IO.getStdout
  let p := build positive
  let n := build negative
  let pg := compile p pivot
  let ng := compile n pivot
  let sameSource := (source p.2 pivot).eval known && (source n.2 pivot).eval known &&
    boardEval p.1 known && boardEval n.1 known
  out.putStrLn s!"shared known source={sameSource}"
  out.flush
  unless sameSource do throw (IO.userError "known source model was lost")
  let sameCore := pg.2.all ng.2.contains && ng.2.all pg.2.contains
  out.putStrLn s!"same binary core={sameCore} binary rows={pg.2.length}/{ng.2.length} affine rows={pg.1.length}/{ng.1.length}"
  out.flush
  unless sameCore && pg.2.length == 6 && ng.2.length == 6 && pg.1.length == 5 && ng.1.length == 5 do
    throw (IO.userError "unexpected compiled core")
  let ph := boardEval pg.1 (fun _ => true) && pg.2.eval (fun _ => false)
  let nh := boardEval ng.1 (fun _ => true) && ng.2.eval (fun _ => false)
  let wp (v : Nat) := v == 0 || v == 1
  let positiveWitness := boardEval pg.1 wp && pg.2.eval wp
  out.putStrLn s!"parts separately live={ph}/{nh} positive mask witness={positiveWitness}"
  out.flush
  unless ph && nh && positiveWitness do throw (IO.userError "expected witnesses did not replay")
  let previousP := tryMask p pivot
  let previousN := tryMask n pivot
  out.putStrLn s!"partial entry positive={repr previousP} negative={repr previousN}"
  out.flush
  unless previousP == some true && previousN == some false do throw (IO.userError "expected opposite partial replies")

  let single : CNF Nat := [[(0,true),(1,true),(2,true)]]
  let one := build single
  let oneCore := compile one pivot
  let oneWitness := boardEval oneCore.1 wp && oneCore.2.eval wp
  let oneReply := tryMask one pivot
  out.putStrLn s!"single triangle binary rows={oneCore.2.length} positive mask witness={oneWitness} partial entry={repr oneReply}"
  out.flush
  unless oneWitness && oneReply.isNone do throw (IO.userError "expected a genuine unresolved triangle")

