import ResidualCyclicWindowAffineProjectedCutControls
import ResidualCyclicWindowAffineLocalRebaseControls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ProjectedCut
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ProjectedCut.Controls

def main : IO Unit := do
  let out ← IO.getStdout
  for hops in [1,4] do
    let s := exampleState hops
    let data := prepare s
    let reduced := (catalog data (side hops)).1
    let privateVars := reduced.2.distinctVars.filter fun v => !(XORSAT.labels s.1).contains v
    out.putStrLn s!"hops={hops} clauses={s.2.length}->{reduced.2.length} vars={s.2.distinctVars.length}->{reduced.2.distinctVars.length} private={repr privateVars}"
    out.flush
    unless privateVars.isEmpty do throw (IO.userError "a private variable survived")
    for a in [false,true] do
      for b in [false,true] do
        let assignment (v : Nat) := if v == 0 then a else if v == hops+1 then b else true
        let answer := reduced.2.eval assignment
        out.putStrLn s!"hops={hops} left=({a},{b}) accepted={answer}"
        out.flush
        unless answer == (a || b) do throw (IO.userError "projection changed the left disjunction")
  let old := LocalRebase.Controls.coupled 2 false
  let g := LocalRebase.Controls.side 2
  let rebased := (LocalRebase.strengthen (catalog (prepare old) g) g).1
  let before := (CutStream.cutRows old.1 g).length
  let after := (CutStream.cutRows rebased g).length
  out.putStrLn s!"prior rank replay before={before} after={after}"
  out.flush
  unless (before,after) == (2,1) do throw (IO.userError "previous fixture did not rebase")
