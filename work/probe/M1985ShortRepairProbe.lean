import ResidualCyclicWindowAffineDirectedShortRepairSolver
import ResidualCyclicWindowAffineDirectedShortRepairControls
import ResidualCyclicWindowAffineDirectedPortMaskFrozenCoreControls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask (compile)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.FrozenCore (build pivot)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ShortRepair
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ShortRepair.Controls

def main : IO Unit := do
  let out ← IO.getStdout
  let single : CNF Nat := [[(0,true),(1,true),(2,true)]]
  let source := build single
  let ref := DirectedPortMask.tryMask source pivot
  let new := tryMask source pivot
  let q := compile source pivot
  let kept := close q
  out.putStrLn s!"single triangle previous={repr ref} short repair={repr new} visible variables={q.2.distinctVars.length}->{kept.2.distinctVars.length}"
  out.flush
  unless ref.isNone && new == some true && kept.2.distinctVars.length == 0 do
    throw (IO.userError "short repair did not settle the historical case")
  for n in [1,8] do
    let s := family n
    let raw := Repair.homogeneous s.1 (support move)
    let projected := eligible (prepare s) move
    let answer := decideState s
    let remaining := (close s).2.distinctVars.length
    out.putStrLn s!"hidden wires={n} raw pair={raw} projected pair={projected} result={repr answer} visible left={remaining}"
    out.flush
    unless !raw && projected && answer == some true && remaining == 0 do
      throw (IO.userError "hidden wires obstructed a visible short direction")
  let leave := choose (candidates cycleState.2.distinctVars) cycleState
  let easy := decideState cycleState
  out.putStrLn s!"three-bit equality direction={repr leave} after fallback={repr easy}"
  out.flush
  unless leave.isNone && easy == some true do throw (IO.userError "support limit or fallback did not replay")
  let noMask := tryMask (build CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.FrozenCore.Controls.negative) pivot
  out.putStrLn s!"infeasible mask={repr noMask}"
  out.flush
  unless noMask == some false do throw (IO.userError "former negative control lost its proof")
  let cut := offer (family 1) [1]
  out.putStrLn s!"affine cut result={repr cut}"
  out.flush
  unless cut == some true do throw (IO.userError "cut entry missed the supplied family")
