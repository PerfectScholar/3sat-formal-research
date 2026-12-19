import ResidualCyclicWindowAffineDirectedPortMaskSolver
import ResidualCyclicWindowAffineDirectedPortMaskControls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.Controls
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PortSymmetry.Controls (oneWay)

def main : IO Unit := do
  let out ← IO.getStdout
  let oldExample := tryMask oneWay (30,true)
  let fixedOnly := tryMask affineOnly (0,true)
  let leftovers := (compile affineOnly (0,true)).2.length
  out.putStrLn s!"one-way control={repr oldExample} affine-only clauses={leftovers} result={repr fixedOnly}"
  out.flush
  unless oldExample == some true && leftovers == 0 && fixedOnly == some true do
    throw (IO.userError "expected successful mixed and affine-only directions")
  let old := PortSymmetry.Repair.decideState shielded
  let chosen := select shielded
  let mask := tryMask shielded (0,true)
  let curr := decideState shielded
  let smaller := (reduce shielded).2.length
  let nonlinear := (compile shielded (0,true)).2.length
  out.putStrLn s!"shielded previous={repr old} selected={repr chosen} mask={repr mask} mask clauses={nonlinear} reduced clauses={shielded.2.length}->{smaller} result={repr curr}"
  out.flush
  unless old.isNone && chosen == some (0,true) && mask == some true && nonlinear == 1 && smaller == 5 && curr == some true do
    throw (IO.userError "directed entry did not expand the former symmetry entry")
  let closed := tryMask shielded (3,true)
  out.putStrLn s!"fixed anchor={repr closed}"
  out.flush
  unless closed == some false do throw (IO.userError "affine anchor cannot be flipped")
  let cut := offer shielded [0]
  let projected := atCut (ProjectedCut.prepare shielded) [0]
  out.putStrLn s!"split [0] result={repr cut} projected={repr projected}"
  out.flush
  unless cut == some true && projected == some true do
    throw (IO.userError "cut entry lost the directed repair")
