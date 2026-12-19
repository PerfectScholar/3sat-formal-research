import ResidualCyclicWindowAffineLocalRebaseControls
open Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase.Controls

def main : IO Unit := do
  let output ← IO.getStdout
  let g := side 2
  let shape := rankChange (coupled 2 false) g
  output.putStrLn s!"family width=2 ranks={repr shape}"
  output.flush
  unless shape == (2,1) do
    throw (IO.userError "unexpected rank rebase")
  let live := XORSAT.solve (strengthen (prepare (coupled 2 true)) g).1
  output.putStrLn s!"twisted width=2 affine-live={live}"
  output.flush
  unless !live do
    throw (IO.userError "twisted affine gate accepts")
