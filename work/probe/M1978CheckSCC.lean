import ResidualCyclicWindowAffineLocalRebaseControls
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase.Controls

def main : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn "checking the transitive pair"
  out.flush
  let answer := checks (coupled 4 false).2 ⟨[0,3],false⟩
  out.putStrLn s!"pair accepted={answer}"
  out.flush
  unless answer do
    throw (IO.userError "missed a transitive equality")
