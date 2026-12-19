import ResidualCyclicWindowAffineRegionalFeedbackSolver
import ResidualCyclicWindowAffineRegionalFeedbackControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.RegionalFeedback
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.RegionalFeedback.Controls

def roundCounts (seed clash : Bool) : List Nat := Id.run do
  let f := chain seed clash
  let layout := Site.layout f
  let p := makePlan f layout
  let mut w := initial layout
  let mut counts := [w.2.1.length]
  for _ in layout.1 do
    w := advance p w
    counts := w.2.1.length :: counts
  return counts.reverse

def main : IO Unit := do
  let out ← IO.getStdout
  let seeded := chain true false
  let previous := BinaryCutLinks.Regional.attempt 0 0 seeded
  let counts := roundCounts true false
  let sat := decideState seeded
  out.putStrLn s!"seeded regions={repr counts} previous={repr previous} conditional={repr sat}"
  out.flush
  unless previous.isNone && counts == [3,2,1,0] && sat == some true do
    throw (IO.userError "expected strict regional feedback chain")
  let stalled := chain false false
  let noSeed := decideState stalled
  let plateau := roundCounts false false
  out.putStrLn s!"unseeded regions={repr plateau} conditional={repr noSeed} frozen={(run stalled).2.2}"
  out.flush
  unless noSeed.isNone && plateau == [3,2,2,2] && (run stalled).2.2 do
    throw (IO.userError "expected a frozen, nonbinary residual")
  let clash := decideState (chain true true)
  out.putStrLn s!"clashing conditional={repr clash}"
  out.flush
  unless clash == some false do
    throw (IO.userError "expected propagated conflict")
  let beforeCut := BinaryCutLinks.offer 0 0 seeded [0]
  let afterCut := offer seeded [0]
  out.putStrLn s!"split [0] affine cut rows={(CutStream.cutRows seeded.1 [0]).length} previous={repr beforeCut} conditional={repr afterCut}"
  out.flush
  unless beforeCut.isNone && afterCut == some true do
    throw (IO.userError "conditional entry did not extend the existing cut compiler")

  let projected := atCut (ProjectedCut.prepare seeded) [0]
  out.putStrLn s!"projected conditional={repr projected}"
  out.flush
  unless projected == some true do
    throw (IO.userError "projected cut did not retain the conditional decision")
