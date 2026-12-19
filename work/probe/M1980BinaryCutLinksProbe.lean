import ResidualCyclicWindowAffineBinaryCutLinksControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BinaryCutLinks
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BinaryCutLinks.Controls

def main : IO Unit := do
  let out ← IO.getStdout
  let sample := bridgeState 4 false false
  let g := side 4
  let cut := CutStream.cutRows sample.1 g
  let linked := lifted sample g
  let portCount := (Readings.bank (exclusions g cut)).length
  let old := PartialJoin.offer 3 0 sample g
  out.putStrLn s!"wide rank={cut.length} links={linked.2.length} readouts={portCount} monolithic={repr old}"
  out.flush
  unless cut.length == 4 && old.isNone && linked.2.length == 8 do
    throw (IO.userError "unexpected cut layout")
  let merged := CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.groups sample
  let regions := (Sites.layout (compile sample g)).1
  out.putStrLn s!"connected components={merged.length} affine regions={regions.length}"
  out.flush
  unless merged.length == 1 && regions.length == 8 do
    throw (IO.userError "unexpected component separation")
  let sat := offer 0 0 sample g
  out.putStrLn s!"wide regional={repr sat}"
  out.flush
  unless sat == some true do throw (IO.userError "wide regional join did not decide SAT")
  let twist := bridgeState 2 true true
  let no := offer 0 0 twist (side 2)
  out.putStrLn s!"twist regional={repr no}"
  out.flush
  unless no == some false do throw (IO.userError "twisted regional join did not decide UNSAT")
  let integrated := atCut 0 0 (ProjectedCut.prepare sample) g
  out.putStrLn s!"projected regional={repr integrated}"
  out.flush
  unless integrated == some true do throw (IO.userError "projected regional join did not decide SAT")
