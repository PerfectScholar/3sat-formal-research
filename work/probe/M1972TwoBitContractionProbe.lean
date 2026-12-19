import ResidualCyclicWindowAffineTwoBitContractionControls

open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.TwoBitContraction
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.TwoBitContraction.Controls

def main : IO Unit := do
  for bad in [false,true] do
    let s := linked bad
    let old := LeafContraction.solveResidual 0 s
    let words := (CutStream.axes s.1 leaf).bind fun p => complete (replies 0 s leaf p)
    let leafSummary := (offer 0 s leaf).map Prod.snd
    let firstBoard := (LeafContraction.close 0 s).1
    let order := Marginal.layout firstBoard
    let picked := (pick 0 firstBoard).map fun p => (p.1.length,p.2.length)
    let answer := TwoBitContraction.solveResidual 0 s
    IO.println s!"linked conflict {bad} = {repr (old,words,s.2.length,picked,answer)}"
    IO.println s!"linked order {bad} = {repr order}"
    IO.println s!"direct summary {bad} = {repr leafSummary}"
    unless old == none && words == some (false,true,true,true) && answer == some (!bad) &&
        (match picked with | some (_,n) => n < s.2.length | none => false) do
      throw (IO.userError "unexpected two-bit contraction result")
  let wide := (offer 0 widerRim leaf).map fun s => (s.1.length,s.2.length)
  IO.println s!"non-singleton exterior summary = {repr wide}"
  unless wide == some (2,4) do
    throw (IO.userError "unexpected alias summary")
