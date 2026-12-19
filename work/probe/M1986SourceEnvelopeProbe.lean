import ResidualCyclicWindowAffineDirectedSourceEnvelopeControls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope.Controls

def main : IO Unit := do
  let out ← IO.getStdout
  let before := ShortRepair.tryMask positive focus
  let after := SourceEnvelope.mask positive focus
  let originalNarrow := (AffineWidthTwo.replace positive.1).isSome
  let slicedNarrow := (AffineWidthTwo.replace (background positive focus)).isSome
  out.putStrLn s!"positive old mask={repr before} envelope mask={repr after} original width two={originalNarrow} source width two={slicedNarrow}"
  out.flush
  unless before != some true && after == some true && !originalNarrow && slicedNarrow do
    throw (IO.userError "the conditioned source did not recover the expected repair")
  let negativeResult := SourceEnvelope.mask negative focus
  let negativeNarrow := (AffineWidthTwo.replace (background negative focus)).isSome
  out.putStrLn s!"negative envelope mask={repr negativeResult} source width two={negativeNarrow}"
  out.flush
  unless negativeResult == some false && negativeNarrow do
    throw (IO.userError "the negative control failed to recover an exact mask answer")
  let gapResult := SourceEnvelope.mask gap focus
  let gapNarrow := (AffineWidthTwo.replace (background gap focus)).isSome
  let remembersPhantom := (envelope gap focus).eval phantom
  out.putStrLn s!"four-name gap envelope mask={repr gapResult} source width two={gapNarrow} phantom retained={remembersPhantom}"
  out.flush
  unless gapResult != some true && !gapNarrow && remembersPhantom do
    throw (IO.userError "the strict envelope control did not replay")
  let cut := SourceEnvelope.offer positive [1]
  let finish := SourceEnvelope.finish positive
  out.putStrLn s!"positive pin and solve={repr finish} affine cut result={repr cut}"
  out.flush
  unless finish == some true && cut == some true do
    throw (IO.userError "the pin or cut did not replay")
