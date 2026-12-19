import ResidualColourNeighbourhoodBoundaryNAEParityAlternationNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.ParityClosure

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires

set_option maxRecDepth 22000
set_option maxHeartbeats 40000000

private def evenCycle : Formula :=
  [[(0,true),(1,false)],[(1,true),(2,false)],[(2,true),(0,false)]]

private def oddCycle : Formula :=
  [[(0,true),(1,false)],[(1,true),(2,false)],[(2,true),(0,true)]]

private def mixedConflict : Formula := [[(0,true),(1,true)]] ++ NeutralWires.wire 0 1 2

theorem parity_controls :
    evenCycle.map (List.map Prod.fst) = oddCycle.map (List.map Prod.fst) ∧
    prepare evenCycle = [] ∧ prepare oddCycle = [[]] ∧
    prepare [[(4,true),(4,false)]] = [] ∧ prepare [[(4,true),(4,true)]] = [[]] ∧
    !(binaryEdges mixedConflict).isEmpty = true ∧ !(Quotient.edges mixedConflict).isEmpty = true ∧
    prepare mixedConflict = [[]] := by
  decide +kernel

private def site : FanoBoundary.Site := ((111,23,158),(14,96,51,38))
private def body : Formula := FanoBoundary.body (site,[])
private def broken : Formula := [(111,true),(147,true),(96,true)] :: body.drop 1
private def equality : Row := [(14,true),(147,false)]
private def leak : Row := [(14,true),(147,true),(205,false)]
private def external : Formula := leak :: body
private def glued : Formula := broken ++ [equality]
private def released : Formula := external ++ [[(147,true),(205,false)]]

theorem parity_exposes_sites :
    FanoBoundary.pick broken = none ∧ FanoBoundary.pick external = none ∧
    FanoBoundary.pick glued = none ∧ FanoBoundary.pick released = none ∧
    (FanoBoundary.pick (prepare glued)).isSome = true ∧
    (FanoBoundary.pick (prepare released)).isSome = true ∧
    (prepare glued).length = 6 ∧ (prepare released).length = 6 ∧
    close glued = [] ∧ close released = [] ∧ solve glued = some true ∧ solve released = some true := by
  decide +kernel

private def latentBinary : Formula :=
  [[(13,true),(25,true),(36,true)],[(13,true),(25,false)]]

theorem parity_exposes_binary :
    (binaryEdges latentBinary).length = 1 ∧ (binaryEdges (prepare latentBinary)).length = 1 ∧
    (prepare latentBinary).length = 1 ∧ close latentBinary = [] := by
  decide +kernel

private def positiveImage : Formula :=
  Quotient.Closure.terminalImage [[(0,true),(1,true),(2,true)]]

private def malformedImage : Formula :=
  Quotient.Closure.terminalImage [[(0,true)]]

theorem malformed_image_decided : solve malformedImage = some false := by decide +kernel

#guard
  (let afterSites := step positiveImage
   let afterParity := step afterSites
   (positiveImage.length,afterSites.length,afterParity.length,(advance afterParity).isNone)) == (76,28,4,true)

#print axioms parity_controls
#print axioms parity_exposes_sites
#print axioms parity_exposes_binary
#print axioms malformed_image_decided

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.ParityClosure
