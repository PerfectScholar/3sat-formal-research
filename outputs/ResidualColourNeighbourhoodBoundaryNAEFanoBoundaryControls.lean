import ResidualColourNeighbourhoodBoundaryNAEFanoBoundaryNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoBoundary

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.LiteralSelector.NAEMotif (neg)

set_option maxRecDepth 22000
set_option maxHeartbeats 40000000

private def site : Site := ((111,23,158),(14,96,51,38))
private def coherent : Formula := body (site,[])
private def changed : Formula := body (site,[true])
private def outside : Row := [(111,true),(23,true)]
private def exterior : Row := [(14,true),(187,false),(206,true)]

private def reordered (f : Formula) : Formula :=
  f.reverse.map (fun r => (r.map neg).reverse)

theorem matched_boundary :
    coherent.map (List.map Prod.fst) = changed.map (List.map Prod.fst) ∧
    FanoContract.close coherent = coherent ∧
    (close coherent).length = 2 ∧ close (reordered changed) = [] := by
  decide +kernel

theorem matched_context :
    solve (outside :: coherent) = some false ∧
    close (outside :: reordered changed) = [outside] ∧
    solve (outside :: reordered changed) = some true ∧
    close (exterior :: reordered changed) = (exterior :: reordered changed) := by
  decide +kernel

private def positiveImage : Formula :=
  Quotient.Closure.terminalImage [[(0,true),(1,true),(2,true)]]

private def malformedImage : Formula :=
  Quotient.Closure.terminalImage [[(0,true)]]

theorem positive_image_was_fixed :
    FanoContract.close positiveImage = positiveImage ∧
    Quotient.Closure.close positiveImage = positiveImage :=
  ⟨FanoContract.positive_fixed (Quotient.Closure.terminal_image_positive _),
    Quotient.Closure.terminal_image_fixed _⟩

#guard (positiveImage.length,(step positiveImage).length) == (76,72)
#guard (malformedImage.length,(close malformedImage).length) == (7,3)

#print axioms matched_boundary
#print axioms matched_context
#print axioms positive_image_was_fixed

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoBoundary
