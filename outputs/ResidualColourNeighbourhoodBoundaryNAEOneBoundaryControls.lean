import ResidualColourNeighbourhoodBoundaryNAEOneBoundaryAttachment

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.OneBoundary

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires

set_option maxRecDepth 22000
set_option maxHeartbeats 70000000

private def scrambler (x : Nat) : Nat := 6 + 31 * (x*x+1)

private def backbone : Formula :=
  [(0,true),(100,true),(101,true)] ::
    (List.range 9).map (fun i => [(100+i,true),(101+i,true)])

private def freeAttachment : Formula := JointFixed.patch 0

private def site : FanoBoundary.Site := ((0,41,42),(43,44,45,46))
private def lastLine : Row := [(0,true),(41,true),(42,true)]
private def openedArm : Formula := lastLine :: FanoBoundary.body (site,[true])
private def closedArm : Formula := lastLine :: FanoBoundary.body (site,[])

private def pairTrue : Formula := (backbone ++ freeAttachment ++ openedArm).relabel scrambler
private def pairFalse : Formula := (backbone ++ freeAttachment ++ closedArm).relabel scrambler
private def attachedAcross : Formula :=
  CNF.relabel scrambler ([(1,true),(100,true),(104,false)] :: (backbone ++ freeAttachment))

theorem one_boundary_controls :
    pairTrue.map (List.map Prod.fst) = pairFalse.map (List.map Prod.fst) ∧
    (selected (pairTrue,scrambler 0)).length = 2 ∧
    inspect (pairTrue,scrambler 0) = some (backbone.relabel scrambler) ∧
    inspect (pairFalse,scrambler 0) = some [[]] ∧
    inspect (attachedAcross,scrambler 0) = none := by
  decide +kernel

#print axioms one_boundary_controls

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.OneBoundary
