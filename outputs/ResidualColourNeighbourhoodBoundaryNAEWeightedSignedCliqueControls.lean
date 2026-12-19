import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedCliqueClosure
import ResidualColourNeighbourhoodBoundaryNAEWeightedParityFanoBarrier

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedCliqueClosure.Controls

open Cslib.Logic.PL
open CanonicalResidual.NAE.QuadraticStar.Batch
open ParityCore.SignedClique
open ParityEventClosure.FanoBarrier (formula)
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000

theorem fano_now_decided :
    ParityAccount.scaledLower formula=14 ∧ SignedCliqueAccount.scaledLower formula=18 ∧
    solveClique 3 formula 7=some false ∧ solveClique 3 formula 8=some false := by decide +kernel

def switched : Vertices := [(1,true),(2,false),(3,true),(4,false),(5,true)]
def bridge : ParityCore.Pin := ((5,6),true)
def mixed : ParityCore.Capacities := ((cliquePins switched).map (·,2))++[(bridge,3)]

theorem switched_partial_charge :
    (ParityCore.SignedClique.assess mixed).1=8 ∧
    (ParityCore.SignedClique.assess mixed).2=[(bridge,3)] := by decide +kernel

def balancedAssignment (v : Nat) : Bool := [2,3,6].contains v

theorem switched_tight : ParityCore.cost (ParityCore.badPin balancedAssignment) mixed=8 := by decide +kernel

#print axioms fano_now_decided
#print axioms switched_partial_charge
#print axioms switched_tight

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedCliqueClosure.Controls


