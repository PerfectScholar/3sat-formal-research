import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedCliqueConstraint
import ResidualColourNeighbourhoodBoundaryNAEWeightedParityFanoBarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.Constraint.Controls

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityEventClosure.FanoBarrier (formula)
open CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General
set_option maxHeartbeats 25000000
set_option maxRecDepth 40000

def fano := SignedCliqueConstraint.prepare formula

theorem fano_compact : fano.1=[] ∧ fano.2.1=[] ∧ fano.2.2.map List.length=[7] := by decide +kernel

def vertices : Vertices := [(1,true),(2,true),(3,true),(4,true)]
def repeated : Pin := ((1,2),true)
def bank : Capacities := ((cliquePins vertices).map (·,1))++[(repeated,1)]

theorem duplicate_retained :
    (Constraint.prepare bank).1=[repeated] ∧ (Constraint.prepare bank).2.1=[] ∧
      (Constraint.prepare bank).2.2.map List.length=[4] := by decide +kernel

#print axioms fano_compact
#print axioms duplicate_retained

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.Constraint.Controls

