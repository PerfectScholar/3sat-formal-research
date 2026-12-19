import ResidualColourNeighbourhoodBoundaryNAEWeightedParityEventEntry
import ResidualColourNeighbourhoodBoundaryNAEWeightedParityEventPairControls

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityEventEntry

open CanonicalResidual.NAE.QuadraticStar.Batch
open ParitySaturation (completeFive)
open FiveCycleBarrier (edge)

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem complete_resolved :
    inspect (MassClosure.start completeFive) 2=some false ∧
    solveEvents 3 completeFive 2=some false := by decide +kernel

theorem duplicate_choice_rejected :
    ParityCore.Trace.pairwise [] (ParityCore.Trace.domains
      [(1,[((1,2),true),((1,2),true)])])=false := by decide +kernel

theorem consistent_terminal :
    inspect (MassClosure.start [edge 1 2,edge 2 3]) 0=some true := by decide +kernel

#print axioms complete_resolved
#print axioms duplicate_choice_rejected
#print axioms consistent_terminal

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityEventEntry
