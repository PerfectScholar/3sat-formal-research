import ResidualNAEQuadraticParityCoreEventPair
import ResidualColourNeighbourhoodBoundaryNAEWeightedParitySaturationControls

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParitySaturation

open CanonicalResidual.NAE.QuadraticStar.Batch
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem complete_pair_reject :
    let events := (trace completeFive).2
    ParityCore.Trace.pairCheck [] (events.headD (0,[])).2 ((events.getD 1 (0,[])).2)=false := by decide +kernel

#print axioms complete_pair_reject

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParitySaturation
