import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedBalanceFourPort
import ResidualNAEQuadraticSignedBalanceFourPortFixedControls
import ResidualNAEQuadraticSignedBalanceBoundaryProjectionClosureControls

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceFourPort.Controls

open Cslib.Logic.PL
open CanonicalResidual.NAE.QuadraticStar.Batch
open ParityCore.SignedClique.BalanceExchange
open SignedBalanceBoundaryProjection (Cfg)
set_option maxHeartbeats 35000000
set_option maxRecDepth 45000

def pure : Cfg := ([],[],FourPortProjection.Aggregate.Controls.repeated)
def bad : Cfg := ([],[[]],BoundarySearch.Controls.global)
def wide : WeightedFormula := [([(100,true),(101,true),(102,true)],1)]

abbrev run := FourPortProjection.Search.Fixed.solve 3

theorem four_entry : probe run [] pure=some true := by decide +kernel

theorem mixed_rejection : probe run wide bad=some false := by decide +kernel

theorem wide_guard : probe run wide pure=none := by decide +kernel

theorem entry_empty : solve 3 [] 0=some true := by decide +kernel

#print axioms four_entry
#print axioms mixed_rejection
#print axioms wide_guard
#print axioms entry_empty

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceFourPort.Controls
