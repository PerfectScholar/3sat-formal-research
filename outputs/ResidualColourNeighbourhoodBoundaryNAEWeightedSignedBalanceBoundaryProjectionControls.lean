import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedBalanceBoundaryProjection
import ResidualNAEQuadraticSignedBalanceBoundaryProjectionClosureControls

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceBoundaryProjection.Controls

open Cslib.Logic.PL
open CanonicalResidual.NAE.QuadraticStar.Batch
open ParityCore.SignedClique.BalanceExchange
set_option maxHeartbeats 15000000
set_option maxRecDepth 35000

def pure : Cfg := ([],[],BoundaryProjection.Closure.Controls.compatible)
def bad : Cfg := ([],[[]],BoundarySearch.Controls.global)
def wide : WeightedFormula := [([(100,true),(101,true),(102,true)],1)]

theorem projected_answer : probeNew 3 [] pure=some true := by decide +kernel

theorem mixed_rejection : probeNew 3 wide bad=some false := by decide +kernel

theorem wide_guard : probeNew 3 wide pure=none := by decide +kernel

theorem config_answers : solveConfig 3 [] pure=some true ∧ solveConfig 3 wide bad=some false := by decide +kernel

#print axioms projected_answer
#print axioms mixed_rejection
#print axioms wide_guard
#print axioms config_answers

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceBoundaryProjection.Controls
