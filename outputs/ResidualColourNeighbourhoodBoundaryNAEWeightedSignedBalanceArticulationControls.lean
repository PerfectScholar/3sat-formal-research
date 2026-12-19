import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedBalanceArticulation
import ResidualNAEQuadraticSignedBalanceArticulationClosureControls

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceArticulation.Controls

open Cslib.Logic.PL
open CanonicalResidual.NAE.QuadraticStar.Batch
open ParityCore.SignedClique.BalanceExchange
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def pure : Cfg := ([],[],Articulation.Closure.Controls.chain)
def bad : Cfg := ([],[[]],Articulation.Controls.blocked)
def wide : WeightedFormula := [([(100,true),(101,true),(102,true)],1)]

theorem chained_answer : probeNew 3 [] pure=some true := by decide +kernel

theorem boundary_rejection : probeNew 3 wide bad=some false := by decide +kernel

theorem wide_guard : probeNew 3 wide pure=none := by decide +kernel

theorem config_answers : solveConfig 3 [] pure=some true ∧ solveConfig 3 wide bad=some false := by decide +kernel

#print axioms chained_answer
#print axioms boundary_rejection
#print axioms wide_guard
#print axioms config_answers

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceArticulation.Controls
