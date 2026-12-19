import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedBalanceReducedReach
import ResidualNAEQuadraticSignedBalanceReducedReachControls

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceReducedReach.Controls

open Cslib.Logic.PL
open CanonicalResidual.NAE.QuadraticStar.Batch
open ParityCore.SignedClique.BalanceExchange
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def pureSat : Cfg := ([],[],ReducedReach.Controls.goodMixed.2)
def mixedUnsat : Cfg := ([],[[]],ReducedReach.Controls.badMixed.2)
def pendingDomain : Cfg := ([],[[]],ReducedReach.Controls.goodMixed.2)
def pendingWide : WeightedFormula := [([(7,true),(8,true),(9,true)],1)]

theorem pure_answer : probe 3 [] pureSat=some true := by decide +kernel
theorem mixed_rejection : probe 3 pendingWide mixedUnsat=some false := by decide +kernel
theorem domain_guard : probe 3 [] pendingDomain=none := by decide +kernel
theorem wide_guard : probe 3 pendingWide pureSat=none := by decide +kernel
theorem config_entry : solveConfig 3 [] pureSat=some true ∧ solveConfig 3 pendingWide mixedUnsat=some false := by decide +kernel

#print axioms pure_answer
#print axioms mixed_rejection
#print axioms domain_guard
#print axioms wide_guard
#print axioms config_entry

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceReducedReach.Controls
