import ResidualNAEQuadraticSignedBalanceBoundaryProjectionClosureNative
import ResidualNAEQuadraticSignedBalanceBoundaryProjectionControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryProjection.Closure.Controls

open Constraint (Balances)
open BoundarySearch.Controls (global left)
set_option maxHeartbeats 20000000
set_option maxRecDepth 35000

theorem conflict_trial :
    (trial 3 global (0,1)).map (fun x=>x.map List.length)=some (some 2) := by decide +kernel

theorem conflict_decision : solve 3 ([],global)=some false := by decide +kernel

def compatible : Balances := left++BoundaryProjection.Controls.free

theorem compatible_trial :
    trial 3 compatible (0,1)=some (some [ModFour.pinRow ((0,1),false)]) := by decide +kernel

theorem compatible_closure : (fastClose 3 compatible).map List.length=some 1 := by decide +kernel

theorem compatible_decision : solve 3 ([],compatible)=some true := by decide +kernel

#print axioms conflict_trial
#print axioms conflict_decision
#print axioms compatible_trial
#print axioms compatible_closure
#print axioms compatible_decision

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryProjection.Closure.Controls
