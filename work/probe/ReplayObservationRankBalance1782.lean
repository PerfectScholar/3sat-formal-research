import ResidualAffineObservationRankBalanceNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Replay

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseVolume (Query)

set_option maxHeartbeats 9500000
set_option maxRecDepth 20000

private def balancedBoard : Query :=
  ([],[[(0,false),(1,true),(2,true)],[(0,true),(3,true),(4,true)]])

private def unbalancedBoard : Query :=
  ([],balancedBoard.2 ++ [[(1,true),(3,true)],[(2,true),(4,true)],[(1,true),(2,true)]])

theorem balanced_control :
    observationRank balancedBoard = 5 ∧
    rank balancedBoard.1 [0] = 1 ∧
    observationRank (condition balancedBoard (cutBasis balancedBoard.1 [0]) [true]) = 4 ∧
    halfBalanced 1 balancedBoard [0] = true ∧
    phaseMass 1 balancedBoard [0] = 8 ∧
    (chooseCut 1 balancedBoard).isSome = true := by
  decide +kernel

theorem unbalanced_control :
    observationRank unbalancedBoard = 5 ∧
    rank unbalancedBoard.1 [0] = 1 ∧
    observationRank (condition unbalancedBoard (cutBasis unbalancedBoard.1 [0]) [true]) = 4 ∧
    halfBalanced 1 unbalancedBoard [0] = false ∧
    phaseMass 1 unbalancedBoard [0] = 32 := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Replay