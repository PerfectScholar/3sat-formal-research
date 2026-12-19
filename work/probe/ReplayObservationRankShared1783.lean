import ResidualAffineObservationRankSharedNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Replay

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseVolume (Query)

set_option maxHeartbeats 12000000
set_option maxRecDepth 22000

private def guards : CNF Nat :=
  [[(0,false),(1,true),(2,true)],[(0,true),(3,true),(4,true)]]

private def sharedPath : Query :=
  ([],guards ++ [[(1,true),(2,true)],[(2,true),(3,true)],[(3,true),(4,true)]])

private def differentPath : Query :=
  ([],guards ++ [[(1,true),(3,true)],[(2,true),(4,true)],[(1,true),(2,true)]])

theorem shared_paths :
    observationRank sharedPath = 5 ∧
    halfBalanced 1 sharedPath [0] = false ∧
    (rawMenus 1 sharedPath [0]).flatten.length = 4 ∧
    (keys (menus 1 sharedPath [0])).length = 2 ∧
    phaseMass 1 sharedPath [0] = 32 ∧
    charge 1 (menus 1 sharedPath [0]) = 16 ∧
    (choose 1 sharedPath).map Prod.fst = some [0] := by
  decide +kernel

theorem distinct_paths :
    observationRank differentPath = 5 ∧
    halfBalanced 1 differentPath [0] = false ∧
    phaseMass 1 differentPath [0] = 32 ∧
    charge 1 (menus 1 differentPath [0]) = 32 ∧
    offer 1 differentPath [0] = none := by
  decide +kernel

theorem recursive_entry :
    Conditioned.solve 1 2 sharedPath = none ∧
    solveFuel 1 2 1 sharedPath = some true := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Replay