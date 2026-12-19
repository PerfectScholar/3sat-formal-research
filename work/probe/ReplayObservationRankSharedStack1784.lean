import ResidualAffineObservationRankSharedStack

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Replay

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseVolume (Query)

set_option maxHeartbeats 11000000
set_option maxRecDepth 24000

private def triangle : Query :=
  ([⟨[1,2,3],true⟩],[[(1,true),(2,true)],[(2,true),(3,true)]])

theorem affine_rows_can_grow :
    triangle.1.length = 1 ∧ ((phasePackets triangle [] []).map (fun p => p.1.length)) = [0,3] := by
  decide +kernel

private def sharedPath : Query :=
  ([],[[(0,false),(1,true),(2,true)],[(0,true),(3,true),(4,true)],
    [(1,true),(2,true)],[(2,true),(3,true)],[(3,true),(4,true)]])

theorem zero_rank_call_count :
    visits 1 2 1 sharedPath = 2 ∧ fullVisits 1 2 1 sharedPath = 3 ∧
      Stack.steps 1 2 1 sharedPath = 4 := by
  decide +kernel

theorem explicit_stack :
    let out := Stack.run 1 2 4 ([.inl (1,sharedPath)],[])
    out.1.isEmpty = true ∧ out.2 = [some true] := by
  decide +kernel

theorem budgeted_entry : Stack.execute 1 2 sharedPath = some true := by
  rw [Stack.execute_eq]
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Replay