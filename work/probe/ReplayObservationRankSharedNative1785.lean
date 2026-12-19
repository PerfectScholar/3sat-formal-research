import ResidualAffineObservationRankSharedStackBridge

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineClauseVolume (Query Satisfiable)
open AffineObservationRank.Conditioned (observationRank)

set_option maxHeartbeats 11500000
set_option maxRecDepth 22000

private def pair (x y : Nat) : Clause Nat := [(x,true),(y,true)]

private def clique : Query :=
  ([],[pair 0 1,pair 0 2,pair 0 3,pair 0 4,pair 1 2,pair 1 3,pair 1 4,pair 2 3,pair 2 4,pair 3 4])

theorem affine_terminal_control :
    Satisfiable clique ∧ observationRank clique = 5 ∧
      AffineObservationRank.Conditioned.Shared.choose 1 clique = none ∧
      AffineObservationRank.Conditioned.solve 1 2 clique = none := by
  refine ⟨⟨fun _ => true,by intro e h; exact (List.not_mem_nil h).elim,rfl⟩,?_⟩
  decide +kernel

theorem affine_terminal_stalls :
    AffineObservationRank.Conditioned.Shared.Stack.execute 1 2 clique = none := by
  rw [AffineObservationRank.Conditioned.Shared.Stack.execute_eq]
  decide +kernel

theorem raw_empty_entry : solve 1 2 [] = some true := by
  unfold solve
  rw [AffineObservationRank.Conditioned.Shared.Stack.execute_eq]
  decide +kernel

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Replay