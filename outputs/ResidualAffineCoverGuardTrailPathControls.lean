import ResidualAffineCoverGuardTrailPathExpansion
import ResidualAffineCoverGuardResynthesizeTriangle

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.Path

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open DistinctSupports (support)
open Linear (query)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (Encoding.shapeCheck Encoding.shapeCheck_exact)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding
  (Shape)

set_option maxRecDepth 11200
set_option maxHeartbeats 1500000

def changedPair : CNF Nat :=
  [rowAt 0 0,[(pad 1,true),(pad 3,true),(link 0,true)]]

theorem same_pair_supports :
    Shape (chain 0) ∧ Shape changedPair ∧
      (chain 0).map support = changedPair.map support := by
  have left : Encoding.shapeCheck (chain 0) = true := by decide +kernel
  have right : Encoding.shapeCheck changedPair = true := by decide +kernel
  exact ⟨((Encoding.shapeCheck_exact _).mp left).1,
    ((Encoding.shapeCheck_exact _).mp right).1,by decide +kernel⟩

theorem rank_four_trial_is_fresh :
    rank [] (seed 0) = 4 ∧ XORSAT.Satisfiable (seed 0) ∧
      impossible (query (chain 0)) (seed 0) = true ∧
      ∀ d ∈ (query (chain 0)).2,¬ (∀ a : Assignment,(seed 0).Holds a ↔ d.Holds a) := by
  refine ⟨seed_rank 0,seed_live 0,chain_refuted 0,?_⟩
  intro d hd same
  obtain ⟨c,used,rfl⟩ := List.mem_map.mp hd
  have equal := rank_equivalent (seed_live 0) same
  have three := make_rank_three (chain_shape 0 c used) (chain_nonzero 0 c used)
  rw [seed_rank,three] at equal
  omega

theorem opposite_rank_four_trials :
    impossible (query (chain 0)) (seed 0) = true ∧
      impossible (query changedPair) (seed 0) = false := by
  exact ⟨chain_refuted 0,by decide +kernel⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.Path
