import ResidualAffineCoverAliasConnectedProbeNative
import ResidualAffineCoverAliasThreePinControls

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Controls

open Cslib.Logic.PL
open DistinctSupports (support)

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

private def ringQuery (flipped : Bool) : SignedQuery :=
  (Fixture.input flipped,(0,false),(1,false),(2,false))

theorem ring_center (flipped : Bool) : PathThrough (Fixture.input flipped) 0 1 2 := by
  let center : Clause Nat := [(0,true),(10,false),(11,true)]
  let next : Clause Nat := [(1,true),(11,false),(12,true)]
  let last : Clause Nat := [(2,true),(15,false),(10,false)]
  have centerIn : center ∈ Fixture.input flipped := by cases flipped <;> decide +kernel
  have nextIn : next ∈ Fixture.input flipped := by cases flipped <;> decide +kernel
  have lastIn : last ∈ Fixture.input flipped := by cases flipped <;> decide +kernel
  exact ⟨center,centerIn,by decide +kernel,11,by decide +kernel,10,by decide +kernel,by decide,
    ⟨next,nextIn,by decide +kernel,by decide +kernel⟩,⟨last,lastIn,by decide +kernel,by decide +kernel⟩⟩

theorem ring_is_retained (flipped : Bool) : stop (ringQuery flipped) = false := by
  have yes : fromContext (context (project (ringQuery flipped))) = true :=
    (context_exact (Fixture.input flipped) 0 1 2).mpr (Or.inl (ring_center flipped))
  simp [stop,yes]

theorem ring_pair_answers (flipped : Bool) : screened (ringQuery flipped) = !flipped := by
  rw [screened_eq]
  exact Fixture.trial_opposite flipped

def star : CNF Nat := [[(0,true),(3,true),(4,true)],[(1,true),(3,false),(5,true)],[(2,true),(3,true),(6,true)]]

def starQuery : SignedQuery := (star,(0,false),(1,false),(2,false))

theorem star_pairwise_through_one :
    CoOccurs star 0 3 ∧ CoOccurs star 1 3 ∧ CoOccurs star 2 3 := by
  unfold CoOccurs
  decide +kernel

theorem star_is_pruned : stop starQuery = true := by decide +kernel

theorem star_screen_exact : screened starQuery = false ∧ trial (query starQuery) = false :=
  ⟨by simp [screened,star_is_pruned],stop_sound star_is_pruned⟩

private def shortContradiction : SignedQuery := ([[]],(0,false),(1,false),(2,false))

theorem keeps_fallback_refutation : screened shortContradiction = true := by
  rw [screened_eq]
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Controls
