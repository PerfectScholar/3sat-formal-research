import ResidualAffineCoverAliasContactBounds
import ResidualAffineCoverAliasContactLearningNative
import ResidualAffineCoverAliasConnectedProbeControls

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
  (shapeCheck)

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

private def request : SignedTriple := ((0,false),(1,false),(2,false))

theorem finds_ring : request ∈ refuted (Fixture.input false) := by
  refine refuted_exact.mpr ⟨?_,by decide,Fixture.trial_opposite false⟩
  unfold Uses
  decide +kernel

theorem ring_clause_learned : ([(0,true),(1,true),(2,true)] : Clause Nat) ∈ learned (Fixture.input false) := by
  unfold learned
  exact List.mem_map.mpr ⟨request,finds_ring,rfl⟩

theorem flipped_query_not_refuted : request ∉ refuted (Fixture.input true) := by
  intro found
  have result : trial (query (Fixture.input true,request)) = true :=
    ((refuted_exact (f := Fixture.input true) (t := request)).mp found).2.2
  have opposite : trial (query (Fixture.input true,request)) = false := Fixture.trial_opposite true
  exact Bool.false_ne_true (opposite.symm.trans result)

theorem star_removed_before_probing : request ∉ offer ConnectedProbe.Controls.star := by
  have missing : tagNames request ∉ nameMenu ConnectedProbe.Controls.star := by decide +kernel
  intro found
  obtain ⟨tags,present,signedRequest⟩ := List.mem_flatMap.mp found
  exact missing ((signed_mem.mp signedRequest).symm ▸ present)

theorem star_name_count : (nameMenu ConnectedProbe.Controls.star).length = 162 ∧
    ConnectedProbe.Controls.star.distinctVars.length = 7 := by
  decide +kernel

theorem keeps_shared_pair : shapeCheck ConnectedProbe.Controls.star = true ∧
    ((0,3,1) : Triple) ∈ nameMenu ConnectedProbe.Controls.star := by
  decide +kernel

private def shortSource : CNF Nat := [[],[(0,true),(1,true),(2,true)]]

theorem keeps_fallback_refutation : shapeCheck shortSource = false ∧ request ∈ refuted shortSource := by
  refine ⟨by decide +kernel,refuted_exact.mpr ⟨?_,by decide,by decide +kernel⟩⟩
  unfold Uses
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Controls
