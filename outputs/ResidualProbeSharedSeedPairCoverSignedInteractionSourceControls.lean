import ResidualProbeSharedSeedPairCoverSignedInteractionSourceFamily
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceHitNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceFamily

open Cslib.Logic.PL

theorem family_hit_pair (m : Nat) : SourceHit.Hits (family m) (0,true) (1,false) := by
  refine ⟨by decide,?_⟩
  intro r hr
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
  by_cases positive : c < m
  · exact .inl (by simp [clause,lit,slotName,positive])
  · exact .inr (by simp [clause,lit,slotName,positive])

theorem source_gate_accepts (cap m : Nat) : SourceHit.fromSAT cap (family m) = some true := by
  have yes := (SourceHit.detects_exact (family m)).mpr ⟨(0,true),(1,false),family_hit_pair m⟩
  simp [SourceHit.fromSAT,yes]

theorem source_family_contrast {cap m : Nat} (large : 2 < m) (small : cap+2 < 2*m) :
    Boundary.findJob cap (SourceGraph.actualRows (family m)) = none ∧
      SourceHit.fromSAT cap (family m) = some true :=
  ⟨no_job_below large small,source_gate_accepts cap m⟩

theorem opposite_units_not_detected : SourceHit.detects [[(0,true)],[(0,false)]] = false := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceFamily
