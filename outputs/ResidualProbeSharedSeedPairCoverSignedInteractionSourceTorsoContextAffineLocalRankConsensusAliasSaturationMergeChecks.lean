import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationFixture

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 12500000
set_option maxRecDepth 53000

theorem first_merge (released : Bool) : merge (sample released) (4,3,false) = merged released := by
  cases released <;> apply beq_iff_eq.mp <;> decide +kernel

theorem mid_ready (released : Bool) : Ready (merged released) :=
  first_merge released ▸ merge_ready (root_ready released) (by decide)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

