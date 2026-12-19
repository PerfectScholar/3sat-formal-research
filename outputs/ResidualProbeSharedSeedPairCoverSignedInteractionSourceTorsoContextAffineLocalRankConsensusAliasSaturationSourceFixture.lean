import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturation

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.SourceControl

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

def joins : CNF Nat := equation (6,3,false) ++ equation (7,4,false)

def star : CNF Nat := [[(0,true),(5,true)],[(1,false),(5,true)],[(2,false),(5,true)]]

def exterior : CNF Nat := star ++ joins

def choice : CNF Nat := [[(0,false),(1,false)],[(0,false),(2,false)],[(1,false),(2,false)]]

/-- The parity sites are disjoint. Two exterior equalities carry the identification to the gated site. -/
def source (released : Bool) : Mixed :=
  ([⟨[0,1,2],true⟩,⟨[6,7,8],false⟩,⟨[5,8,9],false⟩,⟨[3,4],false⟩],
    choice ++ [[(8,!released),(5,true)]] ++ exterior)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.SourceControl
