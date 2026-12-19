import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRaw
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationNative
import ResidualAffineCertificateNative
import ResidualUniqueAutarky

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev E := encAffineEquation encNat
private abbrev M := encPair XORSAT.encoding C
private abbrev O := encOption encBool

theorem remainder_poly : ComputableInPolyTime remainder C C :=
  filterWithInput id' (bool_not.comp AffineCertificate.eligible_poly)

theorem decode_poly : ComputableInPolyTime decode C M :=
  ((AutarkyProfile.dedup_poly E).comp AffineCertificate.extract_poly).prod remainder_poly

theorem attempt_poly (rankCap phaseCap held width : Nat) :
    ComputableInPolyTime (attempt rankCap phaseCap held width) C O :=
  (Saturation.attempt_poly rankCap phaseCap held width).comp decode_poly

theorem solve_cnf_poly (rankCap phaseCap held width : Nat) :
    ComputableInPolyTime (solveCNF rankCap phaseCap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (attempt_poly rankCap phaseCap held width) (Saturation.solve_cnf_poly rankCap phaseCap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw
