import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRaw
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationSourceFixture
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetworkCoverage
import ResidualAffineScopedImage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

private def gates : List AffineCertificate.Gate :=
  [(0,1,2,true),(6,7,8,false),(5,8,9,false),(3,4,10,false)]

private def shortBody (released : Bool) : CNF Nat :=
  SourceControl.choice ++ [[(8,!released),(5,true)]] ++ SourceControl.exterior ++ [[(10,false)]]

def formula (released : Bool) : CNF Nat := AffineScopedImage.reify gates (shortBody released)

def padded (released : Bool) : Mixed := (gates.map AffineCertificate.equation,shortBody released)

theorem formula_width (released : Bool) : ∀ row ∈ formula released, row.length ≤ 3 := by
  have all : (formula released).all (fun row => Decidable.decide (row.length ≤ 3)) = true := by
    cases released <;> decide +kernel
  exact fun row used => of_decide_eq_true (List.all_eq_true.mp all row used)

theorem decodes_padded (released : Bool) : decode (formula released) = padded released := by
  cases released <;> apply beq_iff_eq.mp <;> decide +kernel

theorem padded_layout (released : Bool) :
    layout (padded released) = ([[3,4,10],[6,7,8,5,9],[0,1,2]],SourceControl.exterior) := by
  cases released <;> apply beq_iff_eq.mp <;> decide +kernel

theorem padded_collects (released : Bool) : ∃ batch, collect 2 8 (padded released) = some batch := by
  have narrow : (padded released).2.all (fun row => Decidable.decide (row.length ≤ 2)) = true := by
    cases released <;> decide +kernel
  have sites : (layout (padded released)).1.all (fun block =>
      Decidable.decide ((piece (padded released) block).1.length ≤ 2 ∧
        (boundary (layout (padded released)).2.distinctVars block).length ≤ 3)) = true := by
    cases released <;> decide +kernel
  have sizes {b} (live : b ∈ (layout (padded released)).1) :
      (piece (padded released) b).1.length ≤ 2 ∧
        (boundary (layout (padded released)).2.distinctVars b).length ≤ 3 :=
    of_decide_eq_true (List.all_eq_true.mp sites b live)
  exact collect_complete (w := 3) (fun r hr => of_decide_eq_true (List.all_eq_true.mp narrow r hr))
    (by decide) (fun _ hb => (sizes hb).1) (fun _ hb => (sizes hb).2)

def incomplete : CNF Nat := (AffineCertificate.rows (0,1,2,true)).drop 1

theorem incomplete_left_in_cnf : decode incomplete = ([],incomplete) := by decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw
