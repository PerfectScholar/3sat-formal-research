import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRaw
import ResidualAffineScopedImage

/-! Exact recognition of a union of parity gates with a binary CNF remainder. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw

open Cslib.Logic.PL

private theorem short_not_eligible {f : CNF Nat} {row : Clause Nat} (short : row.length ≤ 2) :
    AffineCertificate.eligible f row = false := by
  have notThree : row.length ≠ 3 := by omega
  simp [AffineCertificate.eligible,notThree]

theorem remainder_reify (gates : List AffineCertificate.Gate) (short : CNF Nat)
    (width : ∀ r ∈ short, r.length ≤ 2) :
    remainder (AffineScopedImage.reify gates short) = short := by
  let f := AffineScopedImage.reify gates short
  let emitted := gates.flatMap AffineCertificate.rows
  have finishShort : short.filter (AffineCertificate.eligible f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun r hr => Bool.eq_false_iff.mp (short_not_eligible (f := f) (width r hr))
  have sizes : (AffineScopedImage.repeated gates).length = emitted.length := by
    simp only [emitted,AffineScopedImage.repeated,List.length_flatMap,List.length_replicate]
    apply congrArg List.sum
    apply List.map_congr_left
    intro g _
    rcases g with ⟨x,y,z,bit⟩
    rfl
  have extracted := congrArg List.length (AffineScopedImage.extract_reify gates short width)
  have reached : (emitted.filter (AffineCertificate.eligible f)).length = emitted.length := by
    change ((emitted ++ short).filter (AffineCertificate.eligible f) |>.map _).length =
      (AffineScopedImage.repeated gates).length at extracted
    simpa only [List.length_map,List.filter_append,finishShort,List.append_nil,sizes] using extracted
  have all : emitted.filter (AffineCertificate.eligible f) = emitted :=
    List.filter_sublist.eq_of_length reached
  have dropGates : emitted.filter (fun row => !AffineCertificate.eligible f row) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row used
    simp [(List.filter_eq_self.mp all) row used]
  have keepShort : short.filter (fun row => !AffineCertificate.eligible f row) = short := by
    apply List.filter_eq_self.mpr
    intro row used
    simp [short_not_eligible (f := f) (width row used)]
  change (emitted ++ short).filter (fun row => !AffineCertificate.eligible f row) = short
  rw [List.filter_append,dropGates,keepShort,List.nil_append]

theorem decode_reify (gates : List AffineCertificate.Gate) (short : CNF Nat)
    (width : ∀ r ∈ short, r.length ≤ 2) :
    decode (AffineScopedImage.reify gates short) = ((AffineScopedImage.repeated gates).dedup,short) := by
  rw [decode,AffineScopedImage.extract_reify _ _ width,remainder_reify _ _ width]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw
