import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmBucketRound

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def kinkPairRamps : Ramps := [(10,20),(21,11)]
def kinkPairRows : Charges := [(0,20),(1,21)]

theorem kink_pair_exact : SampleFits kinkPairRamps kinkPairRows := by
  have checked : gapPrecheckedSample kinkPairRamps kinkPairRows=some true := by decide
  exact (gap_prechecked_sample_exact (by decide) checked).mp rfl

theorem kink_pair_round_certificate_control :
    pairGap ((0,20),(1,21))=1 ∧ signedProfile kinkPairRamps 1=0 ∧
    perturbCertificate kinkPairRamps [(0,20,0),(1,20,1)]=false ∧
    perturbCertificate kinkPairRamps [(0,21,-1),(1,21,0)]=false := by decide

theorem kink_pair_bucket_search_unresolved :
    firstHeadDecision (bucketRoundResults kinkPairRamps kinkPairRows)=none := by decide

#print axioms kink_pair_exact
#print axioms kink_pair_round_certificate_control
#print axioms kink_pair_bucket_search_unresolved

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
