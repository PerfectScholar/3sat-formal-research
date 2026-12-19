import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroGapMatching
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFieldBound

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective

theorem matching_zero_gap_bound {rs : Ramps} {bs : Charges} {r : Ramp}
    (hr : r∈rs) (positive : 0<r.2) (fit : SampleFits rs bs)
    (unique : (bs.map Prod.fst).Nodup) (ps : List GapPair)
    (distinct : ((matchingRows ps).map Prod.fst).Nodup)
    (included : ∀ d∈matchingRows ps,d∈bs)
    (zero : ∀ p∈ps,signedProfile rs (pairGap p:Int)=0) :
    matchingGapRadius ps≤r.1 := by
  have h := profile_zero_abs_bound hr positive (matching_zero_gap_radius fit unique ps distinct included zero)
  simpa using h

#print axioms matching_zero_gap_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
