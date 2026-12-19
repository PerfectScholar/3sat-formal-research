import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredModel
open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 100000
attribute [local irreducible] ComputableInPolyTime
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev A := encPair R Ds
private abbrev C := encPair A N
theorem frame_probe : ComputableInPolyTime (fun p : (Ramps × Charges) × Ramp => (p.1,p.2.1))
    (encPair A RR) C := by
  have radius : ComputableInPolyTime (fun p : (Ramps × Charges) × Ramp => p.2.1)
      (encPair A RR) N := (fst N N).comp (snd A RR)
  exact (fst A RR).prod radius
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

