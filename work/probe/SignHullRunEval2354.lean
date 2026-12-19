import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignHullRun
namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
def rs2 : Ramps := [(100,1),(300,1)]
def ws2 : List Int := [200,210,1,2,4]
#eval signHullRun rs2 ws2
#eval (signHullRun rs2 ws2).map (fun hs => hs.all fun a => hs.all fun b =>
  positiveHullCheck rs2 (signFieldMid a.1.1 b.1.1) (signFieldMid a.1.2 b.1.2))
#eval signHullRun [(10,1)] [20,21,29,30]
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

