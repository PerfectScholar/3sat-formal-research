import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentCheck
namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
open OneSidedObjective
def rs1 : Ramps := [(100,1),(300,1)]
def rows1 : GridRows := [(0,0,200),(1,0,210),(2,0,1),(3,0,2),(4,0,4)]
#eval zeroCoreGate rs1 (perturbedRows rows1)
#eval packedChainCheck rs1 9 (coreBlock rs1 (perturbedRows rows1))
#eval fineMomentCheck rs1 1 rows1
#eval hybridMomentCheck rs1 1 9 rows1
#eval thickGridPrepare rs1 1 [0] rows1
#eval thickGeometryReady rs1 1 [0] rows1
#eval thickMomentCheck rs1 1 1 rows1
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

