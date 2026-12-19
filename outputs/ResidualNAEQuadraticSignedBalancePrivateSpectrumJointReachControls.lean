import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointReachAlignNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach.Controls

set_option maxHeartbeats 10000000
set_option maxRecDepth 25000

def first : Gram.Vector := [(0,1),(1,1)]
def second : Gram.Vector := [(0,1),(1,-1)]

theorem correlated_values : reach 2 (align first second)=[(-2,0),(0,-2),(0,2),(2,0)] := by decide +kernel

theorem marginal_zero_is_misleading : (0:Int)∈TallyProject.reachable 2 first ∧
    (0:Int)∈TallyProject.reachable 2 second ∧ (0,0)∉reach 2 (align first second) := by decide +kernel

def duplicated : Gram.Vector := [(0,2),(2,3),(0,-1)]
def separate : Gram.Vector := [(0,-2),(1,1),(2,0)]

theorem merged_columns : (0,1,-2)∈align duplicated separate ∧ (2,3,0)∈align duplicated separate ∧
    (1,0,1)∈align duplicated separate ∧ (align duplicated separate).length=3 := by decide +kernel

theorem inherited_mass : Valid 6 (align duplicated separate) := by
  apply align_valid <;> decide +kernel

theorem independent_signs : reach 2 (align [(0,1)] [(1,1)])=[(-1,-1),(-1,1),(1,-1),(1,1)] := by decide +kernel

#print axioms correlated_values
#print axioms marginal_zero_is_misleading
#print axioms merged_columns
#print axioms inherited_mass
#print axioms independent_signs

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach.Controls
