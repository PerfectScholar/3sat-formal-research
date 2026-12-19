import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyProjectNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyProject.Controls

open Direction (TallyRow)
set_option maxHeartbeats 10000000
set_option maxRecDepth 25000

def weighted : TallyRow := ([(0,2),(1,1),(2,-3)],[0,4])

theorem shifted_domains : project 6 weighted [0,1]=([(0,2),(1,1)],[-3,1,3]) := by decide +kernel

def gap : TallyRow := ([(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(6,5),(7,1)],[0])

theorem disconnected_domain : (project 12 gap [0,1,2,3,4,5]).2=[-6,-4,4,6] := by decide +kernel

theorem remove_again : project 6 (project 6 weighted [0,1]) [0]=([(0,2)],[-4,-2,0,2,4]) := by decide +kernel

theorem impossible_constant : project 3 ([(0,1)],[0]) []=([],[-1,1]) := by decide +kernel

#print axioms shifted_domains
#print axioms disconnected_domain
#print axioms remove_again
#print axioms impossible_constant

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyProject.Controls
