import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Controls

open Direction (TallyRow TallyState)
set_option maxHeartbeats 12000000
set_option maxRecDepth 25000

def a : TallyRow := ([(0,1),(1,1)],[0])
def b : TallyRow := ([(0,1),(1,1),(2,1)],[-1,1])
def c : TallyRow := ([(2,1),(3,1)],[-2,0,2])
def chain : TallyState := ([],[a,b,c])

theorem first_exposure : step 4 chain=([],[a,b]) := by decide +kernel
theorem second_exposure : step 4 (step 4 chain)=([],[a]) := by decide +kernel
theorem third_exposure : step 4 (step 4 (step 4 chain))=([],[]) := by decide +kernel

def conflict : TallyState := ([],[a,([(0,1),(1,1)],[-2,2])])

theorem empty_domain : step 4 conflict=([],[([],[])]) := by decide +kernel

def cycle : TallyState := ([],[a,([(1,1),(2,1)],[0]),([(0,1),(2,1)],[0])])

theorem cycle_fixed : step 4 cycle=cycle := by decide +kernel

#print axioms first_exposure
#print axioms second_exposure
#print axioms third_exposure
#print axioms empty_domain
#print axioms cycle_fixed

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Controls
