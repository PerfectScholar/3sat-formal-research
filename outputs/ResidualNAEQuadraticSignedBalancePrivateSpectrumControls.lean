import ResidualNAEQuadraticSignedBalancePrivateSpectrumMath

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Controls

set_option maxHeartbeats 12000000
set_option maxRecDepth 25000

def core (n : Nat) : Vertices := (List.range n).map fun x=>(x,true)

theorem doubled_pair : mask [0,1,2,3]
    (core 4++[(7,true),(7,true),(8,false),(8,false)])=[0,2,4] := by decide +kernel

theorem one_helper : mask [0,1,2,3]
    (core 4++[(7,true)])=[1,2,3] := by decide +kernel

/-- This spectrum is neither an interval nor an entire parity class. -/
theorem gapped : mask [0,1,2,3,4,5]
    (core 6++List.replicate 5 (7,true)++[(8,true)])=[0,1,5,6] := by decide +kernel

theorem cancellation : mask [0,1,2,3]
    (core 4++[(7,true),(7,false)])=[2] := by decide +kernel

#print axioms doubled_pair
#print axioms one_helper
#print axioms gapped
#print axioms cancellation

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Controls
