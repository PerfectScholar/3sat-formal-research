import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundleNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBankClosureRun

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle.Controls

open Direction (TallyRow TallyRows TallyState)
set_option maxHeartbeats 14000000
set_option maxRecDepth 25000

def publicAxis : Gram.Vector := [(0,1),(1,1)]
def hiddenAxis : Gram.Vector := [(2,1),(3,1)]

def sumRow : TallyRow := ([(0,1),(1,1),(2,1),(3,1)],[0])
def diffRow : TallyRow := ([(0,1),(1,1),(2,-1),(3,-1)],[0])
def pair : TallyRows := [sumRow,diffRow]

theorem old_fixed : TallyBank.Closure.close 4 ([],pair)=([],pair) := by decide +kernel
theorem shared_hidden : reduce 4 [0,1] pair=some (publicAxis,[0]) := by decide +kernel

def conflict : TallyRows := [sumRow,(diffRow.1,[2])]
theorem inconsistent : reduce 4 [0,1] conflict=some (publicAxis,[]) := by decide +kernel

def scaled : TallyRows := [([(0,2),(1,2),(2,3),(3,3)],[0]),
  ([(3,2),(2,2),(1,-1),(0,-1)],[0])]
theorem proportional_parts : reduce 10 [0,1] scaled=some (publicAxis,[0]) := by decide +kernel

theorem missing_axis : reduce 4 [0,1] [sumRow,(hiddenAxis,[0])]=some (publicAxis,[0]) := by decide +kernel

def escaped : TallyRows := [sumRow,([(0,1),(1,1),(2,-1),(4,-1)],[0])]
theorem reject_two_hidden_directions : reduce 4 [0,1] escaped=none := by decide +kernel

#print axioms old_fixed
#print axioms shared_hidden
#print axioms inconsistent
#print axioms proportional_parts
#print axioms missing_axis
#print axioms reject_two_hidden_directions

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle.Controls
