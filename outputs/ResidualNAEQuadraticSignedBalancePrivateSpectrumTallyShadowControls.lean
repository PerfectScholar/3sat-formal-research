import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyShadowNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyShadow.Controls

open Direction (TallyRow TallyState)
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

def uniform : TallyRow := ([(0,1),(1,1),(2,1),(3,1)],[0])
def weighted : TallyRow := ([(0,1),(1,3),(2,5),(3,7)],[2])
def conflict : TallyState := ([],[uniform,weighted])

theorem previous_stops : Combined.step 16 conflict=conflict ∧ TallyAffine.decideAffine conflict=none := by decide +kernel

theorem contradictory_shadows : shadow 16 conflict=[⟨[0,1,2,3],false⟩,⟨[0,1,2,3],true⟩] := by decide +kernel

theorem shared_parity_unsat : solve 16 conflict=some false := by decide +kernel

def mixed : TallyRow := (uniform.1,[-2,0,2])
def pinnedOdd : TallyState := ([⟨[0,1,2,3],true⟩],[mixed])
def pinnedEven : TallyState := ([⟨[0,1,2,3],false⟩],[mixed])

theorem no_global_affine_class : TallyAffine.classify 4 mixed=none := by decide +kernel

theorem conditional_redundancy : (prune 4 pinnedOdd).2=[] ∧ solve 4 pinnedOdd=some true := by decide +kernel

theorem conditional_strictness : (prune 4 pinnedEven).2=[uniform] ∧ solve 4 pinnedEven=none := by decide +kernel

theorem fano_parity_uninformative : shadow 3 Combined.Controls.fanoState=[] ∧ solve 3 Combined.Controls.fanoState=none := by decide +kernel

#print axioms previous_stops
#print axioms contradictory_shadows
#print axioms shared_parity_unsat
#print axioms no_global_affine_class
#print axioms conditional_redundancy
#print axioms conditional_strictness
#print axioms fano_parity_uninformative

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyShadow.Controls
