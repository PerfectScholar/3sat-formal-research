import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointPairSearchNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyShadowNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair.Search.Controls

open Direction (TallyRow TallyState)
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000

def uniform : TallyRow := ([(0,1),(1,1),(2,1),(3,1)],[0])
def weighted : TallyRow := ([(0,1),(1,2),(2,3),(3,4)],[8])
def conflict : TallyState := ([],[uniform,weighted])
def consistent : TallyState := ([],[uniform,(weighted.1,[0])])

theorem previous_stalls : Combined.step 10 conflict=conflict ∧ TallyShadow.solve 10 conflict=none := by decide +kernel

theorem all_hidden_conflict : choose 10 conflict=some ([],[([],[])]) := by decide +kernel

theorem all_hidden_consistent : choose 10 consistent=some ([],[([],TallyProject.box 10)]) := by decide +kernel

def pinned : TallyState := ([⟨[0],true⟩],[uniform,weighted])

theorem preserves_external_pin : (choose 10 pinned).map (fun out=>
    (out.1==pinned.1) && ((out.2.headD ([],[])).1==[(0,1)]))=some true := by decide +kernel

def twoPins : TallyState := ([⟨[0],true⟩,⟨[1],false⟩],[uniform,weighted])

theorem refuses_distinct_public_directions : choose 10 twoPins=none := by decide +kernel

theorem no_nonlinear_gain_fano : choose 3 Combined.Controls.fanoState=none := by decide +kernel

#print axioms previous_stalls
#print axioms all_hidden_conflict
#print axioms all_hidden_consistent
#print axioms preserves_external_pin
#print axioms refuses_distinct_public_directions
#print axioms no_nonlinear_gain_fano

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair.Search.Controls
