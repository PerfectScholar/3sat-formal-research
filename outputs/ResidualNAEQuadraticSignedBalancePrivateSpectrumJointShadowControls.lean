import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointShadowNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointShadow.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open Global (MaskState)
set_option maxHeartbeats 26000000
set_option maxRecDepth 30000

def r : TallyRow := ([(0,3),(1,5),(2,6),(3,1)],[-15,-5,3,13])
def q : TallyRow := ([(0,2),(1,2),(2,5),(3,5)],[-14,0,14])
def t : TallyRow := ([(0,2),(1,2),(2,3),(3,5)],[-8,2,12])
def conflict : TallyState := ([],[r,q,t])

theorem previous_stalls : CombinedJoint.step 15 conflict=conflict ∧ TallyShadow.shadow 15 conflict=[] ∧
    TallyShadow.solve 15 conflict=none := by decide +kernel

theorem first_agreement : (false,false)∈image 15 r q ∧ (true,true)∈image 15 r q ∧ (image 15 r q).length=2 := by decide +kernel
theorem second_disagreement : (false,true)∈image 15 r t ∧ (true,false)∈image 15 r t ∧ (image 15 r t).length=2 := by decide +kernel
theorem third_agreement : (false,false)∈image 15 q t ∧ (true,true)∈image 15 q t ∧ (image 15 q t).length=2 := by decide +kernel

theorem jointly_impossible : XORSAT.solve (shadow 15 conflict)=false ∧ solve 15 conflict=some false := by decide +kernel

theorem conflict_no_model : ¬ ∃ a,Direction.Models conflict a := by
  have fit := (solve_exact 15 conflict false ((TallyBank.Closure.validFlag_exact 15 conflict).mp (by decide +kernel)) jointly_impossible.2)
  exact fun h => Bool.noConfusion (fit.mpr h)

theorem fano_pair_images_uninformative : shadow 3 Combined.Controls.fanoState=[] ∧ solve 3 Combined.Controls.fanoState=none := by decide +kernel

#print axioms previous_stalls
#print axioms first_agreement
#print axioms second_disagreement
#print axioms third_agreement
#print axioms jointly_impossible
#print axioms conflict_no_model
#print axioms fano_pair_images_uninformative

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointShadow.Controls


