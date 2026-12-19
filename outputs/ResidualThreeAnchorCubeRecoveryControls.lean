import ResidualThreeAnchorCubeRecovery

namespace CanonicalResidual.ThreeAnchorCube.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 4200000
set_option maxRecDepth 18500

def ternary : CNF Nat := [[(0,true),(1,true),(2,true)]]
def positive : CNF Nat := [[(0,true)]]
def negative : CNF Nat := [[(0,true)],[(0,false)]]

theorem intact_and_peeled :
    SemanticSupport.TwoPortNeutral.prepare 25 (image 2 ternary) = image 2 ternary ∧
      (image 2 ternary).length = 217 ∧ (recover (image 2 ternary)).length = 1 := by
  refine ⟨two_port_fixed (by decide : 0 < 2) (by decide : 25 < 24*2+1) ternary,?_,?_⟩
  · rw [image_size]
    decide +kernel
  · rw [recover_image (by decide : 0 < 2)]
    decide +kernel

theorem paired_answers :
    tryAfterRecovery (image 2 positive) = some true ∧ tryAfterRecovery (image 2 negative) = some false := by
  have narrowOne : NAE.SharedSelectors.widthCheck (image 2 positive) = true := by decide +kernel
  have narrowTwo : NAE.SharedSelectors.widthCheck (image 2 negative) = true := by decide +kernel
  rw [tryAfterRecovery,ite_eq_left narrowOne,tryAfterRecovery,ite_eq_left narrowTwo,
    recover_image (by decide : 0 < 2),recover_image (by decide : 0 < 2)]
  decide +kernel

end CanonicalResidual.ThreeAnchorCube.Controls
