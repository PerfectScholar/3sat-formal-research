import ResidualSameScopeClosedHornDecision

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.ClosedHorn.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock

set_option maxRecDepth 24500
set_option maxHeartbeats 8800000

def fixture (bit : Bool) : Rows :=
  [[(0,true),(3,true)],[(0,true),(2,true),(3,true)],
    [(2,bit),(3,false),(4,true)],[(0,false),(2,false),(4,false)]]

def good : Rows := fixture false
def variant : Rows := fixture true

theorem fixture_both_sat (bit : Bool) : (fixture bit).Satisfiable := by
  refine ⟨fun n => n == 0,?_⟩
  cases bit <;> decide +kernel

theorem binary_feedback_unlocks_horn :
    Orientation.decideHorn (compile (tables good)) = none ∧
    solveClosed (sharedClose (tables good)) = none ∧
    run good = some true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem changing_one_sign_blocks_the_common_renaming :
    solveClosed (sharedClose (tables variant)) = none ∧ run variant = none :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem same_result_on_private_mode_boards :
    phaseRecover (PinnedBalancedPadding.Phases.painted good) = some [] ∧
    phaseRecover (PinnedBalancedPadding.Phases.painted variant) = none :=
  ⟨by decide +kernel,by decide +kernel⟩

#print axioms fixture_both_sat
#print axioms binary_feedback_unlocks_horn
#print axioms changing_one_sign_blocks_the_common_renaming
#print axioms same_result_on_private_mode_boards

end CanonicalResidual.SameScopeTrim.BinaryClosure.ClosedHorn.Controls
