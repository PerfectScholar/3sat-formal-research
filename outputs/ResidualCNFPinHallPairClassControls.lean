import ResidualCNFPinHallPairClassScan
import ResidualLinearPivotUnitBinaryControls

namespace CanonicalResidual.CNFPinHall.PairClassControls

open Cslib.Logic.PL

set_option maxRecDepth 13000
set_option maxHeartbeats 5800000

def twoBlocks : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
   [(3,true),(4,true),(5,true)],[(3,true),(4,true),(5,false)]]

theorem same_component_different_from_cross_component :
    deficit (twoBlocks,[]) = 0 ∧
    ([0,1,2,3,4,5] : List Nat).map (fun v => deficit (twoBlocks,[v])) = [0,0,0,0,0,0] ∧
    deficit (twoBlocks,[0,1]) = 1 ∧ deficit (twoBlocks,[3,4]) = 1 ∧
    deficit (twoBlocks,[0,3]) = 0 ∧
    trim (twoBlocks,[0,3]) = [] := by
  decide +kernel

theorem replay_representatives :
    ([1,2,4,5] : List Nat).map
      (fun x => findRepresentative ((twoBlocks,[]),(x,[0,3]))) =
      [some 0,some 0,some 3,some 3] := by
  decide +kernel

namespace Signed

open CanonicalResidual.LinearPivotUnitBinary.Controls (fixture target original_entails_target
  flipped_falsifies_target)

theorem signed_blind (scope : List Nat) :
    deficit (fixture false,scope) = deficit (fixture true,scope) := rfl

theorem same_incidence_opposite_consequence :
    (∀ scope : List Nat, deficit (fixture false,scope) = deficit (fixture true,scope)) ∧
    (∀ a : Nat → Bool, (fixture false).eval a = true → target.eval a = true) ∧
    (∃ a : Nat → Bool, (fixture true).eval a = true ∧ target.eval a = false) :=
  ⟨signed_blind,original_entails_target,flipped_falsifies_target⟩

end Signed

#print axioms same_component_different_from_cross_component
#print axioms replay_representatives
#print axioms Signed.same_incidence_opposite_consequence

end CanonicalResidual.CNFPinHall.PairClassControls
