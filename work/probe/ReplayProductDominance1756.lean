import ModThreeResidueProductDominanceNative

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Replay

open Cslib.Logic.PL
open Glue (Cell accepts)

set_option maxHeartbeats 8600000
set_option maxRecDepth 21500

def shared : List Cell := [⟨0,1,2,0⟩,⟨1,0,3,2⟩]

theorem signed_key_sharing :
    (compile shared).1.length = 3 ∧ (table shared).length = 8 ∧ (compile shared).2.length = 16 := by
  decide +kernel

theorem one_view_fails_nae :
    Upper true true true ∧ Upper true true true ∧ Upper false true true ∧
      Quadratic 0 true true true true true false ∧ ¬Allowed 0 true true true := by
  decide +kernel

def loose : Name → Bool := Sum.elim (fun _ => true) (fun _ => false)
def phaseOne : List Cell := [⟨0,1,2,1⟩]

theorem relaxed_then_rounded :
    Models (compile phaseOne) loose ∧ Models (compile phaseOne) (lift (boundary loose)) ∧
      edge loose true 0 1 = false ∧ edge (lift (boundary loose)) true 0 1 = true := by
  have accepted : Models (compile phaseOne) loose := by unfold Models; decide +kernel
  exact ⟨accepted,can_round accepted,rfl,rfl⟩

private def twoKeyRow (x y z p n : Bool) : Prop :=
  bit x + bit y + bit z + bit p + bit n = 1

private instance (x y z p n : Bool) : Decidable (twoKeyRow x y z p n) := by
  unfold twoKeyRow
  exact inferInstance

theorem two_key_local_exact : ∀ x y z : Bool,
    (∃ p n : Bool,Upper p x y ∧ Upper n (!x) (!y) ∧ twoKeyRow x y z p n) ↔ Allowed 2 x y z := by
  decide +kernel

private def quartet (x y z w : Bool) : Prop :=
  Allowed 2 x y z ∧ Allowed 2 x y w ∧ Allowed 1 x y z ∧ Allowed 0 x y w

private instance (x y z w : Bool) : Decidable (quartet x y z w) := by
  unfold quartet
  exact inferInstance

theorem optional_two_key_sharing_fails :
    (∃ x y z w : Bool,quartet x y z w) ∧
      ¬ (∃ x y z w p n : Bool,quartet x y z w ∧ Upper p x y ∧ Upper n (!x) (!y) ∧
        twoKeyRow x y z p n ∧ twoKeyRow x y w p n) := by
  decide +kernel

#eval ((compile shared).1.length,(table shared).length,(compile shared).2.length)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Replay
