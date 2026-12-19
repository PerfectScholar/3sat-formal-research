import ResidualNAEQuadraticDominanceClosure
import ResidualNAEQuadraticFixedControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Dominance.Controls

set_option maxHeartbeats 3800000
set_option maxRecDepth 18000

def star (strong : Bool) : Energy :=
  (0,[((0,1),if strong then -6 else -5),((0,2),2),((0,3),-3),((0,4),1)])

private def offPreferred (n : Nat) : Bool := [1,2,4].contains n

theorem optimal_substitution_can_remove_a_feasible_choice :
    Iteration.evalInteger (star true).2 offPreferred ≤ (star true).1 ∧
      offPreferred 0 ≠ offPreferred 1 ∧ Budget.pins (star true) = [] := by
  decide +kernel

theorem degree_four_at_equality :
    pick (star true).2 = some (0,((0,1),-6)) ∧ findAt (star false).2 0 = none ∧
      pick (star false).2 = some (1,((0,1),-5)) := by
  decide +kernel

theorem below_equality_same_substitution_loses_an_extension :
    let e := star false
    let forced := eliminate e (0,((0,1),-5))
    Iteration.evalInteger e.2 offPreferred ≤ e.1 ∧
      ¬ Iteration.evalInteger forced.2 offPreferred ≤ forced.1 := by
  decide +kernel

private def previous (answer : Bool) := Fixed.run (Fixed.image (Fixed.Controls.source answer))

private def current (answer : Bool) := run (Fixed.image (Fixed.Controls.source answer))

theorem padded_fixed_points_decided :
    previous true = none ∧ previous false = none ∧ current true = some true ∧
      current false = some false := by
  decide +kernel

private def summary (e : Energy) :=
  (Iteration.fuel e,(pick e.2).map Prod.fst,Fixed.run e,
    (close e).map Iteration.fuel,run e)

#eval (summary (star true),summary (star false))
#eval (summary (Fixed.image (Fixed.Controls.source true)),summary (Fixed.image (Fixed.Controls.source false)))

#print axioms optimal_substitution_can_remove_a_feasible_choice
#print axioms degree_four_at_equality
#print axioms below_equality_same_substitution_loses_an_extension
#print axioms padded_fixed_points_decided

end CanonicalResidual.NAE.QuadraticStar.Batch.Dominance.Controls
