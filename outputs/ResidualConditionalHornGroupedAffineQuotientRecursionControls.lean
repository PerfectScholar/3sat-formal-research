import ResidualConditionalHornGroupedAffineQuotientRecursion
import ResidualConditionalHornGroupedAffineQuotientHeadCoverControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 37000
set_option maxHeartbeats 7300000

def twoGates : Rows := HeadCover.Controls.original

def gateHead : Row := [(0,true),(1,true)]

theorem first_child_has_four_ternary_rows :
    gateHead ∈ selected twoGates ∧ rank twoGates = 8 ∧ rank (rewritten twoGates gateHead) = 4 := by
  decide +kernel

theorem four_heads_share_child (a b : Bool) :
    ([(0,a),(1,b)] : Row) ∈ selected twoGates ∧
      rewritten twoGates [(0,a),(1,b)] = AffineCertificate.rows (3,4,5,true) := by
  cases a <;> cases b <;> decide +kernel

theorem one_recursive_layer_accepts : run 0 twoGates = none ∧ run 1 twoGates = some true := by
  decide +kernel

theorem solver_accepts_two_gates : solve twoGates = true :=
  (solve_exact _).mpr ((run_exact one_recursive_layer_accepts.2).mp rfl)

def opposite : Rows :=
  AffineCertificate.rows (0,1,2,true) ++ AffineCertificate.rows (0,1,2,false)

theorem solver_refutes_opposite_parity : solve opposite = false := by decide +kernel

def wide : Rows := [[(0,true),(1,true),(2,true),(3,true)]]

theorem binary_and_width_cases :
    solve [] = true ∧ solve [[]] = false ∧
      solve [[(2^80,true)],[(2^80,false)]] = false ∧ solve wide = false := by
  decide +kernel

#print axioms first_child_has_four_ternary_rows
#print axioms four_heads_share_child
#print axioms one_recursive_layer_accepts
#print axioms solver_accepts_two_gates
#print axioms solver_refutes_opposite_parity
#print axioms binary_and_width_cases

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Controls
