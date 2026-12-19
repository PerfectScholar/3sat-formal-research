import ResidualHornSharedProductFactoredTransversalTriangleComponentDecisionNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)

set_option maxRecDepth 35000
set_option maxHeartbeats 15000000

private def four : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],
   [(0,true),(1,true),(4,true)],[(0,true),(1,true),(5,true)]]

theorem four_overlapping_rows_have_exact_factored_total :
    OverlapPeel.chooseWith ConditionalMass.charge [] four = none ∧
    ((total ([],four)).map fun r => decide (64*r.1 = 15*r.2)) = some true ∧
    solve ([],four) = some true ∧ solveCNF four = some true :=
  ⟨rfl,rfl,rfl,rfl⟩

private def pivot : Clause Nat := [(0,true),(1,true),(2,true)]

private def sevenUnits : CNF Nat :=
  [[(3,true)],[(4,true)],[(5,true)],[(6,true)],[(7,true)],[(8,true)],[(9,true)]]

theorem a_single_charge_can_require_one_unit_in_1024 :
    ((conditionalRatio [] pivot sevenUnits).map fun r => decide (0 < r.2 ∧ 1024*r.1 = r.2)) = some true ∧
    ¬ ∃ (r : Ratio) (w : Nat), conditionalRatio [] pivot sevenUnits = some r ∧
      w*r.2 = 512*r.1 := by
  have hit : ((conditionalRatio [] pivot sevenUnits).map fun r =>
    decide (0 < r.2 ∧ 1024*r.1 = r.2)) = some true := rfl
  refine ⟨hit,?_⟩
  rintro ⟨r,w,out,scale⟩
  rw [out,Option.map_some,Option.some.injEq,decide_eq_true_eq] at hit
  have num : 0 < r.1 := by omega
  have impossible : (2*w)*r.1 = 1*r.1 := by
    have twice : (2*w)*(512*r.1) = 512*r.1 := by
      calc
        _ = w*(1024*r.1) := by ring
        _ = _ := by simpa only [hit.2] using scale
    have cancel : (2*w)*r.1*512 = (1*r.1)*512 := by
      calc
        _ = (2*w)*(512*r.1) := by ring
        _ = 512*r.1 := twice
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 512) cancel
  have := Nat.eq_of_mul_eq_mul_right num impossible
  omega

private def oddPair : Equations := [⟨[0,1],true⟩]

theorem affine_support_prevents_multiplying_incompatible_marginals :
    ((survival (oddPair,[[(0,true)],[(1,true)]])).map fun r => decide (0 < r.2 ∧ r.1 = 0)) =
      some true ∧
    solveCNF [[(0,true)],[(0,false)]] = some false :=
  ⟨rfl,rfl⟩

private def hiddenParity : Equations := [⟨[0,1,2,3],true⟩]
private def threeUnits : CNF Nat := [[(0,true)],[(1,true)],[(2,true)]]

theorem a_hidden_affine_variable_can_leave_the_factor_test_undecided :
    survival (hiddenParity,threeUnits) = none ∧ AffineClauseVolume.Satisfiable (hiddenParity,threeUnits) := by
  refine ⟨rfl,fun v => decide (v < 3),?_,?_⟩
  · intro row used
    have eq : row = ⟨[0,1,2,3],true⟩ := by simpa [hiddenParity] using used
    subst row
    rfl
  · rfl

#print axioms factorEquiv
#print axioms factor_card
#print axioms survival_exact
#print axioms survival_poly
#print axioms conditional_ratio_exact
#print axioms total_exact
#print axioms solve_cnf_exact
#print axioms solve_cnf_poly
#print axioms four_overlapping_rows_have_exact_factored_total
#print axioms a_single_charge_can_require_one_unit_in_1024
#print axioms affine_support_prevents_multiplying_incompatible_marginals
#print axioms a_hidden_affine_variable_can_leave_the_factor_test_undecided

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
